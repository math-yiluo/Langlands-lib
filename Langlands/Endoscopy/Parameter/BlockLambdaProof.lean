import Langlands.Endoscopy.Parameter.BlockLambda
import Langlands.Endoscopy.Parameter.ArthurWeights

/-! # Restricting a block expansion to the Artin norm diagonal -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u

private theorem twisted_weight {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ν : WeilNorm W) (w : W) (c : ℤ) (d : ℕ+) (k : Fin d) :
    (ν.half w : ℂ) ^ c * (ν.arthurWeight d k w : ℂ) =
      (ν.half w : ℂ) ^ expandedExponent c d k := by
  let ev : (W →ₜ* ℂˣ) →* ℂˣ := { toFun := fun χ => χ w, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hn : (ν.half w : ℂ) ≠ 0 := (ν.halfCharacter w).ne_zero
  change (ν.half w : ℂ) ^ c * (ev (ν.halfCharacter ^ ((d.val : ℤ) - 1 - 2 * k.val)) : ℂ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  change (ν.half w : ℂ) ^ c * (ν.half w : ℂ) ^ ((d.val : ℤ) - 1 - 2 * k.val) = _
  rw [← zpow_add₀ hn, expandedExponent, ← add_sub_assoc, ← add_sub_assoc]

/-- A change of indexing between two block descriptions gives a fixed change of basis. -/
private theorem transport_blocks {N : ℕ} {X Y : Type} (e : X ≃ Fin N) (e' : Y ≃ Fin N)
    (f : Y ≃ X) (g g' : ComplexGL N) :
    ∃ G : ComplexGL N, ∀ (A A' : ComplexGL N) (B : Matrix X X ℂ) (B' : Matrix Y Y ℂ),
      g.val * A.val = Matrix.reindex e e B * g.val →
      g'.val * A'.val = Matrix.reindex e' e' B' * g'.val →
      (∀ i j, B (f i) (f j) = B' i j) → G * A = A' * G := by
  let π : Equiv.Perm (Fin N) := e'.symm.trans (f.trans e)
  let P : ComplexGL N := Units.map Matrix.permMatrixHom (toUnits π.symm)
  refine ⟨g'⁻¹ * (P * g), ?_⟩
  intro A A' B B' hg hg' h
  have hP : P.val * Matrix.reindex e e B = Matrix.reindex e' e' B' * P.val := by
    change π.toPEquiv.toMatrix * _ = _ * π.toPEquiv.toMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    obtain ⟨k, rfl⟩ := π.surjective j
    simp only [Matrix.submatrix_apply, id, π.symm_apply_apply]
    simp [Matrix.reindex_apply, π, h]
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc g' A', mul_assoc P]
  apply Units.ext
  simp only [Units.val_mul]
  rw [hg, hg', ← mul_assoc P.val, hP, mul_assoc, mul_assoc, ← mul_assoc g'.val,
    Units.mul_inv, one_mul]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

private theorem blockEntry_weight {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (c : ℤ) (d : ℕ+) (w : weilSubgroup F E) (x y : Fin h) (k : Fin d) :
    blockEntry F E τ c d (w, (artinNorm F E).diagonal w) (x, k) (y, k) =
      (τ.val (w, 1)).val x y * ((artinNorm F E).half w : ℂ) ^ expandedExponent c d k := by
  simp only [blockEntry, arthurEntry_diagonal, ite_true, mul_assoc, twisted_weight]

private theorem blockFamily_same {r : ℕ} {h : Fin r → ℕ}
    (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i)) (c : Fin r → ℤ)
    (d : Fin r → ℕ+) (t : weilSubgroup F E × SL₂) (i : Fin r)
    (x y : Fin (h i) × Fin (d i)) :
    blockFamily F E τ c d t ⟨i, x⟩ ⟨i, y⟩ = blockEntry F E (τ i) (c i) (d i) t x y :=
  Matrix.blockDiagonal'_apply_eq (fun j => blockEntry F E (τ j) (c j) (d j) t) i x y

/-- Distinct expanded blocks have zero cross terms, even within one original block. -/
private theorem blockFamily_cross {r : ℕ} {h : Fin r → ℕ}
    (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i)) (c : Fin r → ℤ)
    (d : Fin r → ℕ+) (w : weilSubgroup F E) (a b : Σ i, Fin (d i)) (hab : a ≠ b)
    (x : Fin (h a.1)) (y : Fin (h b.1)) :
    blockFamily F E τ c d (w, (artinNorm F E).diagonal w)
      ⟨a.1, x, a.2⟩ ⟨b.1, y, b.2⟩ = 0 := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  by_cases hij : i = j
  · subst j
    have hkl : k ≠ l := fun he => hab (congrArg (Sigma.mk i) he)
    simp only [blockFamily_same, blockEntry, arthurEntry_diagonal,
      ite_eq_right hkl, mul_zero]
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hij

/-- The expansion of each Deligne block into its weights preserves the infinitesimal
parameter up to a simultaneous change of basis. -/
theorem blockLambda : BlockLambdaStatement.{u} := by
  intro p hp F E N r R φ φ' h τ c d e g σ e' g' hg hg'
  -- Forget the unique length-one coordinate and put the weight back beside the Weil index.
  let f : (Σ k : Fin R, Fin (h (σ k).1) × Fin (1 : ℕ+)) ≃ Σ i, Fin (h i) × Fin (d i) :=
    (Equiv.sigmaCongr (β₂ := fun a => Fin (h a.1)) σ
      (fun k => Equiv.prodUnique (Fin (h (σ k).1)) (Fin 1))).trans
      ((Equiv.sigmaAssoc (β := fun i => Fin (d i)) (fun i _ => Fin (h i))).trans
        (Equiv.sigmaCongrRight fun i => (Equiv.sigmaEquivProd (Fin (d i)) (Fin (h i))).trans
          (Equiv.prodComm _ _)))
  obtain ⟨G, hG⟩ := transport_blocks e e' f g g'
  refine ⟨G, fun w => hG _ _ _ _ (hg (w, (artinNorm F E).diagonal w))
    (hg' (w, (artinNorm F E).diagonal w)) ?_⟩
  rintro ⟨a, x, k⟩ ⟨b, y, l⟩
  have hf (a : Fin R) (x : Fin (h (σ a).1)) (k : Fin 1) :
      f ⟨a, x, k⟩ = ⟨(σ a).1, x, (σ a).2⟩ := rfl
  by_cases hab : a = b
  · subst b
    change Fin 1 at k l
    rw [Fin.eq_zero k, Fin.eq_zero l, hf, hf, blockFamily_same, blockFamily_same,
      blockEntry_weight]
    erw [blockEntry_weight]
    simp [expandedExponent]
  · refine (blockFamily_cross F E τ c d w (σ a) (σ b) (σ.injective.ne hab) x y).trans ?_
    exact (Matrix.blockDiagonal'_apply_ne _ _ _ hab).symm

end Langlands.Endoscopy.Parameter
