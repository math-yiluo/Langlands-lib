import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointWeights
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocksProof
import Langlands.Endoscopy.Classical.TitsMatrixProof
import Langlands.Representation.RealReductive.Representation

/-! # The Tits correction from the determinants of the actual parameter blocks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight CentralBlocks LiftScalar
open Langlands.RealReductive Langlands.Weil.Archimedean
open ArchimedeanClassical (component)
open scoped Classical

universe l v d

variable {k : Kind} {n : ℕ} {L : Levi k n}

namespace ClassicalAdjoint

variable {t : Twist} {W : Type} [Group W] [TopologicalSpace W] {η : W →ₜ* ℂˣ}

omit [TopologicalSpace W] in
private theorem det_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : FiniteRepresentation ℂ W) (e : B ≃ₗ[ℂ] (ι → ℂ)) (w : W)
    (M : Matrix ι ι ℂ) (he : ∀ v, e (B.representation w v) = M.mulVec (e v)) :
    (B.determinantCharacter w : ℂ) = M.det := by
  rw [FiniteRepresentation.determinantCharacter_apply, ← LinearMap.det_conj _ e,
    ← LinearMap.det_toLin' M]
  congr 1
  apply LinearMap.ext
  intro v
  change e (B.representation w (e.symm v)) = M.mulVec v
  rw [he, LinearEquiv.apply_symm_apply]

variable (hL : L.Standard) (ht : t.Fits L) (hη : η ^ 2 = 1)
  (P : Path (Weight n)) (hP : P.P₁ ⊆ positiveWeights L)

/-- On a nonzero signed block, the torus character is read directly from the
Weil matrix. The real unitary twist requires restriction to the complex Weil group. -/
theorem Parameter.toClassical_blockDet (φ : Parameter L t η) (w : W) (htu : t ≠ .unitary)
    (i : Fin n) (hi : coord L i ≠ 0) :
    (((φ.toClassical hL ht hη P hP w).torus (block L i)).toMul : ℂ) =
      (φ.blockMatrix i w).det := by
  obtain ⟨B, e, he, h⟩ := φ.toClassical_block hL ht hη P hP w htu i hi
  rw [h]
  exact det_matrix B.val e w _ (he w)

/-- The real sign comes from `j` on real general linear blocks and from
`j² = -1` on the complex general linear blocks of a unitary group. -/
def Parameter.realBlockSign (φ : Parameter L t component) (i : Fin n) : ℂ :=
  (φ.blockMatrix i (if t = .unitary then RealWeil.ofComplex (-1) else RealWeil.j)).det

theorem Parameter.toClassical_realBlockSign (φ : Parameter L t component)
    (i : Fin n) (hi : coord L i ≠ 0) :
    (((φ.toClassical hL ht component_square P hP RealWeil.j).torus (block L i)).toMul : ℂ) =
      φ.realBlockSign i := by
  unfold realBlockSign
  split
  · subst t
    obtain ⟨B, e, he, h⟩ := φ.toClassical_unitary_block hL P hP ht i
    rw [h]
    exact det_matrix B.val e (-1) _ (he (-1))
  · exact φ.toClassical_blockDet hL ht component_square P hP RealWeil.j ‹_› i hi

end ClassicalAdjoint

namespace ArchimedeanClassical

variable {K : Type l} [Field K] {G : Type v} [Group G] [TopologicalSpace G]
  {H : Subgroup G} (F : Frame k n K G) (σ : HilbertRepresentation.{v,d} H)

/-- Action tests on the nonzero signed coordinate blocks inside the inducing subgroup. -/
def BlockAction (L : Levi k n) (s : Fin n → ℂ) : Prop :=
  ∀ i, coord L i ≠ 0 → ∃ m : H, F.read m = torus k K (block L i) (-1) ∧
    ∀ v : σ.Space, σ.action m v = s i • v

private theorem torus_add (x y : Lattice n) :
    torus k K (x + y) (-1) = torus k K x (-1) * torus k K y (-1) := by
  unfold torus
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  have he : exponent k (x + y) j = exponent k x j + exponent k y j := by
    simp only [exponent, Pi.add_apply]
    split
    · rfl
    · split <;> omega
  rw [he, zpow_add₀ (Units.ne_zero _)]

private theorem torus_zero : torus k K (0 : Lattice n) (-1) = 1 := by
  have hz (j : Coord k n) : exponent k (0 : Lattice n) j = 0 := by simp [exponent]
  simp [torus, hz]

variable {F σ} {s : Fin n → ℂ} {τ : Lattice n →+ Additive ℂˣ}

/-- Generate the split centre within the inducing subgroup, which can be
smaller than the full matrix Levi. -/
theorem BlockAction.split (h : BlockAction F σ L s) (hf : F.Faithful)
    (hs : ∀ i, coord L i ≠ 0 → ((τ (block L i)).toMul : ℂ) = s i) (x : L.splitCenter) :
    ∃ m : H, F.read m = torus k K x.val (-1) ∧
      ∀ v : σ.Space, σ.action m v = ((τ x.val).toMul : ℂ) • v := by
  let D : AddSubgroup (Lattice n) := {
    carrier := {y | ∃ m : H, F.read m = torus k K y (-1) ∧
      ∀ v : σ.Space, σ.action m v = ((τ y).toMul : ℂ) • v}
    zero_mem' := by
      refine ⟨1, by rw [Subgroup.coe_one, hf.2.1, torus_zero], ?_⟩
      intro v
      simp
    add_mem' := by
      rintro y z ⟨m, hm, h₁⟩ ⟨u, hu, h₂⟩
      refine ⟨m * u, by rw [Subgroup.coe_mul, hf.2.2, hm, hu, torus_add], ?_⟩
      intro v
      rw [map_mul, mul_apply_eq_comp, h₂, map_smul, h₁,
        map_add, toMul_add, Units.val_mul, mul_smul, smul_comm]
    neg_mem' := by
      rintro y ⟨m, hm, h₁⟩
      refine ⟨m⁻¹, ?_, ?_⟩
      · rw [Subgroup.coe_inv, ← Matrix.mul_one (F.read _), ← torus_zero (n := n) (k := k),
          ← add_neg_cancel y, torus_add, ← hm, ← Matrix.mul_assoc, ← hf.2.2, inv_mul_cancel,
          hf.2.1, Matrix.one_mul]
      intro v
      rw [map_neg, toMul_neg, Units.val_inv_eq_inv_val]
      apply (eq_inv_smul_iff₀ (Units.ne_zero _)).mpr
      rw [← map_smul, ← h₁, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self] }
  apply generate L D _ x.property
  intro i
  by_cases hi : coord L i = 0
  · have hz : block L i = 0 := by ext j; simp [block, hi]
    rw [hz]
    exact D.zero_mem
  obtain ⟨m, hm, ha⟩ := h i hi
  exact ⟨m, hm, fun v => by rw [ha, hs i hi]⟩

/-- The three monomial representatives determine the correcting element
and its inverse action, by the Tits product formula. -/
theorem BlockAction.correction [CharZero K] (h : BlockAction F σ L s) (hf : F.Faithful)
    (hs : ∀ i, coord L i ≠ 0 → ((τ (block L i)).toMul : ℂ) = s i)
    {p q : Signed n} (hp : p.valid k) (hq : q.valid k)
    {x : L.splitCenter} (hx : x.val = defect k p q) {a b w : G}
    (ha : F.read a = matrix k K p) (hb : F.read b = matrix k K q)
    (hw : F.read w = matrix k K (q.comp p)) :
    ∃ z : H, w = b * a * (z : G) ∧
      ∀ v : σ.Space, σ.action z⁻¹ v = ((τ x.val).toMul : ℂ) • v := by
  obtain ⟨m, hm, hact⟩ := h.split hf hs x
  have e : b * a = w * (m : G) := by
    apply hf.1
    rw [hf.2.2, hf.2.2, ha, hb, hw, hm, hx, matrixProduct k n K p q hp hq]
  exact ⟨m⁻¹, by rw [e, Subgroup.coe_inv, mul_inv_cancel_right], by rwa [inv_inv]⟩

end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
