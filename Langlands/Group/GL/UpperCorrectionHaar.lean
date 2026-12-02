import Langlands.Group.GL.PermutationConjugateUnipotent
import Langlands.AllField.Representation.Geometric.CorrectionSubgroupDiagonalHaarProof
import Langlands.Representation.Aubert.General.CorrectedOrbitJacquet
import Langlands.Group.GL.LocalFieldTopology

/-!
# Haar moduli of diagonal conjugation on `U ∩ w B w⁻¹`

For a permutation `w`, `upperCorrection F w` is the group of upper unipotent matrices `u` whose
conjugate `w⁻¹ u w` (with `w` standing for its permutation matrix) is upper triangular, that is
`U ∩ w B w⁻¹` for the upper triangular Borel subgroup `B` and its unipotent radical `U`. Over a
nonarchimedean local field, the Haar modulus of conjugation by the diagonal matrix of
`t : Fin r → Fˣ` on this group is the product of the root quotients `|t a| / |t b|` over the
pairs `a < b` with `w⁻¹ a < w⁻¹ b` (`upperRootProduct`), by the general computation
`AllField.Geometric.correctionSubgroupDiagonalHaar`. The module transports this value along any
topological isomorphism carrying an automorphism to diagonal conjugation, and records the balance
`upperRootProduct 1 t * upperRootProduct 1 (t ∘ w) = upperRootProduct w t ^ 2`.
-/

noncomputable section

open scoped BigOperators NNReal
open MeasureTheory

namespace Langlands.GeneralLinear

universe u

open BlockShape

section Algebra

variable {r : ℕ} (F : Type u) [Field F]

/-- The group `U ∩ w B w⁻¹` of upper unipotent matrices `u` with `w⁻¹ u w` upper triangular, as
the correction subgroup `intersectionSource` of the upper unipotent and upper triangular
subgroups at the permutation matrix of `w⁻¹`. -/
def upperCorrection (w : Equiv.Perm (Fin r)) : Subgroup (GeneralLinear r F) :=
  Geometric.intersectionSource ((singletons r).unipotentSubgroup F)
    ((singletons r).parabolic F) (permutation r F w⁻¹)

theorem mem_upperCorrection_iff (w : Equiv.Perm (Fin r)) (g : GeneralLinear r F) :
    g ∈ upperCorrection F w ↔ g ∈ (singletons r).unipotentSubgroup F ∧
      (permutation r F w)⁻¹ * g * permutation r F w ∈ (singletons r).parabolic F := by
  change g ∈ ((singletons r).unipotentSubgroup F : Subgroup (GeneralLinear r F)) ∧
      permutation r F w⁻¹ * g * (permutation r F w⁻¹)⁻¹ ∈
        ((singletons r).parabolic F : Subgroup (GeneralLinear r F)) ↔ _
  rw [← permutation_inv, inv_inv]

/-- For the identity permutation the correction group is the whole upper unipotent group. -/
theorem mem_upperCorrection_one_iff (g : GeneralLinear r F) :
    g ∈ upperCorrection F (1 : Equiv.Perm (Fin r)) ↔ g ∈ (singletons r).unipotentSubgroup F := by
  rw [mem_upperCorrection_iff, map_one, inv_one, one_mul, mul_one]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  rw [singletons_mem_parabolic_iff]
  rw [singletons_unipotentSubgroup] at h
  exact h.1

/-- An element of the diagonal Levi subgroup is the diagonal matrix of a family of units. -/
theorem exists_diagonal_of_mem_singletons_leviSubgroup {g : GeneralLinear r F}
    (hg : g ∈ (singletons r).leviSubgroup F) :
    ∃ t : Fin r → Fˣ, (g : Matrix (Fin r) (Fin r) F) = Matrix.diagonal fun i => (t i : F) := by
  have hdiag : (g : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => (g : Matrix (Fin r) (Fin r) F) i i := by
    obtain ⟨m, rfl⟩ := hg
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]
      have h := (singletons r).leviEmbedding_apply_ne F m (i := i) (j := j) 0 0 hij
      rwa [singletons_index, singletons_index] at h
  have hu : IsUnit (Matrix.diagonal fun i => (g : Matrix (Fin r) (Fin r) F) i i) :=
    hdiag ▸ g.isUnit
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff] at hu
  exact ⟨fun i => (hu i).unit, hdiag⟩

/-- A diagonal matrix of units lies in the diagonal Levi subgroup. -/
theorem mem_singletons_leviSubgroup_of_diagonal {g : GeneralLinear r F} {t : Fin r → Fˣ}
    (hg : (g : Matrix (Fin r) (Fin r) F) = Matrix.diagonal fun i => (t i : F)) :
    g ∈ (singletons r).leviSubgroup F :=
  ⟨singletonLevi F t, Units.ext ((leviEmbedding_singletonLevi_val F t).trans hg.symm)⟩

/-- The inverse of the diagonal matrix of `t` is the diagonal matrix of `t⁻¹`. -/
theorem coe_inv_of_diagonal {g : GeneralLinear r F} {t : Fin r → Fˣ}
    (hg : (g : Matrix (Fin r) (Fin r) F) = Matrix.diagonal fun i => (t i : F)) :
    ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => ((t⁻¹) i : F) := by
  have h : (g : Matrix (Fin r) (Fin r) F) * Matrix.diagonal (fun i => ((t⁻¹) i : F)) = 1 := by
    rw [hg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp
  calc ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F)
      = ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) *
          ((g : Matrix (Fin r) (Fin r) F) * Matrix.diagonal (fun i => ((t⁻¹) i : F))) := by
        rw [h, mul_one]
    _ = Matrix.diagonal fun i => ((t⁻¹) i : F) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Conjugating the diagonal matrix of `t` by the permutation matrix of `w` gives the diagonal
matrix of `t ∘ w`. -/
theorem permutation_inv_conj_diagonal (w : Equiv.Perm (Fin r)) {g : GeneralLinear r F}
    {t : Fin r → Fˣ}
    (hg : (g : Matrix (Fin r) (Fin r) F) = Matrix.diagonal fun i => (t i : F)) :
    (((permutation r F w)⁻¹ * g * permutation r F w : GeneralLinear r F) :
        Matrix (Fin r) (Fin r) F) = Matrix.diagonal fun i => (t (w i) : F) := by
  ext i j
  have h := permutation_inv_conj_entry w g i j
  refine h.trans ?_
  rw [hg]
  simp only [Matrix.diagonal_apply, w.injective.eq_iff]

/-- The only upper unipotent element of the diagonal Levi subgroup is the identity. -/
theorem eq_one_of_mem_leviSubgroup_of_mem_upperUnipotent {g : GeneralLinear r F}
    (hl : g ∈ (singletons r).leviSubgroup F) (hu : g ∈ upperUnipotent r F) : g = 1 := by
  obtain ⟨t, ht⟩ := exists_diagonal_of_mem_singletons_leviSubgroup F hl
  apply Units.ext
  rw [ht, Units.val_one, ← Matrix.diagonal_one]
  congr 1
  funext i
  have h := hu.2 i
  change (g : Matrix (Fin r) (Fin r) F) i i = 1 at h
  rw [ht, Matrix.diagonal_apply_eq] at h
  exact h

/-- An element normalizes a subgroup when a group isomorphism onto the subgroup carries an
automorphism to conjugation by that element. -/
theorem mem_normalizer_of_conj {G X : Type*} [Group G] [Group X] (Z : Subgroup G)
    (e : X ≃* Z) (φ : X ≃* X) (g : G)
    (hφ : ∀ x, ((e (φ x) : Z) : G) = g * (e x : G) * g⁻¹) :
    g ∈ Subgroup.normalizer (Z : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hmem := (e (φ (e.symm ⟨h, hh⟩))).property
    rwa [hφ, MulEquiv.apply_symm_apply] at hmem
  · intro hh
    obtain ⟨x, hx⟩ := e.surjective ⟨g * h * g⁻¹, hh⟩
    have h1 := hφ (φ.symm x)
    rw [MulEquiv.apply_symm_apply, hx] at h1
    have h2 : h = (e (φ.symm x) : G) := by
      have h3 := congrArg (fun y => g⁻¹ * y * g) h1
      simpa [mul_assoc] using h3
    rw [h2]
    exact (e _).property

end Algebra

section Haar

variable {r : ℕ} (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace

theorem isClosed_upperCorrection (w : Equiv.Perm (Fin r)) :
    IsClosed (upperCorrection F w : Set (GeneralLinear r F)) :=
  Geometric.General.isClosed_correctionSubgroup _ _ _
    ((singletons r).isClosed_unipotentSubgroup F) ((singletons r).isClosed_parabolic F)

/-- The product of the normalized root quotients `|t a| / |t b|` over the pairs `a < b` with
`w⁻¹ a < w⁻¹ b`, the roots of `U ∩ w B w⁻¹`. -/
def upperRootProduct (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ) : ℝ≥0ˣ :=
  ∏ ab : {ab : Fin r × Fin r // ab.1 < ab.2 ∧ w⁻¹ ab.1 < w⁻¹ ab.2},
    (LocalFieldData.ofInstances F).normalizedAbsUnits (t ab.1.1) /
      (LocalFieldData.ofInstances F).normalizedAbsUnits (t ab.1.2)

private theorem blockIndex_singletons_eq (i : Fin r) :
    Geometric.blockIndex (singletons r) i = i := by
  have h := Geometric.blockIndex_index (singletons r) i (0 : Fin 1)
  simpa only [singletons_index (n := r) i (0 : Fin 1)] using h

/-- The Haar modulus of diagonal conjugation on `U ∩ w B w⁻¹` is `upperRootProduct w t`. -/
theorem closedNormalizerCharacter_upperCorrection (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ)
    (d : Subgroup.normalizer (upperCorrection F w : Set (GeneralLinear r F)))
    (hd : ((d : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => (t i : F)) :
    HaarModulus.closedNormalizerCharacter (upperCorrection F w) (isClosed_upperCorrection F w) d =
      upperRootProduct F w t := by
  have h := AllField.Geometric.correctionSubgroupDiagonalHaar F (LocalFieldData.ofInstances F) r
    (singletons r) (singletons r) w⁻¹ t d hd
  refine h.trans ?_
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun ab => ?_) _ _ fun _ => rfl
  simp only [blockIndex_singletons_eq]
  constructor
  · rintro ⟨hlt, hle⟩
    refine ⟨hlt, lt_of_le_of_ne hle fun heq => ?_⟩
    exact (ne_of_lt hlt) ((w⁻¹).injective heq)
  · rintro ⟨hlt, hw⟩
    exact ⟨hlt, hw.le⟩

/-- Transport of the Haar modulus: if a topological isomorphism onto `U ∩ w B w⁻¹` carries `φ` to
conjugation by the diagonal matrix of `t`, the Haar modulus of `φ` is `upperRootProduct w t`. -/
theorem mulEquivHaarChar_eq_upperRootProduct {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (w : Equiv.Perm (Fin r)) (e : X ≃ₜ* upperCorrection F w) (φ : X ≃ₜ* X)
    (g : GeneralLinear r F) (t : Fin r → Fˣ)
    (hg : (g : Matrix (Fin r) (Fin r) F) = Matrix.diagonal fun i => (t i : F))
    (hφ : ∀ x, ((e (φ x) : upperCorrection F w) : GeneralLinear r F) =
      g * (e x : GeneralLinear r F) * g⁻¹) :
    mulEquivHaarChar φ = (upperRootProduct F w t : ℝ≥0) := by
  have hgN := mem_normalizer_of_conj _ e.toMulEquiv φ.toMulEquiv g hφ
  rw [Aubert.General.CorrectedFiltration.mulEquivHaarChar_eq_closedNormalizerCharacter (upperCorrection F w)
    (isClosed_upperCorrection F w) ⟨g, hgN⟩ e φ hφ,
    closedNormalizerCharacter_upperCorrection F w t ⟨g, hgN⟩ hg]

theorem upperRootProduct_inv (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ) :
    upperRootProduct F w t⁻¹ = (upperRootProduct F w t)⁻¹ := by
  rw [upperRootProduct, upperRootProduct, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun ab _ => ?_
  rw [Pi.inv_apply, Pi.inv_apply, map_inv, map_inv, inv_div_inv, inv_div]

theorem upperRootProduct_one (t : Fin r → Fˣ) :
    upperRootProduct F 1 t = ∏ ab : {ab : Fin r × Fin r // ab.1 < ab.2},
      (LocalFieldData.ofInstances F).normalizedAbsUnits (t ab.1.1) /
        (LocalFieldData.ofInstances F).normalizedAbsUnits (t ab.1.2) :=
  Fintype.prod_equiv (Equiv.subtypeEquivRight fun ab => by simp) _ _ fun _ => rfl

/-- The balance of root products: the moduli of `U` at `t` and at `t ∘ w` multiply to the square
of the modulus of `U ∩ w B w⁻¹` at `t`. -/
theorem upperRootProduct_one_mul_comp (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ) :
    upperRootProduct F 1 t * upperRootProduct F 1 (t ∘ w) = upperRootProduct F w t ^ 2 := by
  rw [upperRootProduct_one, upperRootProduct_one]
  exact Geometric.prod_lt_mul_prod_lt_comp_eq_sq w
    (fun i => (LocalFieldData.ofInstances F).normalizedAbsUnits (t i))

end Haar

/-- The scalar identity behind the cancellation of moduli: if `a * b = c ^ 2` with `c ≠ 0`, then
`(√a)⁻¹ · (a / c) · √b = 1`. -/
theorem sqrt_inv_mul_div_mul_sqrt_eq_one {a b c : ℝ≥0} (hc : c ≠ 0) (h : a * b = c ^ 2) :
    (NNReal.sqrt a)⁻¹ * (a / c) * NNReal.sqrt b = 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, pow_eq_zero_iff two_ne_zero] at h
    exact hc h
  have hsa : NNReal.sqrt a ≠ 0 := (NNReal.sqrt_pos.mpr (pos_iff_ne_zero.mpr ha)).ne'
  have hab : NNReal.sqrt a * NNReal.sqrt b = c := by
    rw [← NNReal.sqrt_mul, h, NNReal.sqrt_sq]
  calc (NNReal.sqrt a)⁻¹ * (a / c) * NNReal.sqrt b
      = (NNReal.sqrt a)⁻¹ * (NNReal.sqrt a * NNReal.sqrt a / c) * NNReal.sqrt b := by
        rw [NNReal.mul_self_sqrt]
    _ = NNReal.sqrt a * NNReal.sqrt b / c := by
        field_simp
    _ = 1 := by rw [hab, div_self hc]

end Langlands.GeneralLinear
