import Langlands.Endoscopy.Weighted.FacetGeometricBounds
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixer
import Langlands.LocalField.FiniteGaloisExtensionValuation
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings

/-! # Depth of a nonzero vector in geometric chart coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] rootsFinite

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K
local notation "J" => Fin (Module.finrank ℤ D.X) ⊕ R

/-- Every finite value on the separable closure is rational, by passing to a
finite Galois subextension and applying the norm formula. -/
theorem ord_rational {c : K} (hc : c ≠ 0) : ∃ q : ℚ, ord c = ((q : ℝ) : WithTop ℝ) := by
  let L := FiniteGaloisIntermediateField.adjoin F ({c} : Set K)
  let z : L := ⟨c, FiniteGaloisIntermediateField.subset_adjoin F _ rfl⟩
  have hz : z ≠ 0 := fun e => hc (congrArg Subtype.val e)
  obtain ⟨n, hn⟩ := LocalField.algebraicExtensionAddValuation_exists_lattice_value F L hz
  refine ⟨(n : ℚ) / Module.finrank F L, ?_⟩
  change ord (L.toIntermediateField.val z) = _
  rw [LocalField.algebraicExtensionAddValuation_algHom F L K, hn]
  simp

private theorem geometricRootBound_coords (C : Chart R P) (q : R → ℚ) (d : ℚ) (X : Additive (lieKernel C.G K)) :
    rootBound C q d X ↔ ∀ j : J,
      (((d - Sum.elim (fun _ => 0) q j : ℚ) : ℝ) : WithTop ℝ) ≤ ord (FixerTopology.coords C X j) := by
  constructor
  · rintro ⟨hH, hz⟩ (j | a)
    · simp only [Sum.elim_inl, sub_zero]
      exact hH (Module.finBasis ℤ D.X j)
    · exact hz a
  · intro h
    refine ⟨FixerTopology.le_ord_of_basis (Module.finBasis ℤ D.X) _ _ (fun j => ?_),
      fun a => h (.inr a)⟩
    have hj := h (.inl j)
    rw [Sum.elim_inl, sub_zero] at hj
    exact hj

theorem splitBound_coords (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ)
    (X : Additive (lieKernel C.G K)) :
    C.splitBound v d X ↔ ∀ j : J,
      (((d - Sum.elim (fun _ => 0) (fun a : R => v (D.datum.root a)) j : ℚ) : ℝ) : WithTop ℝ) ≤
        ord (FixerTopology.coords C X j) :=
  geometricRootBound_coords C (fun a => v (D.datum.root a)) d X

/-- The depth is attained at a nonzero coordinate. -/
theorem exists_vector_depth (C : Chart R P) (v : ToralPoint D ℚ)
    {X : Additive (lieKernel C.G K)} (hne : X ≠ 0) :
    ∃ q : ℚ, ∀ d : ℚ, C.splitBound v d X ↔ d ≤ q := by
  classical
  let z := FixerTopology.coords C X
  let r : J → ℚ := Sum.elim (fun _ => 0) (fun a => v (D.datum.root a))
  have hsupp : {j : J | z j ≠ 0}.Nonempty := by
    by_contra h
    apply hne
    apply FixerTopology.coords_injective C
    rw [map_zero]
    exact funext fun j => Classical.byContradiction fun hj => h ⟨j, hj⟩
  have hq : ∀ j, ∃ t : ℚ, z j ≠ 0 → ord (z j) = ((t : ℝ) : WithTop ℝ) := by
    intro j
    by_cases hj : z j = 0
    · exact ⟨0, fun h => (h hj).elim⟩
    obtain ⟨t, ht⟩ := ord_rational hj
    exact ⟨t, fun _ => ht⟩
  choose t ht using hq
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ (fun j => t j + r j) (Set.toFinite _) hsupp
  refine ⟨t i + r i, fun d => ?_⟩
  rw [splitBound_coords]
  change (∀ j, (((d - r j : ℚ) : ℝ) : WithTop ℝ) ≤ ord (z j)) ↔ _
  constructor
  · intro h
    have H := h i
    rw [ht i hi, WithTop.coe_le_coe, Rat.cast_le] at H
    exact sub_le_iff_le_add.mp H
  · intro h j
    by_cases hj : z j = 0
    · rw [hj, AddValuation.map_zero]; exact le_top
    rw [ht j hj, WithTop.coe_le_coe, Rat.cast_le, sub_le_iff_le_add]
    exact h.trans (hmin j hj)

/-- Scaling a vector translates its depth by the valuation of the scalar. -/
theorem splitBound_scale (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ)
    (X : Additive (lieKernel C.G K)) {c : K} {t : ℚ} (hc : ord c = ((t : ℝ) : WithTop ℝ)) :
    C.splitBound v d (c • X) ↔ C.splitBound v (d - t) X := by
  rw [splitBound_coords, splitBound_coords, map_smul]
  apply forall_congr'
  intro j
  rw [Pi.smul_apply, smul_eq_mul, AddValuation.map_mul, hc]
  have e : ∀ r : ℚ, (((d - r : ℚ) : ℝ) : WithTop ℝ) =
      ((t : ℝ) : WithTop ℝ) + (((d - t - r : ℚ) : ℝ) : WithTop ℝ) := by
    intro r
    rw [← WithTop.coe_add, ← Rat.cast_add, show t + (d - t - r) = d - r by ring]
  rw [e, WithTop.add_le_add_iff_left WithTop.coe_ne_top]

/-- A depth threshold of a nonzero vector gives the filtration on its entire line. -/
theorem depth_line {C : Chart R P} {v : ToralPoint D ℚ} {X : Additive (lieKernel C.G K)}
    {q : ℚ} (hq : ∀ d, C.splitBound v d X ↔ d ≤ q) (d : ℚ) (c : K) :
    C.splitBound v d (c • X) ↔ (((d - q : ℚ) : ℝ) : WithTop ℝ) ≤ ord c := by
  by_cases h : c = 0
  · simp [h, C.splitBound_zero_vector]
  obtain ⟨t, ht⟩ := ord_rational h
  rw [splitBound_scale C v d X ht, hq, ht, WithTop.coe_le_coe, Rat.cast_le]
  exact sub_le_comm

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
