import Langlands.Stabilization.Geometric.Descent.InducedClassNumber

/-! # Simultaneous central correction outside a sufficiently large finite set -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme Global Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G}
    {S : Finset (Place F)} {K : Levels G}

/-- The local central corrections are rational modulo the given levels outside `S`. -/
def RationalOutside (i : Z.toGrp ⟶ G) (S : Finset (Place F)) (K : Levels G)
    (z : ∀ v, PlaceGroupPoints F Z.toGrp v) : Prop :=
  ∃ a : rationalPoints Z.toGrp, ∀ v ∉ S, localSection (rationalPoints.map i a) v *
    (GroupScheme.affinePointsTarget Z.toGrp i (placeCompletion F v) (z v))⁻¹ ∈ K v

/-- The outside class set is trivial for finite-support families. -/
def TrivialOutsideClasses (i : Z.toGrp ⟶ G) (S : Finset (Place F)) (K : Levels G) : Prop :=
  ∀ z : ∀ v, PlaceGroupPoints F Z.toGrp v, (∀ᶠ v in cofinite, z v = 1) → RationalOutside i S K z

theorem TrivialOutsideClasses.mono (hc : TrivialOutsideClasses i S K)
    {T : Finset (Place F)} (ht : S ⊆ T) : TrivialOutsideClasses i T K := by
  intro z hz
  obtain ⟨a, ha⟩ := hc z hz
  exact ⟨a, fun v hv => ha v (mt (@ht v) hv)⟩

theorem central_mem_hyperspecial [IsAffine G.X.left] (hi : IsCentral i)
    {v : FinitePlace F} {L : Subgroup (FinitePlaceGroupPoints F G v)} (hL : IsHyperspecial v L)
    {U : Subgroup (FinitePlaceGroupPoints F Z.toGrp v)}
    (hu : IsCompact (U : Set (FinitePlaceGroupPoints F Z.toGrp v)))
    {z : FinitePlaceGroupPoints F Z.toGrp v} (hz : z ∈ U) :
    GroupScheme.affinePointsTarget Z.toGrp i (placeCompletion F (.inr v)) z ∈ L := by
  let p := GroupScheme.affinePointsTarget Z.toGrp i (CommAlgCat.of F (FiniteCompletion F v))
  have hp : IsCompact (U.map p : Set (FinitePlaceGroupPoints F G v)) :=
    hu.image (GroupScheme.continuous_affinePointsTarget Z.toGrp (CommAlgCat.of F (FiniteCompletion F v)) i)
  have hc : p z ∈ Subgroup.center (FinitePlaceGroupPoints F G v) :=
    Subgroup.mem_center_iff.mpr fun y => (commute_of_mem_center (hi _ z) y).eq.symm
  exact mem_maximalCompact_of_central (A := PlaceGroupPoints F G (.inr v))
    hc hp (Subgroup.mem_map_of_mem _ hz)
    hL.maximalCompact.1 hL.maximalCompact.2

/-- The threshold for `S` depends only on the induced torus. -/
theorem eventually_trivialOutsideClasses (hcl : InducedClassNumberStatement.{u})
    (hz : IsInducedTorus Z) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] (i : Z.toGrp ⟶ G),
        IsCentral i → ∀ K : Levels G, HyperspecialOutside S K → TrivialOutsideClasses i S K := by
  classical
  obtain ⟨B, hB, hclass⟩ := hcl F Z hz
  have hs : ∀ᶠ v in cofinite, ∀ b ∈ B, b v = 1 := (eventually_all_finset B).mpr hB
  filter_upwards [eventually_ge_atTop (eventually_cofinite.mp hs).toFinset] with S hS
  intro harch G _ i hi K hK z hfin
  obtain ⟨b, hb, a, ha⟩ := hclass z hfin
  refine ⟨a, ?_⟩
  intro v hv
  have he : b v = 1 := by
    by_contra hn
    exact hv (hS ((eventually_cofinite.mp hs).mem_toFinset.mpr (fun h => hn (h b hb))))
  cases v with
  | inl w => exact (hv (harch w)).elim
  | inr v =>
    obtain ⟨U, hu, hw⟩ := ha v
    rw [he, mul_one] at hw
    rw [localSection_map, ← map_inv, ← map_mul]
    exact central_mem_hyperspecial hi (hK v hv) hu hw

end Langlands.Stabilization.Geometric.Descent
