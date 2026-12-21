import Langlands.Endoscopy.Weighted.LocalTorusSigns
import Langlands.Endoscopy.Weighted.FixedLeviWeight

/-! # Chamber indexing and face weights for the local Lie integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme Nonstandard InvariantCut GMFamily
open scoped ValuativeRel RealInnerProductSpace

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)

namespace LocalLevi

/-- A presenting cocharacter in the common torus for each rational chart. -/
def chartVector (a : Fin (C.parabolics.n + 1)) : cocharacterLattice C.P.torus :=
  (C.chart_direction (C.parabolics.chart a)).choose

theorem chart_range (a : Fin (C.parabolics.n + 1)) :
    SubgroupFunctor.range (C.parabolics.chart a).p = Dynamic.parabolic (C.torusMap (C.chartVector a)) :=
  (C.chart_direction (C.parabolics.chart a)).choose_spec.1

theorem chart_zeros (a : Fin (C.parabolics.n + 1)) :
    (C.direction (C.chartVector a)).zeros = S :=
  C.zeros_of_centralizer _ (C.chart_direction (C.parabolics.chart a)).choose_spec.2

local notation "R" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

/-- The chamber belonging to a rational parabolic with the specified Levi. -/
def chamber (a : Fin (C.parabolics.n + 1)) : GMFamily.parabolics R A :=
  ⟨(C.direction (C.chartVector a)).positive e Set.univ,
    Direction.positive_chamber e _ C.invariantCut (by rw [Set.univ_inter, C.chart_zeros])⟩

theorem chart_le_iff (a : Fin (C.parabolics.n + 1)) (ν : cocharacterLattice C.P.torus) :
    SubgroupFunctor.range (C.parabolics.chart a).p ≤ Dynamic.parabolic (C.torusMap ν) ↔
      (C.direction ν).positive e Set.univ ⊆ (C.chamber e a).val := by
  rw [C.chart_range]
  exact C.parabolic_le_iff_positive _ _ e

theorem chart_eq_iff (a : Fin (C.parabolics.n + 1)) (ν : cocharacterLattice C.P.torus) :
    SubgroupFunctor.range (C.parabolics.chart a).p = Dynamic.parabolic (C.torusMap ν) ↔
      (C.chamber e a).val = (C.direction ν).positive e Set.univ := by
  rw [C.chart_range]
  constructor
  · intro h
    exact Finset.Subset.antisymm ((C.parabolic_le_iff_positive _ _ e).mp h.ge)
      ((C.parabolic_le_iff_positive _ _ e).mp h.le)
  · intro h
    exact le_antisymm ((C.parabolic_le_iff_positive _ _ e).mpr h.ge)
      ((C.parabolic_le_iff_positive _ _ e).mpr h.le)

theorem chamber_bijective : Function.Bijective (C.chamber e) := by
  constructor
  · intro a a' he
    apply C.parabolics.distinct
    exact ((C.chart_eq_iff e a (C.chartVector a')).mpr (congrArg Subtype.val he)).trans
      (C.chart_range a').symm
  · intro P
    obtain ⟨d, hz, hp⟩ := (InvariantCut.parabolics_iff C.invariantCut
      (Set.subset_univ S)).mp P.property
    rw [Set.univ_inter] at hz
    obtain ⟨ν, rfl⟩ := C.direction_bijective.surjective d
    obtain ⟨a, ha⟩ := C.exists_chart ν hz
    exact ⟨a, Subtype.ext (((C.chart_eq_iff e a ν).mp ha).trans hp.symm)⟩

/-- The unique rational chart for each relative chamber. -/
def chamberEquiv : GMFamily.parabolics R A ≃ Fin (C.parabolics.n + 1) :=
  (Equiv.ofBijective (C.chamber e) (C.chamber_bijective e)).symm

theorem chamber_equiv_apply (P : GMFamily.parabolics R A) :
    C.chamber e (C.chamberEquiv e P) = P :=
  (C.chamberEquiv e).symm_apply_apply P

theorem chamberEquiv_le_iff (P : GMFamily.parabolics R A) (ν : cocharacterLattice C.P.torus) :
    SubgroupFunctor.range (C.parabolics.chart (C.chamberEquiv e P)).p ≤
      Dynamic.parabolic (C.torusMap ν) ↔ (C.direction ν).positive e Set.univ ⊆ P.val := by
  rw [C.chart_le_iff e, chamber_equiv_apply]

theorem exists_face_vector (Q : Finset (InvariantCut.ambient e ρ)) (hQ : Q ∈ faces R A) :
    ∃ ν : cocharacterLattice C.P.torus,
      S ⊆ (C.direction ν).zeros ∧ Q = (C.direction ν).positive e Set.univ := by
  obtain ⟨d, hd⟩ := InvariantCut.faces_iff.mp hQ
  obtain ⟨ν, rfl⟩ := C.direction_bijective.surjective d
  exact ⟨ν, hd⟩

/-- The rational charts contained in the parabolic of `ν`. -/
abbrev refinements (ν : cocharacterLattice C.P.torus) :=
  {a // SubgroupFunctor.range (C.parabolics.chart a).p ≤ Dynamic.parabolic (C.torusMap ν)}

/-- Restriction of the chamber equivalence to a face. -/
def faceEquiv (ν : cocharacterLattice C.P.torus) :
    {P : GMFamily.parabolics R A // (C.direction ν).positive e Set.univ ⊆ P.val} ≃ C.refinements ν :=
  (C.chamberEquiv e).subtypeEquiv fun P => (C.chamberEquiv_le_iff e P ν).symm

end LocalLevi

namespace LocalLieFamily
open StableOrbit

variable {C e} (U : LocalLieFamily C e)

/-- The local height block in the relative root arrangement. -/
def localBlock (x : RegularParameter π ρ S) (χ : LeviClasses (U.y x) → ℂ) :
    HeightBlock (inside e ρ S) :=
  U.block (C.chamberEquiv e) x χ

theorem localBlock_value (x : RegularParameter π ρ S) (χ : LeviClasses (U.y x) → ℂ) :
    (U.localBlock x χ).value (InvariantCut.relativeRoots e ρ Set.univ) = U.family.value x χ :=
  U.block_value (C.chamberEquiv e) x χ

/-- The projected weight over the rational charts lying in a larger parabolic. -/
def faceWeight (ν : cocharacterLattice C.P.torus) (g : rationalPoints C.G) : ℝ :=
  pairedProjectedWeight (relativeFlat e ρ S (C.direction ν).zeros)
    (fun a : C.refinements ν => (LeviHeight.lift C.P C.L ρ e U.height
      (-(C.parabolics.chart a.val).height g)).val)

theorem leviFaceWeight_eq (ν : cocharacterLattice C.P.torus) (g : rationalPoints C.G) :
    leviFaceWeight (InvariantCut.relativeRoots e ρ Set.univ) (inside e ρ S)
      (inside e ρ (C.direction ν).zeros) (-(U.chamberHeight (C.chamberEquiv e) g))
      ((C.direction ν).positive e Set.univ) = U.faceWeight ν g := by
  let L := (C.direction ν).zeros
  have he : inside e ρ S ⊓ (inside e ρ L)ᗮ =
      relativeSpace (InvariantCut.relativeRoots e ρ L) (inside e ρ S) := by
    rw [relativeSpace, centralSpace_relativeRoots]
  unfold leviFaceWeight
  rw [he, ← pairedProjectedWeight_eq]
  let f := fun a : C.refinements ν =>
    (relativeFlat e ρ S L).orthogonalProjectionOnto
      (LeviHeight.lift C.P C.L ρ e U.height (-(C.parabolics.chart a.val).height g)).val
  have hr : Set.range (fun P : {P : parabolics (InvariantCut.relativeRoots e ρ Set.univ)
      (inside e ρ S) // (C.direction ν).positive e Set.univ ⊆ P.val} =>
        (relativeFlat e ρ S L).orthogonalProjectionOnto
          ((-U.chamberHeight (C.chamberEquiv e) g P.val.val).val.val)) = Set.range f := by
    refine Eq.trans ?_ ((C.faceEquiv e ν).surjective.range_comp f)
    congr 1
    funext P
    rw [chamberHeight_apply, Function.comp_apply]
    unfold f
    rw [map_neg]
    rfl
  unfold faceWeight pairedProjectedWeight arthurWeight
  simp only [Pi.neg_apply]
  rw [hr]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
