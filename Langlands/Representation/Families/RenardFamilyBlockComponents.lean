import Langlands.Representation.Families.RenardFamilyCenterTensor
import Langlands.Representation.Families.RenardFamilyComponentSets
import Langlands.Representation.Category.DecompositionCentralProjectors
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionStatements
import Langlands.Representation.CuspidalSupport.CentralProjectorSupport
import Langlands.Representation.CuspidalSupport.RationalSummandEndCenterReduction
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Mathlib.RingTheory.Flat.Basic

/-! # Bernstein components of coefficient families -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Jacquet.CoefficientRestriction
open scoped CategoryTheory.MonObj

namespace Langlands.Renard.AlgebraicFamily

section Decomposition

universe uG uV uB uI

variable {G : Type uG} [Group G] [TopologicalSpace G] {I : Type uI} [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0, uG, uV} ℂ G)}
  (hD : IsCategoryDecomposition P)
  {B : Type uB} [CommRing B] [Algebra ℂ B]
  {V : Type uV} [AddCommGroup V] [Module B V] [Module ℂ V] [IsScalarTower ℂ B V]
  (ρ : Representation B G V) (hρ : IsSmooth ρ)

/-- The component of a coefficient family is the image of the central
projection, viewed as a subrepresentation over the coefficient algebra. -/
def coefficientBlockComponent (s : I) : Subrepresentation ρ :=
  (coefficientCenterIntertwiningMap ρ hρ (SmoothRep.centralProjector hD s)).range

/-- A component of a flat coefficient family is flat over the coefficient algebra. -/
theorem coefficientBlockComponent_flat [Module.Flat B V] (s : I) :
    Module.Flat B (coefficientBlockComponent hD ρ hρ s).toSubmodule := by
  let e := SmoothRep.centralProjector hD s
  let p := (coefficientCenterIntertwiningMap ρ hρ e).toLinearMap
  change Module.Flat B (LinearMap.range p)
  refine Module.Flat.of_retract (LinearMap.range p).subtype p.rangeRestrict ?_
  apply LinearMap.ext
  rintro ⟨_, ⟨x, rfl⟩⟩
  apply Subtype.ext
  change coefficientCenterIntertwiningMap ρ hρ (e * e) x =
    coefficientCenterIntertwiningMap ρ hρ e x
  rw [(SmoothRep.centralProjector_idempotent hD s).eq]

/-- The coefficient-linear component images give the actual internal direct
sum. The central projectors are orthogonal and sum to the identity on each vector. -/
theorem coefficientBlockComponents_isInternal :
    DirectSum.IsInternal (fun s => (coefficientBlockComponent hD ρ hρ s).toSubmodule) := by
  let p (s : I) : Module.End B V :=
    (coefficientCenterIntertwiningMap ρ hρ (SmoothRep.centralProjector hD s)).toLinearMap
  have hmul (s t : I) (v : V) :
      p s (p t v) = coefficientCenterIntertwiningMap ρ hρ
        (SmoothRep.centralProjector hD s * SmoothRep.centralProjector hD t) v := rfl
  have hid (s : I) (v : V) : p s (p s v) = p s v := by
    rw [hmul, (SmoothRep.centralProjector_idempotent hD s).eq]
    rfl
  have horth {s t : I} (hst : s ≠ t) (v : V) : p s (p t v) = 0 := by
    rw [hmul, SmoothRep.centralProjector_mul_of_ne hD s t hst]
    rfl
  change DirectSum.IsInternal (fun s => LinearMap.range (p s))
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro s
    have hker : (⨆ (t) (_ : t ≠ s), LinearMap.range (p t)) ≤ LinearMap.ker (p s) := by
      apply iSup₂_le
      intro t hts _ hv
      obtain ⟨v, rfl⟩ := hv
      exact horth hts.symm v
    apply (Submodule.disjoint_def.mpr ?_).mono_right hker
    intro x hx hz
    obtain ⟨v, rfl⟩ := hx
    exact (hid s v).symm.trans hz
  · apply top_unique
    intro v _
    have hsum := SmoothRep.centralProjector_finite_sum hD
      (SmoothRep.of (complexRepresentation ρ) ((isSmooth_complexRepresentation ρ).2 hρ)) v
    change (Function.support fun s => p s v).Finite ∧ ∑ᶠ s, p s v = v at hsum
    rw [← hsum.2, finsum_eq_sum_of_support_subset _ (s := hsum.1.toFinset)
      (by simpa only [Set.Finite.coe_toFinset] using Set.Subset.rfl)]
    exact Submodule.sum_mem _ fun s _ => Submodule.mem_iSup_of_mem s ⟨v, rfl⟩

end Decomposition

section Bernstein

open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme Langlands.CuspidalSupport

universe uF uV uB

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local instance blockComponentPointTopology : TopologicalSpace (rationalPoints G) :=
  pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)
  {B : Type uB} [CommRing B] [Algebra ℂ B]
  {V : Type (max uF uV)} [AddCommGroup V] [Module B V] [Module ℂ V] [IsScalarTower ℂ B V]
  (ρ : Representation B (rationalPoints G) V) (hρ : IsSmooth ρ)

/-- Under the complex Bernstein decomposition, the indices of nonzero
coefficient-linear components are exactly the inertial supports of irreducible subquotients. -/
theorem bernsteinComponentSet_eq_nonzeroCoefficientComponents
    (h : BernsteinDecompositionStatement.{uF, max uF uV}) :
    letI := Classical.decEq (BernsteinInertialClass.{uF, max uF uV} i ν family)
    let hd := h F G T i ν family
    bernsteinComponentSet.{uF, uV} i ν family
        (SmoothRep.of (complexRepresentation ρ) ((isSmooth_complexRepresentation ρ).2 hρ)) =
      {s | (coefficientBlockComponent hd ρ hρ s).toSubmodule ≠ ⊥} := by
  classical
  let hd := h F G T i ν family
  let A := SmoothRep.of (complexRepresentation ρ) ((isSmooth_complexRepresentation ρ).2 hρ)
  let e := SmoothRep.centralProjector hd
  let p (s : BernsteinInertialClass.{uF, max uF uV} i ν family) : Module.End B V :=
    (coefficientCenterIntertwiningMap ρ hρ (e s)).toLinearMap
  change bernsteinComponentSet.{uF, uV} i ν family A =
    {s | LinearMap.range (p s) ≠ ⊥}
  ext s
  change (∃ π, SmoothRep.IsSubquotient π A ∧ IsBernsteinInertialSupport i ν family s π) ↔
    LinearMap.range (p s) ≠ ⊥
  rw [ne_eq, LinearMap.range_eq_bot]
  constructor
  · rintro ⟨π, hπA, hπs⟩ hzero
    obtain ⟨a, -, hπirr, -⟩ := id hπs
    have hπblock : bernsteinBlockProperty.{uF, max uF uV} i ν family s π := by
      rw [bernsteinBlockProperty_iff_saturated]
      intro σ hσirr hσπ
      obtain ⟨f⟩ := NormalHecke.nonempty_iso_of_isSubquotient hπirr hσirr hσπ
      exact hπs.of_iso f.symm
    have : π.representation.IsIrreducible := hπirr
    have hnt : Nontrivial π.representation.asModule :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints G)) _
    have : Nontrivial π := hnt
    have hs := SmoothRep.mem_centralOperatorSupport_of_subquotient e s hπA
      (SmoothRep.centralProjector_app_of_mem hd s π hπblock)
    exact hs (LinearMap.ext fun x => LinearMap.congr_fun hzero x)
  · intro hnonzero
    have hex : ∃ x : V, p s x ≠ 0 := by
      by_contra! hz
      exact hnonzero (LinearMap.ext hz)
    obtain ⟨x, hx⟩ := hex
    let C := (hd.1 A).choose
    let j := (hd.1 A).choose_spec.choose
    let hc := (hd.1 A).choose_spec.choose_spec.2.some
    let q := SmoothRep.cofanProjection hc s
    have hx' : SmoothRep.hom q x ≠ 0 := by
      intro hz
      apply hx
      change SmoothRep.hom (j s) (SmoothRep.hom q x) = 0
      rw [hz, map_zero]
    have : Nontrivial (C s) := ⟨⟨SmoothRep.hom q x, 0, hx'⟩⟩
    have hleft : Function.LeftInverse (SmoothRep.hom q) (SmoothRep.hom (j s)) :=
      fun y => congrArg (fun f : C s ⟶ C s => SmoothRep.hom f y)
        (SmoothRep.inj_cofanProjection_self hc s)
    have hCA : SmoothRep.IsSubrepresentation (C s) A := ⟨j s, hleft.injective⟩
    obtain ⟨π, hπ, hπC⟩ := SmoothRep.RenardIrreducibleExistence.exists_irreducible_subquotient
      (C s)
    have hC := (bernsteinBlockProperty_iff_saturated s (C s)).mp
      ((hd.1 A).choose_spec.choose_spec.1 s)
    exact ⟨π, smoothSubquotientTransitivity ℂ (rationalPoints G) _ _ _ hπC hCA.isSubquotient,
      hC π hπ hπC⟩

end Bernstein

end Langlands.Renard.AlgebraicFamily
