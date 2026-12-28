import Langlands.Endoscopy.Weighted.ComponentPowerSubgroup
import Langlands.Endoscopy.Weighted.DegreeZeroTwists
import Langlands.GroupScheme.BaseChangeReflection

/-! # A finite type degree-zero group from integral component degrees -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000
universe u

namespace ComponentPower
variable {k : Type u} [Field k]

private theorem compact_of_finite [IsAlgClosed k] (H : GroupScheme (Spec (.of k)))
    [LocallyOfFiniteType H.X.hom] [Finite (_root_.ConnectedComponents H.X.left)] :
    CompactSpace H.X.left := by
  let i := (finiteTypeIdentityComponentι H).hom.hom.left
  have := quasiCompact_of_locallyOfFiniteType_connected (finiteTypeIdentityComponent H)
  have : CompactSpace (finiteTypeIdentityComponent H).X.left :=
    QuasiCompact.compactSpace_of_compactSpace (finiteTypeIdentityComponent H).X.hom
  choose p hp using pointComponent_surjective_of_isAlgClosed H
  let t (c : _root_.ConnectedComponents H.X.left) := SchemeAction.translationIso
    (ModObj.regular H.X) (p c)
  have hu : Set.univ = ⋃ c, Set.range (i ≫ (t c).hom.left) := by
    refine Set.eq_univ_of_forall (s := ⋃ c, Set.range (i ≫ (t c).hom.left)) ?_ |>.symm
    intro y
    let c := ConnectedComponents.mk y
    let z := (t c).inv.left y
    have hz : (t c).hom.left z = y := by
      change ((t c).inv ≫ (t c).hom).left y = y
      rw [Iso.inv_hom_id]
      rfl
    have he : ConnectedComponents.mk z = pointComponent H 1 := by
      apply (translationComponents H (p c)).injective
      rw [translationComponents_pointComponent, mul_one, hp]
      exact congrArg ConnectedComponents.mk hz
    have hi : z ∈ Set.range i := by
      rw [show Set.range i = identitySet H from FiniteType.range_finiteTypeIdentityComponentι H]
      change z ∈ connectedComponent (identityPoint H)
      rw [← connectedComponents_preimage_singleton]
      exact he
    obtain ⟨a,ha⟩ := hi
    exact Set.mem_iUnion.mpr ⟨c,a,by rw [Scheme.Hom.comp_apply, ha, hz]⟩
  rw [← isCompact_univ_iff, hu]
  exact isCompact_iUnion fun c => isCompact_range (i ≫ (t c).hom.left).continuous

/-- Quasi-compactness can be detected on the geometric component quotient. -/
theorem quasiCompact_of_finite (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Finite (componentGroup k G)] : QuasiCompact G.X.hom := by
  let K := AlgebraicClosure k
  let H := baseChanged k K G.toGrp
  let q := baseMap k K
  have : LocallyOfFiniteType H.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  obtain ⟨e, _⟩ := (pointComponents k G).2.2
  have : Finite (_root_.ConnectedComponents H.X.left) := Finite.of_surjective _ e.surjective
  have : CompactSpace (pullback G.X.hom q : Scheme) := compact_of_finite H
  have : Surjective q := (fieldExtension_fpqc k K).1
  let f := pullback.fst G.X.hom q
  have : CompactSpace G.X.left := by
    rw [← isCompact_univ_iff, ← f.surjective.range_eq]
    exact isCompact_range f.continuous
  exact quasiCompact_of_compactSpace _

end ComponentPower
namespace ToralMonodromy
open Nonstandard ComponentPower
variable {k : Type u} [Field k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] {D : BasedDatum} {Γ : Type*} [Group Γ] (m : Γ →* D.datum.Aut)

/-- Order of the finite group of degree-zero cocharacter classes. -/
def degreeOrder : ℕ := Nat.card (LinearMap.ker (degree m))

theorem degreeOrder_pos : 0 < degreeOrder m := by
  have := finite_ker_degree m
  exact Nat.card_pos

theorem killed_iff_degree_zero (v : Classes m) : degreeOrder m • v = 0 ↔ degree m v = 0 := by
  constructor
  · intro h
    have ht := congrArg (degree m) h
    rw [map_nsmul, map_zero] at ht
    exact (smul_eq_zero.mp ht).resolve_left (degreeOrder_pos m).ne'
  · intro h
    let z : LinearMap.ker (degree m) := ⟨v, h⟩
    have := finite_ker_degree m
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := z))

/-- The subgroup giving degree zero when components are the cocharacter coinvariants. -/
abbrev degreeGroup := ComponentPower.group G (degreeOrder m)

variable (e : componentGroup k G ≃* Multiplicative (Classes m))

theorem mem_degreeGroup (x : geometricPoints k G) :
    x ∈ (points G (degreeOrder m)).range ↔ degree m (e (componentProjection k G x)).toAdd = 0 := by
  rw [mem_points, ← killed_iff_degree_zero, ← e.injective.eq_iff, map_pow, map_one]
  exact Multiplicative.toAdd.injective.eq_iff.symm

/-- The component coordinate of an element of the degree group. -/
def degreeCoordinate : geometricPoints k (degreeGroup G m) →* Multiplicative (Classes m) :=
  e.toMonoidHom.comp ((componentProjection k G).comp (points G (degreeOrder m)))

theorem degreeCoordinate_ker :
    (degreeCoordinate G m e).ker = (neutralInclusion k (degreeGroup G m)).range := by
  ext x
  change e (componentProjection k G (points G (degreeOrder m) x)) = 1 ↔ _
  rw [← map_one e, e.injective.eq_iff, mem_neutral]
  exact QuotientGroup.eq_one_iff _

theorem degreeCoordinate_image (v : Classes m) :
    Multiplicative.ofAdd v ∈ (degreeCoordinate G m e).range ↔ degree m v = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    change degree m (Multiplicative.ofAdd v).toAdd = 0
    rw [← hx]
    exact (mem_degreeGroup G m e _).mp ⟨x,rfl⟩
  · intro hv
    obtain ⟨x,hx⟩ := (e.surjective.comp (pointComponents k G).1) (Multiplicative.ofAdd v)
    change e (componentProjection k G x) = Multiplicative.ofAdd v at hx
    have hm : x ∈ (points G (degreeOrder m)).range := (mem_degreeGroup G m e x).mpr (by rw [hx]; exact hv)
    obtain ⟨z,rfl⟩ := hm
    exact ⟨z,hx⟩

include e in
theorem degreeGroup_quasiCompact : QuasiCompact (degreeGroup G m).X.hom := by
  let f := degreeCoordinate G m e
  have hf : Finite f.range := by
    have := finite_ker_degree m
    let g : f.range → LinearMap.ker (degree m) := fun z =>
      ⟨z.val.toAdd, (degreeCoordinate_image G m e _).mp z.property⟩
    apply Finite.of_injective g
    intro a b h
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    exact congrArg (fun v : LinearMap.ker (degree m) => v.val) h
  have : Finite (componentGroup k (degreeGroup G m)) := by
    let h := (QuotientGroup.quotientMulEquivOfEq (degreeCoordinate_ker G m e).symm).trans
      (QuotientGroup.quotientKerEquivRange f)
    exact Finite.of_injective h h.injective
  exact quasiCompact_of_finite _

variable [Finite k]

/-- An equivariant full component calculation induces a presentation for counting twists. -/
def degreePresentation (τ : D.datum.Aut)
    (h : ∀ (x : geometricPoints k G) (y : D.Y),
      (e (componentProjection k G x)).toAdd = project m y →
      (e (componentProjection k G (geometricFrobeniusOnPoints k G.toGrp x))).toAdd =
        project m (τ.coweightEquiv.symm y)) : TwistAverage.DegreePresentation m k (degreeGroup G m) τ where
  coordinate := degreeCoordinate G m e
  neutral := degreeCoordinate_ker G m e
  image := degreeCoordinate_image G m e
  frobenius x y hx := by
    have he := h (points G (degreeOrder m) x) y hx
    have hc := points_conjugate G (degreeOrder m)
      (FiniteField.geometricFrobenius k (AlgebraicClosure k)) x
    change (e (componentProjection k G (points G (degreeOrder m) _))).toAdd = _
    exact (congrArg (fun z => (e (componentProjection k G z)).toAdd) hc).trans he

end ToralMonodromy
end Langlands.Endoscopy.Weighted
