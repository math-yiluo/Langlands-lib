import Langlands.Representation.Aubert.Twisted.NormalizedSupports
import Langlands.Representation.Category.RestrictionSubquotients
import Langlands.Representation.CuspidalSupport.QuasicuspidalFiniteLengthProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelFiniteRestrictionProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport
import Langlands.Representation.Smooth.FiniteLengthInduction

/-! # Finite length of normalized induction across an open normal subgroup -/

noncomputable section
set_option autoImplicit false
namespace Langlands
open scoped _root_.MonoidAlgebra
open FiniteIndexRestriction
universe g r
variable {G : Type g} [Group G] [TopologicalSpace G]

/-- Restricting to a normal subgroup of finite index preserves finite length. -/
theorem SmoothRep.restrictSubgroup_preservesFiniteLength (H : Subgroup G) [H.Normal]
    [H.FiniteIndex] : SmoothRep.PreservesFiniteLength (SmoothRep.restrictSubgroupFunctor.{g,r} H) := by
  apply SmoothRep.preservesFiniteLength_of_irreducibles
  · intro A B C f g _ _ _ h
    exact h
  intro A hA
  obtain ⟨m, W, hW, hspan⟩ := exists_finite_atoms A.representation H hA
  exact CuspidalSupport.isFiniteLength_of_finite_irreducible_family _ W
    (fun i => isIrreducible_toRepresentation_of_isAtom (W i) (hW i)) hspan

namespace Induction
variable [IsTopologicalGroup G] (P : Subgroup G) (K : OpenSubgroup G) [K.toSubgroup.Normal]
  {V : Type r} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V)

local notation "I" => smoothInduced (P.comap K.toSubgroup.subtype)
  (openSubgroupInducingRepresentation P K σ)

/-- The section on the coset `K x`, with the right action conjugated by `x`. -/
def cosetRestriction (x : G) : Representation.IntertwiningMap
    ((smoothInduced P σ).comp K.toSubgroup.subtype) ((I).comp (MulAut.conjNormal x).toMonoidHom) where
  toFun f := openSubgroupInductionRestrict P K σ (smoothInduced P σ x f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change f.1.1 ((k.val * x) * h.val) = f.1.1 ((k.val * (x * h.val * x⁻¹)) * x)
    simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- The restrictions separate sections even when `P K` is proper. -/
theorem cosetRestriction_jointly_injective (f f' : SmoothFunctions P σ)
    (h : ∀ c : G ⧸ K.toSubgroup, cosetRestriction P K σ c.out f = cosetRestriction P K σ c.out f') :
    f = f' := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨k, hk, e⟩ := exists_mem_mul_out K.toSubgroup x
  rw [e]
  exact congrArg (fun w => w.1.1 ⟨k,hk⟩) (h (QuotientGroup.mk x))

/-- A section is detected by the finite product of its coset restrictions. -/
theorem finiteLength_of_cosetRestriction [K.toSubgroup.FiniteIndex]
    (hI : IsFiniteLength ℂ[K.toSubgroup] (I).asModule) :
    IsFiniteLength ℂ[G] (smoothInduced P σ).asModule := by
  apply CuspidalSupport.QuasicuspidalFiniteLength.finiteLength_of_restriction _ K.toSubgroup
  let T (c : G ⧸ K.toSubgroup) : Representation ℂ K.toSubgroup
      (SmoothFunctions (P.comap K.toSubgroup.subtype) (openSubgroupInducingRepresentation P K σ)) :=
    (I).comp (MulAut.conjNormal c.out).toMonoidHom
  have ht (c : G ⧸ K.toSubgroup) : IsFiniteLength ℂ[K.toSubgroup] (T c).asModule :=
    (FiniteLengthAssembly.finiteLength_comp_surjective_iff I
      (MulAut.conjNormal c.out).toMonoidHom (MulAut.conjNormal c.out).surjective).mp hI
  let F := LinearMap.pi fun c : G ⧸ K.toSubgroup =>
    Representation.IntertwiningMap.equivLinearMapAsModule _ _ (cosetRestriction P K σ c.out)
  have hi : Function.Injective F := fun f f' h =>
    cosetRestriction_jointly_injective P K σ f f' fun c => congrFun h c
  have : ∀ c, IsNoetherian ℂ[K.toSubgroup] (T c).asModule := fun c =>
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (ht c)).1
  have : ∀ c, IsArtinian ℂ[K.toSubgroup] (T c).asModule := fun c =>
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (ht c)).2
  have hp : IsFiniteLength ℂ[K.toSubgroup] (∀ c, (T c).asModule) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  exact IsFiniteLength.of_injective hp hi
end Induction

namespace Aubert.Twisted.IndexTwo.Parabolic
open Aubert.General SmoothRep
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {M : Subgroup G}
  {K : OpenSubgroup G} [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
  (R : Parabolic K M)

set_option backward.isDefEq.respectTransparency.types false in
/-- The normalized inducing action restricts to normalized induction data on
`K` since the unipotent radical is contained in `K`. -/
theorem restriction_inducing (A : SmoothRep.{0,g,r} ℂ M) :
    inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
        (pullback (leviIntersection K.toSubgroup M) (restrictSubgroup (K.toSubgroup.subgroupOf M) A)) =
      Induction.openSubgroupInducingRepresentation R.P K (inducingRepresentation R.dec R.closed A) := by
  unfold inducingRepresentation
  rw [R.half]
  apply MonoidHom.ext
  intro p
  change (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer
    (K.toSubgroup.subtype.subgroupComap R.P p) : ℂ) •
      A.representation (leviIntersection K.toSubgroup M (R.dec₀.projection p)).val =
    (_ : ℂ) • A.representation (R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P p))
  rw [R.projection]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Length preservation passes from the intersection with an open normal
subgroup of finite index to the full parabolic. -/
theorem preservesFiniteLength [K.toSubgroup.Normal] [K.toSubgroup.FiniteIndex]
    (hI : PreservesFiniteLength (normalizedInductionFunctor.{g,r} R.dec₀
      (R.closed.preimage continuous_subtype_val))) :
    PreservesFiniteLength (normalizedInductionFunctor.{g,r} R.dec R.closed) := by
  intro A ha
  have hl := restrictSubgroup_preservesFiniteLength (K.toSubgroup.subgroupOf M) A ha
  have hi := hI _ (pullbackFunctor_preservesFiniteLength (leviIntersection K.toSubgroup M) _ hl)
  apply Induction.finiteLength_of_cosetRestriction R.P K (inducingRepresentation R.dec R.closed A)
  rw [← R.restriction_inducing A]
  exact hi

end Aubert.Twisted.IndexTwo.Parabolic
end Langlands
