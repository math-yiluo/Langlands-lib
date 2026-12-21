import Langlands.Representation.Aubert.General.SubgroupOfModulus
import Langlands.Representation.Aubert.Twisted.InducedCoefficients

/-! # The two support models with Haar-normalized induction -/

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.Twisted.IndexTwo
open Langlands.Aubert.General

universe g r s
variable {G : Type g} [Group G] [TopologicalSpace G] {M : Subgroup G}

/-- The two descriptions of the Levi in the identity component. -/
def leviIntersection (H M : Subgroup G) : M.subgroupOf H ≃ₜ* H.subgroupOf M where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Restriction of the two cosets to a Levi containing the outside involution. -/
def levi {H : Subgroup G} (D : IndexTwo H) (M : Subgroup G) (hε : D.ε ∈ M) :
    IndexTwo (H.subgroupOf M) where
  ε := ⟨D.ε,hε⟩
  not_mem := D.not_mem
  mul_self := Subtype.ext D.mul_self
  mem_or m := D.mem_or m

/-- A parabolic decomposition in the full group and its restriction, with the
same radical contained in the identity component. -/
structure Parabolic (K : OpenSubgroup G) (M : Subgroup G) where
  P : Subgroup G
  U : Subgroup G
  dec : IsSemidirectDecomposition P M U
  closed : IsClosed (U : Set G)
  inside : U ≤ K.toSubgroup
  dec₀ : IsSemidirectDecomposition (P.subgroupOf K.toSubgroup) (M.subgroupOf K.toSubgroup)
    (U.subgroupOf K.toSubgroup)

namespace Parabolic
variable {K : OpenSubgroup G} (R : Parabolic K M)

/-- The full projection on the intersection agrees with the connected projection. -/
theorem projection (p : R.P.subgroupOf K.toSubgroup) :
    R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P p) =
      (leviIntersection K.toSubgroup M (R.dec₀.projection p)).val := by
  rw [R.dec.projection_eq_iff]
  exact R.dec₀.projection_inv_mul_mem p

theorem projection_mem (p : R.P.subgroupOf K.toSubgroup) :
    R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P p) ∈ K.toSubgroup.subgroupOf M := by
  rw [R.projection]
  exact Subtype.property _

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]

omit [NonarchimedeanGroup K.toSubgroup] in
/-- Restriction of the actual positive half-modulus. The parabolic itself need not
lie in the identity component. -/
theorem half :
    HaarModulus.closedHalfCharacter (R.U.subgroupOf K.toSubgroup)
      (R.closed.preimage continuous_subtype_val) _ R.dec₀.le_normalizer =
    (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer).comp
      (K.toSubgroup.subtype.subgroupComap R.P) := by
  apply MonoidHom.ext
  intro p
  unfold HaarModulus.closedHalfCharacter Jacquet.complexCharacter Jacquet.positiveHalfCharacter
  simp only [MonoidHom.comp_apply]
  have e := closedNormalizerCharacter_subgroupOf (M := K.toSubgroup) K.isClosed R.closed
    R.inside (p : K.toSubgroup) (R.dec.le_normalizer p.2)
  exact congrArg (fun x => (Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom)
    ((Units.map NNReal.sqrtHom.toMonoidHom) x)) e

/-- Normalized induction in the full group. -/
abbrev ind (A : SmoothRep.{0,g,r} ℂ M) := (normalizedInductionFunctor R.dec R.closed).obj A

/-- Normalized induction in the identity component, using coordinates on the
connected Levi inside the full Levi. -/
abbrev ind₀ (B : SmoothRep.{0,g,r} ℂ (K.toSubgroup.subgroupOf M)) :=
  (normalizedInductionFunctor R.dec₀ (R.closed.preimage continuous_subtype_val)).obj
    (SmoothRep.pullback (leviIntersection K.toSubgroup M) B)

theorem inducing₀ (B : SmoothRep.{0,g,r} ℂ (K.toSubgroup.subgroupOf M)) :
    inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
      (SmoothRep.pullback (leviIntersection K.toSubgroup M) B) =
    twist ((HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer).comp
      (K.toSubgroup.subtype.subgroupComap R.P))
      (B.representation.comp (connectedProjection K R.P R.dec.projection R.projection_mem)) := by
  unfold inducingRepresentation
  rw [R.half]
  congr 1
  have he : (leviIntersection K.toSubgroup M).toMonoidHom.comp R.dec₀.projection =
      connectedProjection K R.P R.dec.projection R.projection_mem := by
    ext p
    exact congrArg Subtype.val (R.projection p).symm
  exact congrArg (fun j => B.representation.comp j) he

variable (D : IndexTwo K.toSubgroup)

/-- A pair exchanged in the Levi induces a pair exchanged by the outside action
of the full group, in the two actual normalized induction functors. -/
def inducedPair (hε : D.ε ∈ M) {A : SmoothRep.{0,g,r} ℂ M}
    {B : SmoothRep.{0,g,s} ℂ (K.toSubgroup.subgroupOf M)}
    (S : (D.levi M hε).SupportModel A.representation B.representation) :
    D.SupportModel (R.ind A).representation (R.ind₀ B).representation := by
  change D.SupportModel (Induction.smoothInduced R.P (inducingRepresentation R.dec R.closed A))
    (Induction.smoothInduced _ (inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
      (SmoothRep.pullback (leviIntersection K.toSubgroup M) B)))
  rw [R.inducing₀]
  exact (leviPair K D R.P (R.dec.levi_le hε) R.dec.projection R.projection_mem S
    (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer)
    (R.dec.projection_levi ⟨D.ε,hε⟩)).induced

omit [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] in
/-- If the Levi is contained in the identity component, so is the parabolic. -/
theorem inside_of_levi (hM : M ≤ K.toSubgroup) : R.P ≤ K.toSubgroup := by
  intro x hx
  let p : R.P := ⟨x,hx⟩
  have h := K.toSubgroup.mul_mem (hM (R.dec.projection p).property)
    (R.inside (R.dec.projection_inv_mul_mem p))
  rwa [mul_inv_cancel_left] at h

/-- For a connected Levi use its original coefficients, in connected coordinates. -/
abbrev indFirst (hM : M ≤ K.toSubgroup) (A : SmoothRep.{0,g,r} ℂ M) :=
  (normalizedInductionFunctor R.dec₀ (R.closed.preimage continuous_subtype_val)).obj
    (SmoothRep.pullback (subgroupOfContinuousEquiv hM) A)

/-- Extension by zero gives the first summand for a connected parabolic, with
the connected Haar normalization. -/
def inducedInside (hM : M ≤ K.toSubgroup) (A : SmoothRep.{0,g,r} ℂ M) :
    D.SupportModel (R.ind A).representation (R.indFirst hM A).representation := by
  have he : inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
      (SmoothRep.pullback (subgroupOfContinuousEquiv hM) A) =
      Induction.openSubgroupInducingRepresentation R.P K (inducingRepresentation R.dec R.closed A) := by
    unfold inducingRepresentation
    rw [R.half]
    apply MonoidHom.ext
    intro p
    change (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer
      (K.toSubgroup.subtype.subgroupComap R.P p) : ℂ) •
        A.representation (subgroupOfContinuousEquiv hM (R.dec₀.projection p)) =
      (_ : ℂ) • A.representation (R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P p))
    rw [R.projection]
    rfl
  change D.SupportModel (Induction.smoothInduced R.P (inducingRepresentation R.dec R.closed A))
    (Induction.smoothInduced _ (inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
      (SmoothRep.pullback (subgroupOfContinuousEquiv hM) A)))
  rw [he]
  exact inducedModel K D _ _ (R.inside_of_levi hM)

end Parabolic
end Langlands.Aubert.Twisted.IndexTwo
