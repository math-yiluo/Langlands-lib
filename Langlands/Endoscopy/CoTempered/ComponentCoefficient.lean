import Langlands.Endoscopy.CoTempered.ComponentTransfer
import Langlands.Representation.Aubert.Twisted.StableInduction

/-! # The inducing coefficient in the single connected model -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.InductionChart
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction IndexTwo
open _root_.Topology

universe g g' r s y
variable {G : Type g} [Group G] [TopologicalSpace G]

section Transport
variable [IsTopologicalGroup G] {K : Subgroup G} {D : IndexTwo K}
    {G' : Type g'} [Group G'] [TopologicalSpace G']
    {K' : Subgroup G'} {D' : IndexTwo K'} {I : InductionChart D D'}
    {X : Type r} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ K' X}
    {Y : Type s} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ K Y}
    {Z : Type y} [AddCommGroup Z] [Module ℂ Z] {τ : Representation ℂ K Z}
    {A : ECR.TwistedExtension D'.conjugation π}

/-- Transport an induced model across an isomorphism respecting the outside operator. -/
theorem Matches.comap {T : Module.End ℂ Y} {U : Module.End ℂ Z}
    (h : I.Matches A σ T) (e : τ.Equiv σ) (he : ∀ v, e (U v) = T (e v)) :
    I.Matches A τ U := by
  obtain ⟨q, hq⟩ := h
  refine ⟨e.trans q, fun v z => ?_⟩
  change eval I.P _ (q (e (U v))) z = A.op (eval I.P _ (q (e v)) _)
  rw [he]
  exact hq (e v) z

/-- An equality on the inducing representation suffices, even when the
function space on which the restricted model acts depends on that representation. -/
theorem matches_of_inducing_eq {T : Module.End ℂ Y} {ξ : Representation ℂ I.P X}
    (h : ξ = (twist I.χ π).comp I.p) (e : σ.Equiv (smoothInduced I.P ξ))
    (he : ∀ v z, eval I.P ξ (e (T v)) z = A.op (eval I.P ξ (e v) (D.conjugation z))) :
    I.Matches A σ T := by
  subst ξ
  exact ⟨e, he⟩

end Transport

section Parabolic
variable {K : OpenSubgroup G} (D : IndexTwo K.toSubgroup) {M : Subgroup G}
    (R : Parabolic K M) (hε : D.ε ∈ M)

local notation "H" => K.toSubgroup.subgroupOf M
local notation "P₀" => R.P.subgroupOf K.toSubgroup
local notation "p₀" => connectedProjection K R.P R.dec.projection R.projection_mem
local notation "εP" => (Subtype.mk D.ε (R.dec.levi_le hε) : R.P)
local notation "εM" => (Subtype.mk D.ε hε : M)

private theorem projection_continuous (hp : Continuous R.dec.projection) : Continuous p₀ :=
  (hp.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

private theorem projection_open [IsTopologicalGroup G] (hp : Continuous R.dec.projection) : IsOpenMap p₀ := by
  have hc := projection_continuous R hp
  let s : H → P₀ := fun x => ⟨⟨x.val.val,x.property⟩,R.dec.levi_le x.val.property⟩
  have hs : Continuous s :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (IsQuotientMap.of_inverse hs hc (fun m => Subtype.ext (R.dec.projection_levi m.val)))).isOpenMap

include hε in
private theorem stable_parabolic (x : K.toSubgroup) : D.conjugation x ∈ P₀ ↔ x ∈ P₀ := by
  have step (y : K.toSubgroup) (hy : y ∈ P₀) : D.conjugation y ∈ P₀ :=
    R.P.mul_mem (R.P.mul_mem (R.dec.levi_le hε) hy) (R.dec.levi_le hε)
  exact ⟨fun h => D.conjugation_conjugation x ▸ step (D.conjugation x) h, step x⟩

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

variable (hcP : IsClosed (R.P.subgroupOf K.toSubgroup : Set K.toSubgroup))
variable (hkP : CompactSpace (Induction.LeftQuotient (R.P.subgroupOf K.toSubgroup)))
    (hp : Continuous R.dec.projection)

local notation "δ" => HaarModulus.closedHalfCharacter R.U R.closed M R.dec.levi_le_normalizer

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem projection_conj (x : P₀) :
    p₀ ⟨D.conjugation x, (stable_parabolic D R hε x).2 x.2⟩ =
      (D.levi M hε).conjugation (p₀ x) := by
  apply Subtype.ext
  change R.dec.projection (εP * K.toSubgroup.subtype.subgroupComap R.P x * εP) =
    εM * R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P x) * εM
  have hh : R.dec.projection εP = εM := R.dec.projection_levi εM
  rw [map_mul, map_mul, hh]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem invariant_levi (χ : M →* ℂˣ) (x : H) :
    χ ((D.levi M hε).conjugation x) = χ x.val := by
  change χ (εM * x.val * εM) = χ x.val
  rw [map_mul, map_mul, mul_right_comm, ← map_mul,
    show εM * εM = 1 from Subtype.ext D.mul_self, map_one, one_mul]

private theorem smooth_levi : IsOpen (((δ).comp (H).subtype).ker : Set H) :=
  (HaarModulus.isOpen_ker_closedHalfCharacter R.U R.closed M
    R.dec.levi_le_normalizer).preimage (show Continuous (H).subtype from continuous_subtype_val)

/-- Use the full projection and the full positive half-modulus, both restricted
in the coordinates of the connected Levi inside the full Levi. -/
def ofParabolic : InductionChart D (D.levi M hε) :=
  @InductionChart.mk G _ _ K.toSubgroup M _ _ H D (D.levi M hε) P₀ hcP hkP
    (stable_parabolic D R hε) p₀
    (projection_continuous R hp)
    (projection_open R hp) (projection_conj D R hε) ((δ).comp (H).subtype)
    (smooth_levi R) (invariant_levi D hε δ)

variable [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    (A : SmoothRep.{0,g,r} ℂ M)

local notation "subind" => inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
  (SmoothRep.pullback (leviIntersection K.toSubgroup M) (SmoothRep.restrictSubgroup H A))
local notation "I₀" => ofParabolic D R hε hcP hkP hp

/-- Restriction of the actual normalized inducing representation. -/
theorem inducing_eq (hδ : IsUnimodularModulus R.U R.closed) :
    subind = (twist (I₀).χ (A.representation.comp (H).subtype)).comp (I₀).p := by
  rw [R.inducing₀, closedHalfCharacter_eq_comp_projection R.dec R.closed hδ]
  rfl

/-- The full normalized induction has the prescribed model on the identity
component with the actual outside action of its Levi coefficient. -/
theorem matches_ind (hδ : IsUnimodularModulus R.U R.closed) :
    (I₀).Matches (ComponentFamily.extension (D.levi M hε) A.representation)
      ((R.ind A).representation.comp K.toSubgroup.subtype) ((R.ind A).representation D.ε) := by
  exact matches_of_inducing_eq (inducing_eq D R hε hcP hkP hp A hδ)
    (SmoothRep.equivOfIso (R.stableIso D hε A)) (R.stableIso_epsilon D hε A)

/-- A full-group equivalence to the normalized induction suffices to identify
both the restricted representation and its outside operator. -/
theorem matches_of_ind_equiv (hδ : IsUnimodularModulus R.U R.closed)
    {Y : Type s} [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ G Y}
    (q : ρ.Equiv (R.ind A).representation) :
    (I₀).Matches (ComponentFamily.extension (D.levi M hε) A.representation)
      (ρ.comp K.toSubgroup.subtype) (ρ D.ε) := by
  let q₀ : Representation.Equiv (ρ.comp K.toSubgroup.subtype)
      ((R.ind A).representation.comp K.toSubgroup.subtype) :=
    { toLinearEquiv := q.toLinearEquiv
      isIntertwining' k := q.isIntertwining' k.val }
  exact (matches_ind D R hε hcP hkP hp A hδ).comap q₀
    (Representation.IntertwiningMap.isIntertwining _ _ q.toIntertwiningMap D.ε)

end Parabolic
end Langlands.Endoscopy.CoTempered.ComponentEuler.InductionChart
