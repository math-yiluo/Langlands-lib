import Langlands.Representation.Aubert.Twisted.ConnectedLength
import Langlands.Representation.Aubert.Twisted.NormalizedMaps

/-! # Normalized induction when the parabolic meets both components -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.Twisted.IndexTwo.Parabolic
open Langlands.Aubert.General _root_.CategoryTheory Langlands.Induction
open scoped NNReal

universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] {K : OpenSubgroup G} (D : IndexTwo K.toSubgroup)

section
variable [IsTopologicalGroup G] {P : Subgroup G}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ P V}
    {π : Representation ℂ (P.subgroupOf K.toSubgroup) V}

private def restrictEquiv (h : D.ε ∈ P) (e : π = openSubgroupInducingRepresentation P K σ) :
    Representation.Equiv ((smoothInduced P σ).comp K.toSubgroup.subtype) (smoothInduced _ π) := by
  rw [e]
  exact stableModel K D P σ h

private theorem restrictEquiv_eval (h : D.ε ∈ P) (e : π = openSubgroupInducingRepresentation P K σ)
    (f : SmoothFunctions P σ) (k : K) :
    eval _ π (restrictEquiv D h e f) k = eval P σ f k := by
  subst π
  rfl

end

private theorem positive_involution {P : Type g} [Group P] (χ : P →* ℝ≥0ˣ) (p : P)
    (hp : p * p = 1) : (Jacquet.complexCharacter χ p : ℂ) = 1 := by
  have a : (χ p : ℝ≥0) * (χ p : ℝ≥0) = 1 := by
    rw [← Units.val_mul, ← map_mul, hp, map_one, Units.val_one]
  have b : (χ p : ℝ≥0) = 1 := by
    simpa only [NNReal.sqrt_mul_self, NNReal.sqrt_one] using congrArg NNReal.sqrt a
  rw [Jacquet.complexCharacter_apply, b, NNReal.coe_one, Complex.ofReal_one]

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {M : Subgroup G} (R : Parabolic K M) (hε : D.ε ∈ M) (A : SmoothRep.{0,g,r} ℂ M)

local notation "H" => K.toSubgroup.subgroupOf M
local notation "res" => SmoothRep.restrictSubgroup
local notation "subind" => inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
  (SmoothRep.pullback (leviIntersection K.toSubgroup M) (res H A))

/-- On the connected group, restriction of full induction is induction
of the restriction, with the normalized action on both sides. -/
def stableIso : res K.toSubgroup (R.ind A) ≅ R.ind₀ (res H A) :=
  SmoothRep.mkIso (restrictEquiv D (R.dec.levi_le hε) (R.restriction_inducing A))

theorem stableIso_eval (f : R.ind A) (k : K) :
    eval _ subind (SmoothRep.hom (R.stableIso D hε A).hom f) k =
      eval R.P (inducingRepresentation R.dec R.closed A) f k :=
  restrictEquiv_eval D (R.dec.levi_le hε) (R.restriction_inducing A) f k

omit [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] in
theorem inducing_epsilon :
    inducingRepresentation R.dec R.closed A ⟨D.ε,R.dec.levi_le hε⟩ =
      A.representation ⟨D.ε,hε⟩ := by
  let p : R.P := ⟨D.ε,R.dec.levi_le hε⟩
  have hp : p * p = 1 := Subtype.ext D.mul_self
  have h : (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer p : ℂ) = 1 :=
    positive_involution _ p hp
  change (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer p : ℂ) •
    A.representation (R.dec.projection p) = _
  have e : R.dec.projection p = ⟨D.ε,hε⟩ := R.dec.projection_levi ⟨D.ε,hε⟩
  rw [h, one_smul, e]

/-- In the single connected model the outside action is conjugation
of the argument followed by the actual Levi operator. -/
theorem stableIso_epsilon (f : R.ind A) (k : K) :
    eval _ subind (SmoothRep.hom (R.stableIso D hε A).hom ((R.ind A).representation D.ε f)) k =
      A.representation ⟨D.ε,hε⟩
        (eval _ subind (SmoothRep.hom (R.stableIso D hε A).hom f) (D.conjugation k)) := by
  erw [R.stableIso_eval, R.stableIso_eval D hε A f (D.conjugation k), ← R.inducing_epsilon D hε A]
  exact stableModel_epsilon K D R.P (inducingRepresentation R.dec R.closed A)
    (R.dec.levi_le hε) f k

theorem stableIso_natural {A A' : SmoothRep.{0,g,r} ℂ M} (a : A ⟶ A') :
    (SmoothRep.restrictSubgroupFunctor K.toSubgroup).map (R.indMap a) ≫ (R.stableIso D hε A').hom =
      (R.stableIso D hε A).hom ≫ R.ind₀Map ((SmoothRep.restrictSubgroupFunctor H).map a) := by
  ext f
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change eval _ (inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
      (SmoothRep.pullback (leviIntersection K.toSubgroup M) (res H A')))
      (SmoothRep.hom (R.stableIso D hε A').hom (SmoothRep.hom (R.indMap a) f)) k =
    SmoothRep.hom a (eval _ (inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
      (SmoothRep.pullback (leviIntersection K.toSubgroup M) (res H A)))
      (SmoothRep.hom (R.stableIso D hε A).hom f) k)
  erw [R.stableIso_eval, R.stableIso_eval]
  rfl

/-- Functorial single-support restriction, including arbitrary full Levi maps. -/
def stableRestriction :
    normalizedInductionFunctor.{g,r} R.dec R.closed ⋙ SmoothRep.restrictSubgroupFunctor K.toSubgroup ≅
      SmoothRep.restrictSubgroupFunctor H ⋙ R.ind₀Functor :=
  NatIso.ofComponents (R.stableIso D hε) (fun a => R.stableIso_natural D hε a)

end Langlands.Aubert.Twisted.IndexTwo.Parabolic
