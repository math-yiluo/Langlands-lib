import Langlands.Stabilization.Local.WeightedPadic.InducedBruhat
import Langlands.Stabilization.Local.WeightedPadic.InducedTemperedStatement
import Langlands.Stabilization.Local.WeightedPadic.InducedModulus
import Langlands.Stabilization.Local.TwistedIwasawaProof
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedStatement
import Langlands.Representation.Unitary.Restriction

/-! # Tempered constituents and the positive form on twisted sections -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  (Q : SourceLevi M N) (d : Weighted.HeightImage N.α ≃+ Γ)
  (τ : TemperedOmega.{u} N) (R₀ : ∀ ν, sections Q d τ 0 ≃ₗ[ℂ] sections Q d τ ν)
  (I : InducedAction Γ (rationalPoints M.G) (sections Q d τ 0))
  (hM : AdmissibleCharacter M) (hI : Induces Q d τ R₀ I) (ν : RealTorus Γ)
  (hIw : TwistedIwasawa.Statement)

namespace InducedSections

omit [CharZero F] in
include hI hM in
private theorem originPairing (b : InvariantPositiveForm τ.π.representation)
    (hb : ∀ v w, b.inner (τ.A v) (τ.A w) = b.inner v w)
    (v w : sections Q d τ 0) (x : rationalPoints M.G) :
    b.inner ((R₀ ν (I.ρ ν Q.L.z (I.origin ν v))).val (originAd Q x))
      ((R₀ ν (I.ρ ν Q.L.z (I.origin ν w))).val (originAd Q x)) =
    (((Q.L.chart.root 1 ^ 2 : ℝ≥0) : ℝ) : ℂ) * b.inner ((R₀ ν v).val x) ((R₀ ν w).val x) := by
  have hx : originAd Q x * Q.L.z = (rationalTwist M.α).right (Q.L.chart.j 1) x := by
    rw [Q.L.origin, map_one, one_mul]
    exact ((rationalTwist M.α).right_eq_left_ad Q.L.z x).symm
  rw [hI.2 ν _ v _ 1 x hx, hI.2 ν _ w _ 1 x hx]
  have hz : (Weighted.twistedHeight N.α).height 1 = 0 := by
    change 0 + (Weighted.twistedHeight N.α).linear 0 = 0
    rw [map_zero, add_zero]
  have h0 : phase (0 : Γ) ν = 1 := by simp [phase]
  simp only [hz, map_zero, h0, mul_one, map_one, Module.End.one_apply]
  let : InnerProductSpace.Core ℂ τ.π := b.toInnerProductCore
  rw [b.smul_left, InnerProductSpace.Core.inner_smul_right, hb, ← mul_assoc,
    Complex.conj_mul', norm_mul, hM.1, one_mul, Complex.norm_real, Real.norm_of_nonneg
      (NNReal.coe_nonneg _), NNReal.coe_pow, Complex.ofReal_pow]

section Comparison
variable {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace G]
  {P L U : Subgroup G} (h : IsSemidirectDecomposition P L U) (hU : IsClosed (U : Set G))
  (A : SmoothRep.{0,0,u} ℂ L)

private theorem section_pairing (b : InvariantPositiveForm A.representation)
    (f j : Induction.SmoothFunctions P (inducingRepresentation h hU A)) (q : P) (x : G) :
    b.inner (f.val.val (q.val * x)) (j.val.val (q.val * x)) =
      (((HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0) : ℝ) : ℂ) *
        b.inner (f.val.val x) (j.val.val x) :=
  normalizedInduction_pairing_covariant h hU A b f j q x

private def section_map {W : Type u} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G W}
    (i : ρ.IntertwiningMap ((normalizedInductionFunctor h hU).obj A).representation) :
    ρ.IntertwiningMap (Induction.smoothInduced P (inducingRepresentation h hU A)) := i

end Comparison

omit [CharZero F] in
private theorem covariant (b : InvariantPositiveForm τ.π.representation)
    [LocallyCompactSpace (pointImage Q.L.incl)]
    (f j : Induction.SmoothFunctions (pointImage Q.L.incl) (inducing Q d τ ν))
    (q : pointImage Q.L.incl) (x : rationalPoints M.G) :
    b.inner (f.val.val (q.val * x)) (j.val.val (q.val * x)) =
    ((Measure.modularCharacter q : ℝ) : ℂ) * b.inner (f.val.val x) (j.val.val x) := by
  let A := SmoothRep.pullback (leviEquiv Q).symm (twistLevi d τ ν)
  let b' : InvariantPositiveForm A.representation :=
    (b.twist (character d ν) (character_norm d ν)).comp (leviEquiv Q).symm.toMonoidHom
  have hc := modularCharacter_pointImage_of_unimodularity
    RationalPointFamily.rationalReductiveUnimodularity standardCocharacter M.D.reductive
    Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition
  rw [hc q]
  exact section_pairing (decomp Q) (radicalClosed Q) A b' f j q x

private def toInduction (hI : Induces Q d τ R₀ I) : (I.ρ ν).IntertwiningMap
    (Induction.smoothInduced (pointImage Q.L.incl) (inducing Q d τ ν)) :=
  section_map (decomp Q) (radicalClosed Q)
    (SmoothRep.pullback (leviEquiv Q).symm (twistLevi d τ ν)) (embed Q d τ R₀ I ν hI)

omit [CharZero F] in
private theorem toInduction_inj : Function.Injective (toInduction Q d τ R₀ I ν hI) := by
  intro f g he
  apply (R₀ ν).injective
  apply Subtype.ext
  exact congrArg (fun x : Induction.SmoothFunctions (pointImage Q.L.incl)
    (inducing Q d τ ν) => x.val.val) he

omit [CharZero F] in
include hM hI in
private theorem origin_eval (b : InvariantPositiveForm τ.π.representation)
    (hb : ∀ v w, b.inner (τ.A v) (τ.A w) = b.inner v w)
    (v w : sections Q d τ 0) (x : rationalPoints M.G) :
    let ev := fun f y => Induction.eval (pointImage Q.L.incl) (inducing Q d τ ν)
      (toInduction Q d τ R₀ I ν hI f) y
    b.inner (ev (I.ρ ν Q.L.z (I.origin ν v)) (originAd Q x))
            (ev (I.ρ ν Q.L.z (I.origin ν w)) (originAd Q x)) =
    (((Q.L.chart.root 1 ^ 2 : ℝ≥0) : ℝ) : ℂ) * b.inner (ev v x) (ev w x) :=
  originPairing Q d τ R₀ I hM hI ν b hb v w x

include hM hI hIw in
theorem unitary : ∃ H : InvariantPositiveForm (I.ρ ν),
    ∀ v w, H.inner (I.origin ν v) (I.origin ν w) = H.inner v w := by
  obtain ⟨b, hb⟩ := τ.unitary
  have hP := isClosed_pointImage Q.L.incl Q.L.parabolic.isClosedSubgroup
  have : LocallyCompactSpace (pointImage Q.L.incl) := hP.locallyCompactSpace
  have : CompactSpace (Induction.LeftQuotient (pointImage Q.L.incl)) :=
    arbitraryParabolicQuotientCompact F M.G M.D.reductive _ Q.L.incl Q.L.parabolic
  obtain ⟨a, ha, ht⟩ := parabolic_action Q hIw
  let T := fun v => I.ρ ν Q.L.z (I.origin ν v)
  have htw := exists_twisted_form (pointImage Q.L.incl) hP (unimodular M)
    (originAd Q) a (originAd_haar Q hIw) ha (inducing Q d τ ν) b.toInnerProductCore
    (covariant Q d τ ν b) (ρ := I.ρ ν) (toInduction Q d τ R₀ I ν hI)
    (toInduction_inj Q d τ R₀ I hI ν) T (fun v w x => by
      rw [ht]
      exact origin_eval Q d τ R₀ I hM hI ν b hb v w x)
  obtain ⟨H, hH⟩ := htw
  exact ⟨H, fun v w => (H.invariant Q.L.z (I.origin ν v) (I.origin ν w)).symm.trans (hH v w)⟩

end InducedSections

open InducedSections

include hM hI in
/-- Transfer finite length, unitarity at the twisted origin, and analytic temperedness
through normalized induction in the common compact picture. -/
theorem inducedTemperedConstituents
    (criterion : NormalizedExponentAnalyticTemperedStatement.{u}) :
    (SmoothRep.of (I.ρ ν) (I.admissible ν).1).HasFiniteLength ∧
    (∃ H : InvariantPositiveForm (I.ρ ν),
      ∀ v w, H.inner (I.origin ν v) (I.origin ν w) = H.inner v w) ∧
    TemperedConstituents M (SmoothRep.of (I.ρ ν) (I.admissible ν).1) := by
  have hl := InducedSections.length Q d τ R₀ I hI ν
  obtain ⟨H, hH⟩ := InducedSections.unitary Q d τ R₀ I hM hI ν TwistedIwasawa.twistedIwasawa
  refine ⟨hl, ⟨H, hH⟩, (criterion F M.G M.D.reductive (compactRep Q d τ I ν)
    (I.admissible ν) hl ⟨H⟩).mp ?_⟩
  apply normalized Q d τ R₀ I hI ν
  obtain ⟨b, -⟩ := τ.unitary
  have had : (twistLevi d τ ν).IsAdmissible :=
    (isAdmissible_twist_iff _ _ (character_open d ν)).mpr τ.admissible
  exact (criterion F N.G N.D.reductive (twistLevi d τ ν) had (twist_length d τ ν)
    ⟨b.twist (character d ν) (character_norm d ν)⟩).mpr (twist_tempered d τ ν)

#check inducedTemperedConstituents

theorem inducedTempered : InducedTemperedStatement.{u,w} := by
  intro F _ _ _ _ _ M N D _ _ Γ Q d τ R₀ I hM hI ν criterion
  exact inducedTemperedConstituents Q d τ R₀ I hM hI ν criterion

end Langlands.Stabilization.Local.WeightedPadic
