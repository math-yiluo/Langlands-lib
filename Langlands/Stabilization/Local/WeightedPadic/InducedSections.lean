import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist
import Langlands.Representation.Exponents.NormalizedTemperedSubrepresentation
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Unitary.Twist
import Mathlib.Topology.Metrizable.Urysohn
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction
import Langlands.Representation.Exponents.LeviInductionFiniteLengthProof
import Langlands.Representation.Exponents.LeviInductionNormalizedTemperedProof

import Langlands.Representation.Aubert.General.UnipotentIntersectionHaarDeterminant
import Langlands.Representation.Exponents.LeviParabolicModulus

/-! # Ordinary normalized induction underlying a twisted compact picture -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  (Q : SourceLevi M N) (d : Weighted.HeightImage N.α ≃+ Γ)
  (τ : TemperedOmega.{u} N) (R₀ : ∀ ν, sections Q d τ 0 ≃ₗ[ℂ] sections Q d τ ν)
  (I : InducedAction Γ (rationalPoints M.G) (sections Q d τ 0))
  (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N) (hΓ : FullLattice Γ)
  (hR : SameRestriction Q d τ R₀) (hI : Induces Q d τ R₀ I) (ν : RealTorus Γ)

namespace InducedSections

scoped instance pointNonarch (H : SourceSpace F) : NonarchimedeanGroup (rationalPoints H.G) :=
  RationalPointFamily.affineRationalPoint_nonarchimedeanGroup H.G

theorem haarScale {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] (dg : Measure G)
    [dg.IsHaarMeasure] [dg.Regular] (φ : G ≃ₜ* G) (r : ℝ≥0) (hr : 0 < r)
    (h : dg.map φ = ((r : ℝ≥0∞)^2)⁻¹ • dg) : mulEquivHaarChar φ = r^2 := by
  have e := mulEquivHaarChar_smul_map dg φ
  rw [h, ← ENNReal.coe_pow, ← ENNReal.coe_inv (pow_ne_zero 2 hr.ne'),
    ← ENNReal.smul_def, smul_smul] at e
  have a := Measure.haarScalarFactor_smul dg dg (c := mulEquivHaarChar φ * (r^2)⁻¹)
  simp only [e, Measure.haarScalarFactor_self, smul_eq_mul, mul_one] at a
  exact (div_eq_one_iff_eq (pow_ne_zero 2 hr.ne')).mp (by rw [div_eq_mul_inv, ← a])

private theorem rootRatio (m : rationalPoints N.G)
    (hn : Q.L.chart.i m ∈ Subgroup.normalizer (Q.L.chart.U : Set (rationalPoints M.G))) :
    Q.L.chart.root m / Q.L.chart.root 1 = NNReal.sqrt
      (HaarModulus.closedNormalizerCharacter Q.L.chart.U Q.L.chart.closed
        ⟨Q.L.chart.i m, hn⟩ : ℝ≥0) := by
  let := Q.L.chart.closed.locallyCompactSpace
  have he : Q.L.chart.adU m = (Q.L.chart.adU 1).trans
      (HaarModulus.normalizerConj Q.L.chart.U ⟨Q.L.chart.i m, hn⟩) := by
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    rw [ContinuousMulEquiv.trans_apply, HaarModulus.normalizerConj_apply,
      Q.L.chart.restrict, Q.L.chart.restrict, Q.L.origin, Q.L.origin, map_one, one_mul]
    exact DFunLike.congr_fun ((rationalTwist M.α).ad_left Q.L.z (Q.L.chart.i m)) u.val
  have : SecondCountableTopology (rationalPoints M.G) := inferInstance
  have : TopologicalSpace.MetrizableSpace (rationalPoints M.G) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace Q.L.chart.U :=
    TopologicalSpace.PseudoMetrizableSpace.subtype (Q.L.chart.U : Set (rationalPoints M.G))
  have : SigmaCompactSpace Q.L.chart.U := inferInstance
  have hs (y : rationalPoints N.G) := haarScale Q.L.chart.du _ _
    (Q.L.chart.positive y) (Q.L.chart.modulus y)
  have a := hs m
  rw [he, mulEquivHaarChar_trans, hs] at a
  rw [HaarModulus.closedNormalizerCharacter_eq, HaarModulus.normalizerCharacter_apply]
  conv_lhs => rw [← NNReal.sqrt_sq (Q.L.chart.root m / Q.L.chart.root 1)]
  rw [div_pow, ← a, mul_div_cancel_left₀ _ (pow_ne_zero 2 (Q.L.chart.positive 1).ne')]
  congr 2
  · exact BorelSpace.measurable_eq
  · apply proof_irrel_heq


abbrev character := heightCharacter (heightCoordinates (Weighted.twistedHeight N.α) d 0).linear ν

theorem character_open : IsOpen ((character d ν).ker : Set (rationalPoints N.G)) :=
  (heightCoordinates (Weighted.twistedHeight N.α) d 0).loc
    {x | Units.mk0 (phase x ν) (Complex.exp_ne_zero _) = 1}

def twistLevi : SmoothRep.{0,0,u} ℂ (rationalPoints N.G) :=
  SmoothRep.of (Langlands.twist (character d ν) τ.π.representation)
    ((isSmooth_twist_iff _ _ (character_open d ν)).mpr τ.admissible.1)

abbrev decomp := isSemidirectDecomposition_pointImage Q.L.incl Q.L.levi Q.L.radical
  Q.L.parabolic.isClosedSubgroup Q.L.unipotent Q.L.decomposition
abbrev leviEquiv := leviPointsEquiv Q.L.incl Q.L.levi Q.L.parabolic Q.L.rational
abbrev radicalClosed := isClosed_pointImage_comp Q.L.incl Q.L.radical
  Q.L.parabolic.isClosedSubgroup Q.L.unipotent.1.isClosedSubgroup
abbrev ordinary := (leviInductionFunctor Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic
  Q.L.unipotent Q.L.rational Q.L.decomposition).obj (twistLevi d τ ν)

private theorem halfOnLevi {U : Subgroup (rationalPoints M.G)}
    (hU : Q.L.chart.U = U) (hc : IsClosed (U : Set (rationalPoints M.G)))
    (hn : pointImage (Q.L.levi ≫ Q.L.incl) ≤ Subgroup.normalizer (U : Set (rationalPoints M.G)))
    (m : rationalPoints N.G) :
    (HaarModulus.closedHalfCharacter U hc _ hn (leviEquiv Q m) : ℂ) =
      (Q.L.chart.root m : ℂ) / (Q.L.chart.root 1 : ℂ) := by
  subst U
  have eq : Q.L.chart.i m = (leviEquiv Q m).val := Q.L.points m
  have hr := rootRatio Q m (eq.symm ▸ hn (leviEquiv Q m).property)
  simp only [eq] at hr
  change (↑(NNReal.sqrt (HaarModulus.closedNormalizerCharacter _ hc
    ⟨(leviEquiv Q m).val, hn (leviEquiv Q m).property⟩ : ℝ≥0)) : ℂ) = _
  rw [← hr]
  simp

private theorem halfOnParabolic (q : pointImage Q.L.incl) :
    (HaarModulus.closedHalfCharacter _ (radicalClosed Q) _ (decomp Q).le_normalizer q : ℂ) =
      (Q.L.chart.root ((leviEquiv Q).symm ((decomp Q).projection q)) : ℂ) /
      (Q.L.chart.root 1 : ℂ) := by
  rw [closedHalfCharacter_eq_comp_projection (decomp Q) (radicalClosed Q)
    (isUnimodularModulus_pointImage_radical Q.L.incl Q.L.radical Q.L.parabolic.isClosedSubgroup
      Q.L.unipotent.1), MonoidHom.comp_apply]
  simpa only [ContinuousMulEquiv.apply_symm_apply] using halfOnLevi Q Q.L.range
    (radicalClosed Q) (decomp Q).levi_le_normalizer ((leviEquiv Q).symm ((decomp Q).projection q))

abbrev inducing := inducingRepresentation (decomp Q) (radicalClosed Q)
  (SmoothRep.pullback (leviEquiv Q).symm (twistLevi d τ ν))

private theorem covariance (f : sections Q d τ ν) (q : pointImage Q.L.incl)
    (x : rationalPoints M.G) : f.val (q.val * x) = inducing Q d τ ν q (f.val x) := by
  let m := (leviEquiv Q).symm ((decomp Q).projection q)
  have hm : Q.L.chart.i m = ((decomp Q).projection q).val := by
    rw [Q.L.points]
    exact congrArg Subtype.val ((leviEquiv Q).apply_symm_apply _)
  let a : Q.L.chart.U := ⟨(Q.L.chart.i m)⁻¹ * q.val, by
    rw [hm, Q.L.range]
    exact (decomp Q).projection_inv_mul_mem q⟩
  have he := f.property.2 m a x
  rw [show Q.L.chart.i m * a.val = q.val from mul_inv_cancel_left _ _] at he
  rw [he, inducingFactor, mul_smul]
  change _ = (HaarModulus.closedHalfCharacter _ (radicalClosed Q) _ (decomp Q).le_normalizer q : ℂ) •
    ((character d ν m : ℂ) • τ.π.representation m (f.val x))
  rw [halfOnParabolic]
  have e : (Weighted.twistedHeight N.α).height m = (Weighted.twistedHeight N.α).linear
      (Additive.ofMul m) := zero_add _
  rw [e]
  rfl

include hI in
private theorem smooth (f : sections Q d τ 0) :
    IsSmoothVector (Induction.equivariantAction (pointImage Q.L.incl) (inducing Q d τ ν))
      ⟨(R₀ ν f).val, covariance Q d τ ν (R₀ ν f)⟩ := by
  obtain ⟨K, hK⟩ := (I.admissible ν).1 f
  refine ⟨K, ?_⟩
  intro k
  apply Subtype.ext
  funext x
  change (R₀ ν f).val (x * k.val) = (R₀ ν f).val x
  rw [← hI.1, show I.ρ ν k.val f = f from hK k]

/-- Right translation identifies the given compact picture with a subrepresentation
of ordinary normalized smooth induction from the imaginary twist. -/
def embed (hI : Induces Q d τ R₀ I) :
    (I.ρ ν).IntertwiningMap (ordinary Q d τ ν).representation where
  toFun f := ⟨⟨(R₀ ν f).val, covariance Q d τ ν (R₀ ν f)⟩, smooth Q d τ R₀ I hI ν f⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun s : sections Q d τ ν => s.val) (map_add (R₀ ν) f g)
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun s : sections Q d τ ν => s.val) (map_smul (R₀ ν) c f)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    exact funext (hI.1 ν g f)

theorem embed_injective : Function.Injective (embed Q d τ R₀ I ν hI) := by
  intro f g he
  apply (R₀ ν).injective
  apply Subtype.ext
  exact congrArg (fun x : Induction.SmoothFunctions (pointImage Q.L.incl)
    (inducing Q d τ ν) => x.val.val) he

theorem character_norm (m : rationalPoints N.G) : ‖(character d ν m : ℂ)‖ = 1 := by
  change ‖phase _ ν‖ = 1
  simp [phase, Complex.norm_exp]

theorem twist_length : (twistLevi d τ ν).HasFiniteLength :=
  (finiteLength_twist_iff (character d ν) τ.π.representation).mpr τ.length

theorem twist_tempered : TemperedConstituents N (twistLevi d τ ν) := by
  let χ := character d ν
  have hχ : IsOpen ((χ⁻¹).ker : Set (rationalPoints N.G)) := by
    have he : (χ⁻¹).ker = χ.ker := by
      ext m
      simp only [MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
    rw [he]
    exact character_open d ν
  let B' (B : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) :=
    SmoothRep.of (Langlands.twist χ⁻¹ B.representation)
      ((isSmooth_twist_iff _ _ hχ).mpr B.property)
  let : MeasurableSpace (rationalPoints N.G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints N.G ⧸ Subgroup.center _) := ⟨rfl⟩
  intro B σ i p hi hp hσ
  have hi' : ∃ j : (B' B).representation.IntertwiningMap τ.π.representation,
      Function.Injective j := by
    have hj : ∃ j : (B' B).representation.IntertwiningMap
        (Langlands.twist χ⁻¹ (Langlands.twist χ τ.π.representation)), Function.Injective j :=
      ⟨twistIntertwining χ⁻¹ i, hi⟩
    rwa [twist_inv_twist] at hj
  obtain ⟨j, hj⟩ := hi'
  have ht := τ.tempered (B' B) (B' σ) j (twistIntertwining χ⁻¹ p) hj hp
    ((isIrreducible_twist_iff χ⁻¹ σ.representation).mpr hσ)
  have hu := isTemperedModCenter_unitaryTwist χ (character_open d ν)
    (character_norm d ν) Measure.haar (ρ := Langlands.twist χ⁻¹ σ.representation) ht
  rwa [twist_twist_inv] at hu

abbrev compactRep := SmoothRep.of (I.ρ ν) (I.admissible ν).1

include hI in
theorem length : (compactRep Q d τ I ν).HasFiniteLength := by
  have ht : (ordinary Q d τ ν).HasFiniteLength :=
    leviInductionFiniteLength F M.G M.D.reductive _ _ _ Q.L.incl Q.L.levi Q.L.radical
      Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition _ (twist_length d τ ν)
  exact IsFiniteLength.of_injective ht
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (embed Q d τ R₀ I ν hI))
    (embed_injective Q d τ R₀ I hI ν)

include hI in
theorem normalized (h : IsNormalizedExponentTempered N.D.reductive (twistLevi d τ ν)) :
    IsNormalizedExponentTempered M.D.reductive (compactRep Q d τ I ν) := by
  have ht : IsNormalizedExponentTempered M.D.reductive (ordinary Q d τ ν) :=
    leviInductionNormalizedTempered F M.G M.D.reductive _ _ _ Q.L.incl Q.L.levi Q.L.radical
      Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition _ h
  exact ht.of_injective_intertwining (embed Q d τ R₀ I ν hI) (embed_injective Q d τ R₀ I hI ν)

end InducedSections
end Langlands.Stabilization.Local.WeightedPadic
