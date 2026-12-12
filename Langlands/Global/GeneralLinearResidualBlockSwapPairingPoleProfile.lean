import Langlands.Global.GeneralLinearResidualBlockSwapGeneralPointProfile
import Langlands.Global.GeneralLinearResidualBlockSwapSeparatingPoints
import Langlands.Global.AdelicSplitProfileLeviPairing

/-! # The right half-plane pole profile of two-block intertwining pairings

The ordinary two-block intertwining operator of a cuspidal-pair section takes values in a
finite-dimensional space on a sufficiently far right half-plane. Point evaluations of this
space separate its elements. At each point, an entire target-height factor relates the operator
to the standard integral. The pole profile of the latter therefore implies the same profile
for every linear test of the operator, including absolutely convergent weighted pairings.
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open NumberField MeasureTheory GeneralLinearResidual
open Langlands.Automorphic (CuspidalOperatorRealization)
open Langlands.GroupScheme.GeneralLinear (groupScheme)

/-- Continuation with the pole profile depends only on the values on a right half-plane. -/
theorem HasContinuationWithPoleProfile.congr_right {f g : ℂ → ℂ} {cond : Prop} {σ : ℝ}
    (h : HasContinuationWithPoleProfile f cond) (heq : ∀ z : ℂ, σ < z.re → f z = g z) :
    HasContinuationWithPoleProfile g cond := by
  obtain ⟨τ, M, hMm, hMeq, hMp⟩ := h
  exact ⟨max τ σ, M, hMm, fun z hz => (hMeq z ((le_max_left τ σ).trans_lt hz)).trans
    (heq z ((le_max_right τ σ).trans_lt hz)), hMp⟩

/-- Multiplication by an entire scalar factor preserves the pole profile. -/
theorem HasContinuationWithPoleProfile.analytic_mul {f a : ℂ → ℂ} {cond : Prop}
    (h : HasContinuationWithPoleProfile f cond) (ha : ∀ z, AnalyticAt ℂ a z) :
    HasContinuationWithPoleProfile (a * f) cond := by
  obtain ⟨σ, M, hMm, hMeq, hMp⟩ := h
  have ho (z : ℂ) : meromorphicOrderAt M z ≤ meromorphicOrderAt (a * M) z := by
    rw [meromorphicOrderAt_mul (ha z).meromorphicAt (hMm z)]
    exact le_add_of_nonneg_left (ha z).meromorphicOrderAt_nonneg
  refine ⟨σ, a * M, fun z => (ha z).meromorphicAt.mul (hMm z),
    fun z hz => ?_, fun z hz hne => (hMp.1 z hz hne).trans (ho z),
    hMp.2.1.trans (ho 1), fun hneg => hMp.2.2 ((ho 1).trans_lt hneg)⟩
  simp only [Pi.mul_apply, hMeq z hz]

variable (F : Type u) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "GLG" => groupScheme (Fin N) (CommRingCat.of F)
local notation "A" => AdelicGroupPoints F GLG
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t
local notation "W" => blockSwapIntertwiningLineSpan F r t

/-- A function obtained by testing the intertwining values on `σ < Re z` with a linear
functional on their span admits continuation with the right half-plane pole profile. -/
def HasBlockSwapIntertwiningLinePoleProfile (φ : AdelicGL F N → ℂ) (σ : ℝ) (cond : Prop) : Prop :=
  ∀ (f : ℂ → ℂ) (ℓ : Module.Dual ℂ (W φ σ)),
    (∀ (z : ℂ) (hz : σ < z.re), f z =
      ℓ ⟨O φ z, blockSwapIntertwiningOperatorOnLine_mem_span F r t hz⟩) →
    HasContinuationWithPoleProfile f cond

/-- For a fixed finite-dimensional span on the right, the pointwise pole profile of the
standard integral gives the profile for every linear test of the operator. -/
theorem blockSwapIntertwiningLinePoleProfile_of_pointwise
    {φ : AdelicGL F N → ℂ} {σ : ℝ} [FiniteDimensional ℂ (W φ σ)] {cond : Prop}
    (hp : ∀ g : A, HasContinuationWithPoleProfile
      (fun z => blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
        (z • lineParameter F r t) g) cond) :
    HasBlockSwapIntertwiningLinePoleProfile F r t φ σ cond := by
  intro f ℓ hf
  classical
  let e (g : A) : Module.Dual ℂ (W φ σ) := (LinearMap.proj g).comp (W φ σ).subtype
  have hsep (w : W φ σ) (hw : ∀ g, e g w = 0) : w = 0 := by
    apply Subtype.ext
    funext g
    exact hw g
  let v (z : ℂ) : W φ σ :=
    if hz : σ < z.re then ⟨O φ z, blockSwapIntertwiningOperatorOnLine_mem_span F r t hz⟩ else 0
  have he (g : A) : HasContinuationWithPoleProfile (fun z => e g (v z)) cond := by
    have ha (z : ℂ) : AnalyticAt ℂ (fun z => Complex.exp (-(z * blockSwapLineTargetHeight F r t g))) z :=
      (analyticAt_id.mul analyticAt_const).neg.cexp'
    have hO : HasContinuationWithPoleProfile (fun z => O φ z g) cond := by
      convert (hp g).analytic_mul ha using 1
      funext z
      exact blockSwapIntertwiningOperatorOnLine_eq_exp_mul F r t φ z g
    exact hO.congr_right (σ := σ) fun z hz => by simp [v, hz, e]
  exact (HasContinuationWithPoleProfile.of_separating e hsep he ℓ).congr_right (σ := σ)
    fun z hz => by simpa [v, hz] using (hf z hz).symm

/-- An absolutely convergent weighted integral of the operator is a linear test on the
span of its values on the same right half-plane. -/
theorem HasBlockSwapIntertwiningLinePoleProfile.integral
    {φ : AdelicGL F N → ℂ} {σ : ℝ} {cond : Prop}
    (h : HasBlockSwapIntertwiningLinePoleProfile F r t φ σ cond)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (x : X → A) (a : X → ℂ)
    (hint : ∀ z : ℂ, σ < z.re → Integrable (fun y => O φ z (x y) * a y) μ) :
    HasContinuationWithPoleProfile (fun z => ∫ y, O φ z (x y) * a y ∂μ) cond := by
  have hW (w : W φ σ) : Integrable (fun y => w.val (x y) * a y) μ := by
    refine Submodule.span_induction (p := fun f _ => Integrable (fun y => f (x y) * a y) μ)
      ?_ ?_ ?_ ?_ w.property
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      exact hint z hz
    · simp
    · intro f g _ _ hf hg
      exact (hf.add hg).congr (Filter.Eventually.of_forall fun y => (add_mul (f (x y)) _ _).symm)
    · intro c f _ hf
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hf.const_mul c
  let L : Module.Dual ℂ (W φ σ) :=
    { toFun := fun w => ∫ y, w.val (x y) * a y ∂μ
      map_add' := fun f g => by
        simpa only [Submodule.coe_add, Pi.add_apply, add_mul] using integral_add (hW f) (hW g)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          integral_const_mul] }
  exact h _ L fun _ _ => rfl

section LeviPairing

open GroupScheme AdelicGroupPoints _root_.AlgebraicGeometry _root_.CategoryTheory
open scoped CategoryTheory.MonObj

variable (F₀ : Type) [Field F₀] [NumberField F₀]

local notation "G₀" => groupScheme (Fin N) (CommRingCat.of F₀)
local notation "A₀" => AdelicGroupPoints F₀ G₀
local notation "O₀" => blockSwapIntertwiningOperatorOnLine F₀ r t

private local instance : IsAffineHom (G₀).X.hom :=
  GeneralLinear.isAffineHom_groupScheme (n := Fin N) (R := CommRingCat.of F₀)
private local instance : IsAffine (G₀).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin N) (CommRingCat.of F₀)
private local instance : Smooth (G₀).X.hom :=
  GeneralLinear.smoothStatement (Fin N) (CommRingCat.of F₀)
private local instance : LocallyOfFiniteType (G₀).X.hom := inferInstance

/-- The norm-one Levi pairing used in the compact-height Gram identity has the pole
profile whenever its defining integrals converge absolutely on the given half-plane. -/
theorem HasBlockSwapIntertwiningLinePoleProfile.inducingLeviPairingAt
    {φ : AdelicGL F₀ N → ℂ} {σ : ℝ} {cond : Prop}
    (h : HasBlockSwapIntertwiningLinePoleProfile F₀ r t φ σ cond)
    (fam : StandardParabolicFamily F₀ G₀) (J : StandardIndex F₀ G₀ fam.i fam.ν)
    (test : A₀ → ℂ) (k : A₀)
    (hint : ∀ z : ℂ, σ < z.re → Integrable (fam.leviPairingIntegrand J (O₀ φ z) k
      (fun m => test (AdelicGroupPoints.map F₀ (fam.M J) G₀ (fam.l J ≫ fam.p J) m * k)))
        (normOneRationalQuotientHaarMeasure F₀ (fam.M J))) :
    HasContinuationWithPoleProfile (fun z => fam.inducingLeviPairingAt J (O₀ φ z) test k) cond := by
  let x (q : NormOneRationalQuotient F₀ (fam.M J)) : A₀ :=
    AdelicGroupPoints.map F₀ (fam.M J) G₀ (fam.l J ≫ fam.p J) q.out.val * k
  exact HasBlockSwapIntertwiningLinePoleProfile.integral F₀ r t h
    (normOneRationalQuotientHaarMeasure F₀ (fam.M J)) x (fun q => starRingEnd ℂ (test (x q))) hint

end LeviPairing

section LocalToGlobal

open Langlands.Automorphic CuspidalPairPoles Oneplace InfinitePlaceFamily
open Langlands.Archimedean HarmonicAnalysis
open CompletionPadic (padicField)
open CuspidalPairFunctionalEquation (FinitePairFactorChoice HasIrreducibleAdmissibleComponents)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

variable {F r t} [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{u, u} T'}
  {Pd : CuspidalSpectralPresentation.{u, u} Td} {Pd₂ : CuspidalSpectralPresentation.{u, u} Td₂}

local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

/-- Enlarging the exceptional set preserves sphericity of the section and its Levi slices. -/
theorem IsSphericalSectionOutside.mono {S S' : Finset (FinitePlace F)}
    {φ : AdelicGL F N → ℂ} (h : IsSphericalSectionOutside T T' S φ) (hSS' : S ⊆ S') :
    IsSphericalSectionOutside T T' S' φ := by
  refine ⟨fun v hv => h.1 v (fun hvS => hv (hSS' hvS)), fun k => ?_⟩
  refine Submodule.span_mono ?_ (h.2 k)
  rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
  exact ⟨⟨⟨x, fun v hv => hx v (fun hvS => hv (hSS' hvS))⟩,
    ⟨y, fun v hv => hy v (fun hvS => hv (hSS' hvS))⟩⟩, rfl⟩

set_option maxHeartbeats 1500000 in
/-- Under the rank-one local holomorphy inputs and the finite-place hypotheses, the
pole profile holds for all linear tests of the two-block operator. For each point used
in the transfer, one can enlarge the exceptional set to include its nonintegral places. -/
theorem blockSwapIntertwiningLinePoleProfile_of_local
    (D : CuspidalSpectralPresentation.{u, u} T)
    (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T'))
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hT' : HasUnitaryCentralCharacter (dualRealization T'))
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F)) (hD : D.exceptional ⊆ S) (hP₂ : P₂.exceptional ⊆ S)
    (hDd : Dd.exceptional ⊆ S)
    (hI : ∀ v, (Dd.localComponent v).IsIrreducible)
    (hA : ∀ v, (Dd.localComponent v).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hπ₁ : ∀ v, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v))
      (SmoothRep.representation (D.localFactor v)).asModule)
    (hπ₂ : ∀ v, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v))
      (SmoothRep.representation (Dd.localFactor v)).asModule)
    (μFin : ∀ v : FinitePlace F, Measure (Rect v)) [∀ v, (μFin v).IsAddHaarMeasure]
    (hμFin : ∀ v, HEq (μFin v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v).canonicalTopologicalData.topology
      (@borel _ (padicField v).canonicalTopologicalData.topology) (e.measure v) (t + 1) (r + 1)))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v} → ℝˣ)
    (aC : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v} → ℂˣ)
    {σ : ℝ} [FiniteDimensional ℂ (W φ σ)] :
    HasBlockSwapIntertwiningLinePoleProfile F r t φ σ
      (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
        (hrt ▸ T.realization) T'.realization) := by
  apply blockSwapIntertwiningLinePoleProfile_of_pointwise F r t
  intro g
  obtain ⟨S', hSS', hg⟩ := exists_isIntegralOutside S
    (fun _ : Unit => GeneralLinearGroupPoints.adelicHomeomorph F N g)
  obtain ⟨τ, hτ⟩ := blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside D Dd
    hloc hsT hsT' hT' e S' (hD.trans hSS') (hP₂.trans hSS') (hDd.trans hSS')
    (fun v => hI v.1) (fun v => hA v.1) hφ (hsph.mono hSS') hspan
    (fun v _ => hπ₁ v) (fun v _ => hπ₁simple v) (fun v _ => hπ₂ v) (fun v _ => hπ₂simple v)
    (fun v : S' => μFin v.1) (fun v => hμFin v.1) μ aR aC
  obtain ⟨M, hMm, hEq, hMp⟩ := hτ g (hg ())
  exact ⟨τ, M, hMm, hEq, hMp⟩

end LocalToGlobal

end Langlands.Global.CuspidalPairEisenstein
