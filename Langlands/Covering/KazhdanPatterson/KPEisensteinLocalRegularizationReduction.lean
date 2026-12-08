import Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs
import Langlands.Covering.CentralCoverUniformGrowthTaylorStatement
import Langlands.Covering.KazhdanPatterson.KPCoverUniformGrowthForms
import Langlands.Covering.GenuineBorelHolomorphicAverage
import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Analysis.Meromorphic.LineJetDivision

/-!
# Local regularization of the Kazhdan–Patterson Eisenstein series from three inputs

This module proves `KPEisensteinLocalRegularizationStatement` from
`KPCoverFrechetContinuationStatement` (the continued series is locally a meromorphic function
with values in one Fréchet space of functions of uniform moderate growth),
`KPEisensteinCenterCharacterStatement` (the centre of the enveloping algebra acts on the continued
series by entire characters) and `CoverUniformGrowthTaylorStatement` (Taylor coefficients of
weakly holomorphic curves in those Fréchet spaces lie in the space).

Near `ν₁`, a meromorphic Fréchet-valued function `F'` has a holomorphic scalar denominator `q`
with holomorphic numerator `k = q • F'` (`exists_holomorphicNumerator_of_isMeromorphicOn`). The
regularization is `G ν = k ν`, read as a function on the cover. Every continuous linear form
commutes with the line derivatives of `k`, and the Taylor coefficients lie in the Fréchet space;
so the line jets of `G` are elements of that space. Evaluations, enveloping derivatives at a point
and the Borel constant term at a point are continuous linear forms, which transfers genuineness,
the centre characters (through the Leibniz rule) and the holomorphy of the constant term to the
jets.
-/

noncomputable section

universe u v w

open Filter Set Topology MeasureTheory
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
open Langlands.Analysis.Meromorphic Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

/-- **Holomorphic numerators of meromorphic functions.** Let `F'` be meromorphic, with domain of
holomorphy `S`, on an open set `B ⊆ ℂᵐ`, with values in a topological vector space `V`. Near
every point `ν₀ ∈ B` there are a connected open neighbourhood `W ⊆ B` of `ν₀`, a scalar `q`
holomorphic on `W` and not identically zero near `ν₀`, and a weakly holomorphic `k : ℂᵐ → V` on
`W` with `q ν • F' ν = k ν` on `S ∩ W`. -/
theorem exists_holomorphicNumerator_of_isMeromorphicOn {m : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] {B : TopologicalSpace.Opens (Fin m → ℂ)} {F' : B → V}
    {S : Set B} (hF : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) F' S) (ν₀ : B) :
    ∃ q : (Fin m → ℂ) → ℂ, ¬ q =ᶠ[𝓝 (ν₀ : Fin m → ℂ)] 0 ∧
      ∃ W : Set (Fin m → ℂ), IsOpen W ∧ IsConnected W ∧ (ν₀ : Fin m → ℂ) ∈ W ∧ W ⊆ B ∧
        DifferentiableOn ℂ q W ∧
        ∃ k : (Fin m → ℂ) → V, (∀ φ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun ν => φ (k ν)) W) ∧
          ∀ ν : B, ν ∈ S → (ν : Fin m → ℂ) ∈ W → q ν • F' ν = k ν := by
  classical
  obtain ⟨-, -, -, hloc⟩ := hF
  obtain ⟨W', hW'o, hW'c, hν₀W', g, h, hg, ⟨s, hsW', hgs⟩, hh, heq⟩ := hloc ν₀
  have hWao : IsOpen (Subtype.val '' W') := B.isOpen.isOpenMap_subtype_val W' hW'o
  have hWac : IsConnected (Subtype.val '' W') :=
    hW'c.image _ continuous_subtype_val.continuousOn
  have hν₀Wa : (ν₀ : Fin m → ℂ) ∈ Subtype.val '' W' := ⟨ν₀, hν₀W', rfl⟩
  have hWaB : Subtype.val '' W' ⊆ (B : Set (Fin m → ℂ)) := by
    rintro _ ⟨t, -, rfl⟩
    exact t.2
  have hdd : DifferentiableOn ℂ (extendOpens g) (Subtype.val '' W') :=
    differentiableOn_extendOpens hW'o hg
  refine ⟨extendOpens g, ?_, Subtype.val '' W', hWao, hWac, hν₀Wa, hWaB, hdd, extendOpens h, ?_,
    ?_⟩
  · intro h0
    have hz := eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hdd hWao hWac.isPreconnected
      hν₀Wa h0 (⟨s, hsW', rfl⟩ : (s : Fin m → ℂ) ∈ Subtype.val '' W')
    rw [extendOpens_coe] at hz
    exact hgs hz
  · intro φ
    have heqk : (fun t => φ (extendOpens h t)) = extendOpens fun t => φ (h t) := by
      funext t
      simp only [extendOpens]
      split_ifs <;> simp
    rw [heqk]
    exact differentiableOn_extendOpens hW'o (hh φ)
  · intro ν hνS hνW
    obtain ⟨t, htW', htν⟩ := hνW
    obtain rfl : t = ν := Subtype.val_injective htν
    rw [extendOpens_coe, extendOpens_coe]
    exact heq t ⟨hνS, htW'⟩

section Core

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* AdelicGL K r)
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
  (rho : GroupScheme.MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (s₀ : AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "𝔉" => Covering.CentralCover.UniformGrowthFrechetSpace hsmooth hcalc rho
  (linearSchemeProjection p) s₀ hN hrho R L

local notation "toF" => Covering.CentralCover.UniformGrowthFrechetSpace.toFun hsmooth hcalc rho
  (linearSchemeProjection p) s₀ hN hrho R L

local notation "ev" => Covering.CentralCover.evalCLM hsmooth hcalc rho
  (linearSchemeProjection p) s₀ hN hrho R L

omit [CompactSpace (AdeleQuotient K)] in
/-- Taylor coefficients along complex lines of a weakly holomorphic function with values in the
Fréchet space of uniform moderate growth on a finite central covering lie in that space. -/
theorem exists_lineTaylorCoefficient
    (hI3 : Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, v})
    (hfc : Covering.CentralCover.IsFiniteCentralCovering (linearSchemeProjection p))
    (hL : Covering.CentralCover.IsFiniteLevelSubgroup (linearSchemeProjection p) L)
    {W : Set (Fin r → ℂ)} (hWo : IsOpen W) {k : (Fin r → ℂ) → 𝔉}
    (hk : ∀ φ : 𝔉 →L[ℂ] ℂ, DifferentiableOn ℂ (fun ν => φ (k ν)) W)
    {ν : Fin r → ℂ} (hν : ν ∈ W) (e : Fin r → ℂ) (j : ℕ) :
    ∃ x : 𝔉, ∀ φ : 𝔉 →L[ℂ] ℂ, φ x = iteratedDeriv j (fun t : ℂ => φ (k (ν + t • e))) 0 := by
  have hU' : IsOpen {t : ℂ | ν + t • e ∈ W} :=
    hWo.preimage (f := fun t : ℂ => ν + t • e) (by fun_prop)
  have h0 : (0 : ℂ) ∈ {t : ℂ | ν + t • e ∈ W} := by simpa using hν
  have hline : DifferentiableOn ℂ (fun t : ℂ => ν + t • e) {t : ℂ | ν + t • e ∈ W} := by
    fun_prop
  exact hI3 K (kpLinearScheme K r) E hsmooth hcalc rho hN hrho (linearSchemeProjection p) s₀ R L
    hfc hL _ (fun t => k (ν + t • e)) hU' (fun φ => (hk φ).comp hline fun _ ht => ht) j 0 h0

set_option maxHeartbeats 1600000 in
/-- **Local regularization from a Fréchet representative.** Assume
`CoverUniformGrowthTaylorStatement`. Let `p : E → GL_r(𝔸_K)` be a finite central covering, `Φ ν`
a family of functions on `E` meromorphic in `ν` with domain of holomorphy `U`, genuine for
`incl, ε` on `U`, on which every element of the centre of the enveloping algebra acts by an entire
character, and suppose that on an open neighbourhood `B` of `ν₁` the family is given by a
meromorphic function `F'` with values in the Fréchet space of right `L`-invariant functions of
uniform moderate growth (`L` of finite level). Then there are an open neighbourhood `W` of `ν₁`, a
scalar `q` holomorphic on `W` and not identically zero near `ν₁`, and a family `G` holomorphic on
`W` with `q Φ = G` on `W ∩ U`, all line jets of `G` at points of `W` smooth genuine automorphic
forms, and Borel constant terms holomorphic on `W` and commuting with the line jets. -/
theorem exists_localRegularization_of_frechet
    (hI3 : Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, v})
    (hp : IsOpenMap p) (hpc : Continuous p)
    (hπ : IsCoveringMap (linearSchemeProjection p))
    (hfc : Covering.CentralCover.IsFiniteCentralCovering (linearSchemeProjection p))
    {A : Type w} [Group A] (incl : A →* E) (ε : A →* ℂˣ) (s : RationalGL K r →* E)
    (hs : s₀.range = s.range)
    (hheight : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ e : E,
      RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
          (linearSchemeProjection p e) ^ R ≤
        C * AdelicMatrixHeight.height K r (p e) ^ k)
    (hL : Covering.CentralCover.IsFiniteLevelSubgroup (linearSchemeProjection p) L)
    (Ub : UnipotentLiftFamily p s) (meas : @Measure (Adeles K) (borel (Adeles K)))
    (hmeas : IsCovolumeOneAdeleHaar meas) (lb : upperUnipotent r (Adeles K) →* E) (hlb : Continuous lb)
    (hlbU : IsCompatibleBorelLift Ub lb)
    (hlbrat : ∀ a : upperUnipotent r K, lb (rationalUpperUnipotent a) = s a.val)
    (Φ : (Fin r → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hmer : ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U)
    (hgen : ∀ ν ∈ U, IsGenuine incl ε (Φ ν))
    (hcent : ∀ z : ArchimedeanGL.EnvelopingCenter K r, ∃ χ : (Fin r → ℂ) → ℂ,
      Differentiable ℂ χ ∧ ∀ ν ∈ U,
        envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) (Φ ν) =
          fun g => χ ν * Φ ν g)
    {B : TopologicalSpace.Opens (Fin r → ℂ)} {F' : B → 𝔉} {S : Set B}
    (hF' : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) F' S) (hF'eq : ∀ ν ∈ S, toF (F' ν) = Φ ν)
    {ν₁ : Fin r → ℂ} (hν₁ : ν₁ ∈ B) :
    ∃ W : Set (Fin r → ℂ), IsOpen W ∧ ν₁ ∈ W ∧
      ∃ q : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ q W ∧ (∃ᶠ ν in 𝓝 ν₁, q ν ≠ 0) ∧
      ∃ G : (Fin r → ℂ) → E → ℂ,
        (∀ g : E, DifferentiableOn ℂ (fun ν => G ν g) W) ∧
        (∀ g : E, ∀ ν ∈ W ∩ U, q ν * Φ ν g = G ν g) ∧
        (∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
          IsSmoothGenuineAutomorphicForm p incl ε s (lineJet G ν e j)) ∧
        (∀ g : E, DifferentiableOn ℂ (fun ν => borelConstantTerm Ub (G ν) g) W) ∧
        ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
          borelConstantTerm Ub (lineJet G ν e j) =
            lineJet (fun x => borelConstantTerm Ub (G x)) ν e j := by
  classical
  obtain ⟨q, hq0, W, hWo, -, hν₁W, hWB, hqW, k, hk, hqk⟩ :=
    exists_holomorphicNumerator_of_isMeromorphicOn hF' ⟨ν₁, hν₁⟩
  have hUo : IsOpen U := (isMeromorphicOn_iff.mp (hmer 1)).1
  have hUd : Dense U := (isMeromorphicOn_iff.mp (hmer 1)).2.1
  have hΦd : ∀ g, DifferentiableOn ℂ (fun ν => Φ ν g) U :=
    fun g => (isMeromorphicOn_iff.mp (hmer g)).2.2.1
  have hWU : W ⊆ closure (W ∩ U) := hUd.open_subset_closure_inter hWo
  have hlineW : ∀ ν ∈ W, ∀ e : Fin r → ℂ, {t : ℂ | ν + t • e ∈ W} ∈ 𝓝 (0 : ℂ) :=
    fun ν hν e => (hWo.preimage (f := fun t : ℂ => ν + t • e) (by fun_prop)).mem_nhds
      (by simpa using hν)
  let G : (Fin r → ℂ) → E → ℂ := fun ν => toF (k ν)
  have hGev : ∀ ν g, G ν g = ev g (k ν) := fun ν g =>
    (Covering.CentralCover.evalCLM_apply hsmooth hcalc rho _ s₀ hN hrho R L g (k ν)).symm
  have hGd : ∀ g, DifferentiableOn ℂ (fun ν => G ν g) W :=
    fun g => (hk (ev g)).congr fun ν _ => hGev ν g
  -- The numerator relation on the domain of holomorphy.
  have hnum : ∀ g : E, ∀ ν ∈ W ∩ U, q ν * Φ ν g = G ν g := by
    have hS : W ∩ U ⊆ closure ((W ∩ U) ∩ Subtype.val '' S) := by
      have hDB : (B : Set (Fin r → ℂ)) ⊆ closure (Subtype.val '' S) := by
        intro x hx
        exact image_closure_subset_closure_image continuous_subtype_val
          ⟨⟨x, hx⟩, hF'.2.1 _, rfl⟩
      exact fun x hx => (hWo.inter hUo).inter_closure ⟨hx, hDB (hWB hx.1)⟩
    intro g ν hν
    have heqS : EqOn (fun x => q x * Φ x g) (fun x => G x g) ((W ∩ U) ∩ Subtype.val '' S) := by
      rintro _ ⟨⟨htW, -⟩, ⟨t, htS, rfl⟩⟩
      have h2 := congrArg (ev g) (hqk t htS htW)
      rw [map_smul, smul_eq_mul, Covering.CentralCover.evalCLM_apply,
        Covering.CentralCover.evalCLM_apply] at h2
      change q t * Φ t g = G t g
      rw [← hF'eq t htS]
      exact h2
    exact heqS.of_subset_closure
      (((hqW.mono inter_subset_left).mul ((hΦd g).mono inter_subset_right)).continuousOn)
      ((hGd g).continuousOn.mono inter_subset_left) (fun _ hx => hx.1) hS hν
  have hGeq : ∀ x ∈ W ∩ U, G x = q x • Φ x := fun x hx => funext fun g => (hnum g x hx).symm
  -- Genuineness of the numerator.
  have hΛgen : ∀ (a : A) (g : E) (v : 𝔉),
      (ev (incl a * g) - (ε a : ℂ) • ev g) v = toF v (incl a * g) - (ε a : ℂ) * toF v g := by
    intro a g v
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Covering.CentralCover.evalCLM_apply]
  have hGgen : ∀ ν ∈ W, IsGenuine incl ε (G ν) := by
    intro ν hν a g
    have hzero : EqOn (fun x => (ev (incl a * g) - (ε a : ℂ) • ev g) (k x)) (fun _ => 0) (W ∩ U) := by
      intro x hx
      change (ev (incl a * g) - (ε a : ℂ) • ev g) (k x) = 0
      rw [hΛgen]
      change G x (incl a * g) - (ε a : ℂ) * G x g = 0
      rw [← hnum _ x hx, ← hnum _ x hx, hgen x hx.2 a g]
      ring
    have h0 : (ev (incl a * g) - (ε a : ℂ) • ev g) (k ν) = 0 :=
      hzero.of_subset_closure (hk _).continuousOn continuousOn_const inter_subset_left hWU hν
    rw [hΛgen, sub_eq_zero] at h0
    exact h0
  -- The centre characters on the numerator.
  have hGsmooth : ∀ x, IsArchimedeanSmooth p (G x) := fun x =>
    isArchimedeanSmooth_toFun p hsmooth hcalc rho s₀ hN hrho R L (k x)
  have hcentW : ∀ z : ArchimedeanGL.EnvelopingCenter K r, ∃ χ : (Fin r → ℂ) → ℂ,
      Differentiable ℂ χ ∧ ∀ x ∈ W, ∀ g,
        envelopingDerivativeCLM p hsmooth hcalc rho s₀ hN hrho R L hπ
          (ArchimedeanGL.centerInclusion K r z) g (k x) = χ x * G x g := by
    intro z
    obtain ⟨χ, hχ, hχU⟩ := hcent z
    refine ⟨χ, hχ, fun x hx g => ?_⟩
    have hEq : EqOn (fun y => envelopingDerivativeCLM p hsmooth hcalc rho s₀ hN hrho R L hπ
        (ArchimedeanGL.centerInclusion K r z) g (k y)) (fun y => χ y * G y g) (W ∩ U) := by
      intro y hy
      change envelopingDerivativeCLM p hsmooth hcalc rho s₀ hN hrho R L hπ
        (ArchimedeanGL.centerInclusion K r z) g (k y) = χ y * G y g
      rw [envelopingDerivativeCLM_apply p hsmooth hcalc rho s₀ hN hrho R L hp hπ]
      change envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) (G y) g = χ y * G y g
      by_cases hqy : q y = 0
      · have hG0 : G y = 0 := by rw [hGeq y hy, hqy, zero_smul]
        rw [hG0, envelopingDerivative_zero hp]
        simp
      · have hΦs : IsArchimedeanSmooth p (Φ y) := by
          have hΦG : Φ y = (q y)⁻¹ • G y := by
            rw [hGeq y hy, smul_smul, inv_mul_cancel₀ hqy, one_smul]
          rw [hΦG]
          exact (hGsmooth y).smul _
        rw [hGeq y hy, envelopingDerivative_smul hp _ _ hΦs, hχU y hy.2]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    exact hEq.of_subset_closure (hk _).continuousOn
      ((hχ.differentiableOn.mul (hGd g)).continuousOn) inter_subset_left hWU hx
  -- Taylor coefficients of the numerator along lines.
  have htaylor : ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ), ∃ x : 𝔉, lineJet G ν e j = toF x ∧
      ∀ φ : 𝔉 →L[ℂ] ℂ, φ x = iteratedDeriv j (fun t : ℂ => φ (k (ν + t • e))) 0 := by
    intro ν hν e j
    obtain ⟨x, hx⟩ := exists_lineTaylorCoefficient p hsmooth hcalc rho s₀ hN hrho R L hI3 hfc hL
      hWo hk hν e j
    refine ⟨x, funext fun g => ?_, hx⟩
    rw [← Covering.CentralCover.evalCLM_apply hsmooth hcalc rho _ s₀ hN hrho R L g x, hx]
    simp only [Covering.CentralCover.evalCLM_apply]
    rfl
  have hjet0 : ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ) (x : 𝔉),
      (∀ φ : 𝔉 →L[ℂ] ℂ, φ x = iteratedDeriv j (fun t : ℂ => φ (k (ν + t • e))) 0) →
      ∀ φ : 𝔉 →L[ℂ] ℂ, (∀ y ∈ W, φ (k y) = 0) → φ x = 0 := by
    intro ν hν e j x hx φ hφ
    rw [hx φ]
    have hev : (fun t : ℂ => φ (k (ν + t • e))) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hlineW ν hν e] with t ht using hφ _ ht
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_const_zero]
  -- The Borel constant term as a continuous linear form.
  let Λb : E → 𝔉 →L[ℂ] ℂ := fun g =>
    (borelDomainAverage meas hmeas lb hlb g).comp
      (toContinuousMapCLM p hsmooth hcalc rho s₀ hN hrho R L hpc)
  have hΛb : ∀ (x : 𝔉) (g : E), Λb g x = borelConstantTerm Ub (toF x) g := by
    intro x g
    refine (borelConstantTerm_eq_borelDomainAverage Ub meas hmeas lb hlb hlbU hlbrat
      (toContinuousMapCLM p hsmooth hcalc rho s₀ hN hrho R L hpc x) (fun a y => ?_) g).symm
    rw [toContinuousMapCLM_apply, toContinuousMapCLM_apply, hlbrat]
    exact isLeftInvariantUnder_toFun p hsmooth hcalc rho s₀ hN hrho R L x _
      (by rw [hs]; exact ⟨_, rfl⟩) y
  -- Every element of the space with the genuine and centre-finite properties is a form.
  have hform : ∀ x : 𝔉, IsGenuine incl ε (toF x) → IsCenterFinite p (toF x) →
      IsSmoothGenuineAutomorphicForm p incl ε s (toF x) := fun x hg hc =>
    ⟨continuous_toFun p hsmooth hcalc rho s₀ hN hrho R L x, hg,
      fun t y => isLeftInvariantUnder_toFun p hsmooth hcalc rho s₀ hN hrho R L x (s t)
        (by rw [hs]; exact ⟨t, rfl⟩) y,
      hasFiniteLevel_toFun p hsmooth hcalc rho s₀ hN hrho R L hL x,
      isArchimedeanSmooth_toFun p hsmooth hcalc rho s₀ hN hrho R L x, hc,
      hasUniformModerateGrowth_toFun p hsmooth hcalc rho s₀ hN hrho R L hp hheight x⟩
  refine ⟨W, hWo, hν₁W, q, hqW, (Filter.not_eventually.mp hq0).mono fun x hx => hx, G, hGd,
    hnum, ?_, ?_, ?_⟩
  · intro ν hν e j
    obtain ⟨x, hxG, hx⟩ := htaylor ν hν e j
    rw [hxG]
    refine hform x ?_ ?_
    · intro a g
      have h := hjet0 ν hν e j x hx (ev (incl a * g) - (ε a : ℂ) • ev g) fun y hy => by
        rw [hΛgen, sub_eq_zero]
        exact hGgen y hy a g
      rw [hΛgen, sub_eq_zero] at h
      exact h
    · have hGan : ∀ g : E, AnalyticAt ℂ (fun t : ℂ => G (ν + t • e) g) 0 := fun g =>
        DifferentiableOn.analyticAt ((hGd g).comp (by fun_prop :
          DifferentiableOn ℂ (fun t : ℂ => ν + t • e) {t : ℂ | ν + t • e ∈ W}) fun _ ht => ht)
          (hlineW ν hν e)
      have hexp : ∀ z : ArchimedeanGL.EnvelopingCenter K r, ∃ c : ℕ → ℂ,
          envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) (toF x) =
            ∑ i ∈ Finset.range (j + 1), c i • lineJet G ν e i := by
        intro z
        obtain ⟨χ, hχ, hχW⟩ := hcentW z
        have hχan : AnalyticAt ℂ (fun t : ℂ => χ (ν + t • e)) 0 :=
          (hχ.comp (by fun_prop : Differentiable ℂ fun t : ℂ => ν + t • e)).analyticAt 0
        refine ⟨fun i => (j.choose i : ℂ) * iteratedDeriv (j - i) (fun t : ℂ => χ (ν + t • e)) 0,
          funext fun g => ?_⟩
        rw [← envelopingDerivativeCLM_apply p hsmooth hcalc rho s₀ hN hrho R L hp hπ, hx]
        have hev : (fun t : ℂ => envelopingDerivativeCLM p hsmooth hcalc rho s₀ hN hrho R L hπ
            (ArchimedeanGL.centerInclusion K r z) g (k (ν + t • e))) =ᶠ[𝓝 0]
              fun t => G (ν + t • e) g * χ (ν + t • e) := by
          filter_upwards [hlineW ν hν e] with t ht
          rw [hχW _ ht g, mul_comm]
        rw [hev.iteratedDeriv_eq, LineJet.iteratedDeriv_mul_eq_sum (hGan g) hχan]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rfl
      have hspan : Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
            envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) (toF x)) ≤
          Submodule.span ℂ (Set.range fun i : Fin (j + 1) => lineJet G ν e i) := by
        rw [Submodule.span_le]
        rintro _ ⟨z, rfl⟩
        obtain ⟨c, hc⟩ := hexp z
        dsimp only
        rw [hc]
        exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
      have := FiniteDimensional.span_of_finite ℂ
        (Set.finite_range fun i : Fin (j + 1) => lineJet G ν e i)
      exact Submodule.finiteDimensional_of_le hspan
  · intro g
    exact (hk (Λb g)).congr fun ν _ => (hΛb (k ν) g).symm
  · intro ν hν e j
    obtain ⟨x, hxG, hx⟩ := htaylor ν hν e j
    funext g
    rw [hxG, ← hΛb x g, hx]
    simp only [hΛb]
    rfl

end Core

/-- **Local regularization from the three inputs.** The Fréchet form of the meromorphic
continuation (`KPCoverFrechetContinuationStatement`), the centre characters of the continued
series (`KPEisensteinCenterCharacterStatement`) and the Taylor coefficients of weakly holomorphic
curves in the spaces of uniform moderate growth (`CoverUniformGrowthTaylorStatement`) imply
`KPEisensteinLocalRegularizationStatement`. -/
theorem kpEisensteinLocalRegularization_of_inputs
    (h₁ : KPCoverFrechetContinuationStatement.{u, w})
    (h₂ : KPEisensteinCenterCharacterStatement.{u, w})
    (h₃ : Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, max u w}) :
    KPEisensteinLocalRegularizationStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer f hf ν₁
  let := D.adelicTopology
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  obtain ⟨N, rho, hN, hrho, hgrowth⟩ := exists_kpMatrixEmbedding K r
  have hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  obtain ⟨B, hν₁B, R, L, hL, F', S, hF', hF'eq⟩ :=
    h₁ K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer f hf rho hN hrho hsmooth
      hcalc ν₁
  obtain ⟨Cg, hCg, kg, hkg⟩ := hgrowth R
  obtain ⟨lb, hlb, hlbU, hlbrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  obtain ⟨meas, hmeas⟩ := exists_isCovolumeOneAdeleHaar K
  have hfgen := kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hchar hf
  have hflat : ∀ x, IsGenuine (inl D.cocycle) ε
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f x) := by
    intro x a g
    have hpa : kpNumberFieldAdelicProjection D (inl D.cocycle a * g) =
        kpNumberFieldAdelicProjection D g := by
      rw [map_mul, kpNumberFieldAdelicProjection_inl, one_mul]
    rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
      flatBorelFamily_eq_borelIwasawaHeightCharacter, hpa, hfgen a g]
    ring
  have hgen : ∀ ν ∈ U, IsGenuine (inl D.cocycle) ε (Eis ν f) := by
    intro ν hν a g
    have h := (hMer f hf (inl D.cocycle a * g)).eq_of_eqOn_isOpen
      ((hMer f hf g).mul_const (ε a : ℂ)) (isOpen_setOf_isKPEisensteinDominant l)
      (nonempty_setOf_isKPEisensteinDominant l) (fun x hx _ _ => by
        have hF := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f
        change Eis x f (inl D.cocycle a * g) = Eis x f g * ε a
        rw [hDom x hx f hf _ hF, kpEisensteinSeries_isGenuine D σ (hflat x) a g, mul_comm])
      ν hν hν
    rw [h, mul_comm]
  have hcent := h₂ K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer
  exact exists_localRegularization_of_frechet (kpNumberFieldAdelicProjection D) hsmooth hcalc
    rho (kpCoverRationalLift D σ) hN hrho R L h₃
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
    (kpCoverProjection_isCoveringMap D hOpen hπ)
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ) (inl D.cocycle) ε σ
    (range_kpCoverRationalLift D σ)
    ⟨Cg, hCg, kg, fun e => by
      have h := hkg (linearSchemeProjection (kpNumberFieldAdelicProjection D) e)
      rwa [adelicHomeomorph_linearSchemeProjection] at h⟩
    hL (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) meas hmeas lb hlb hlbU hlbrat
    (fun ν => Eis ν f) U (hMer f hf) hgen
    (fun z => (hcent z).imp fun χ hχ => ⟨hχ.1, fun ν hν => hχ.2 f hf ν hν⟩)
    hF' (fun ν hν => (hF'eq ν hν).1) hν₁B

/-- **Reduction of the local regularization.** The Fréchet form of the meromorphic continuation
(`KPCoverFrechetContinuationStatement`), the centre characters of the continued series
(`KPEisensteinCenterCharacterStatement`) and the Taylor coefficients of weakly holomorphic curves
in the spaces of uniform moderate growth on finite central coverings
(`CoverUniformGrowthTaylorStatement`, at the universe of the cover) together imply
`KPEisensteinLocalRegularizationStatement`. -/
def KPEisensteinLocalRegularizationReductionStatement : Prop :=
  KPCoverFrechetContinuationStatement.{u, w} → KPEisensteinCenterCharacterStatement.{u, w} →
    Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, max u w} →
      KPEisensteinLocalRegularizationStatement.{u, w}

theorem kpEisensteinLocalRegularizationReduction :
    KPEisensteinLocalRegularizationReductionStatement.{u, w} :=
  fun h₁ h₂ h₃ => kpEisensteinLocalRegularization_of_inputs h₁ h₂ h₃

end Langlands.KazhdanPatterson
