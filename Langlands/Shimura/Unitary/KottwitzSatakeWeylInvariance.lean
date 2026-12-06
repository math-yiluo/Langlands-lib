import Langlands.Shimura.Unitary.KottwitzSatakeOrbitalComparison
import Langlands.Shimura.Unitary.KottwitzSatakeWeightedDisplacement
import Langlands.Shimura.Unitary.KottwitzSatakeConvolution
import Langlands.Shimura.Unitary.KottwitzSatakeFixedSupport
import Langlands.Shimura.Unitary.KottwitzChartLevelTopologyProof
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.JacquetLanglands.LocalFieldNormChange

/-! # Weyl invariance of the normalized Satake coefficients -/

noncomputable section

open NumberField MeasureTheory
open scoped Classical NNReal TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual LevelHecke Langlands.HarmonicAnalysis

variable {p : ℕ} [Fact p.Prime]

private theorem distribHaarChar_padicEmbedding (F : PadicField.{uS} p) (T : F.TopologicalData)
    (e : F.Carrier →ₐ[ℚ_[p]] PadicAlgCl p) (a : F.Carrierˣ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    (distribHaarChar F.Carrier a : ℝ) = ‖e a‖ ^ Module.finrank ℚ_[p] F.Carrier := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue,
    T.residueNormalizedAbsoluteValue_eq_normalizedAbs, T.normalizedAbs_eq_canonicalNorm_pow_degree,
    norm_padicAlgHom_eq]

section BaseField

private local instance baseValuativeRel : ValuativeRel (BaseField p) :=
  Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)

private local instance baseLocalField : IsNonarchimedeanLocalField (BaseField p) :=
  Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)

private theorem distribHaarChar_baseEmbedding (a : (BaseField p)ˣ) :
    (distribHaarChar (BaseField p) a : ℝ) = ‖baseEmbedding p a‖ ^ (1 : ℕ) := by
  let b := baseFieldEquiv p
  let a' := Units.map b.toRingEquiv.toMonoidHom a
  have hb' : Continuous b.toRingEquiv.symm :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).continuous
  have hnorm := congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ))
    (JacquetLanglands.fieldNormUnits_map_ringEquiv b.toRingEquiv
      continuous_baseFieldEquiv hb' a)
  simp only [Plancherel.fieldNormUnits_val] at hnorm
  rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, ← hnorm,
    ← HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
  have h := distribHaarChar_padicEmbedding (PadicField.rational p)
    (PadicField.rationalTopologicalData p) (IsScalarTower.toAlgHom ℚ_[p] ℚ_[p] (PadicAlgCl p)) a'
  change (distribHaarChar ℚ_[p] a' : ℝ) = ‖baseEmbedding p a‖ ^ Module.finrank ℚ_[p] ℚ_[p] at h
  simpa only [Module.finrank_self] using h

end BaseField

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n : ℕ}
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

section Coefficients

variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}
variable {J : Subgroup (σ.rationalInvolution.Points S)}
variable (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S

/-- The normalized Satake coefficient as a real number. -/
def satakeRealCoefficient (r : ℕ) (F : LevelHeckeAlgebra ℚ J) (a : Cocharacter E n) : ℝ :=
  (F.val.mapDomain I.exponent a : ℝ) * Real.sqrt (p : ℝ) ^ (-(r : ℤ) * twoRhoPairing a)

private theorem ofReal_satakeRealCoefficient (r : ℕ) (F : LevelHeckeAlgebra ℚ J)
    (a : Cocharacter E n) :
    (satakeRealCoefficient I r F a : ℂ) =
      satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r I F a := by
  rw [satakeTransform_apply, satakeRealCoefficient]
  push_cast
  rfl

omit [IsScalarTower E K A] in
private theorem finsum_satakeCosetValue_mul_level (F : LevelHeckeAlgebra ℚ J)
    {b : G} (hb : b ∈ J) (t : G) :
    (∑ᶠ q : I.zeroFibre, I.satakeCosetValue F (b * t) q) =
      ∑ᶠ q : I.zeroFibre, I.satakeCosetValue F t q := by
  apply congrArg finsum
  funext q
  change F.val ((b * t) • q.val) = F.val (t • q.val)
  rw [mul_smul]
  exact apply_smul_of_mem_fixedVectors F.property ⟨b, hb⟩ _

variable [CharZero S] [Module.Finite ℚ A]
variable [ValuativeRel S] [TopologicalSpace S] [IsNonarchimedeanLocalField S]

private local instance tensorTopology : TopologicalSpace R := moduleTopology S R

private theorem satakeRealCoefficient_weyl (r : ℕ) (hn : 0 < n)
    (f : BaseField p →ₐ[ℚ] S) (hf : e.comp f = baseEmbedding p)
    (hHaar : ∀ u : Sˣ, (distribHaarChar S u : ℝ) = ‖e u‖ ^ r)
    (hJ : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G))
    (F : LevelHeckeAlgebra ℚ J) {a : Cocharacter E n}
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g t b : G}
    (hg : g ∈ J) (hgW : IsWeylPoint hΦ C e s g)
    (ht : IsCocharacterPoint hΦ C e a t) (hb : b ∈ J)
    (hreg : IsRegularDiagonalPoint (C := C) (e := e) (b * t))
    (hnorm : ∀ i k, ‖pointMatrices C e (b * t) i k k‖ =
      ‖(p : PadicAlgCl p)‖ ^ labelledExponent hΦ a i k) :
    satakeRealCoefficient I r F (weylAct s a) = satakeRealCoefficient I r F a := by
  obtain ⟨hreg', hw⟩ := hgW.conj_regular_weightedDisplacement hn f hf a hreg hnorm
  have hwPow (a : Cocharacter E n) :
      (Real.sqrt (p : ℝ) ^ (-twoRhoPairing a)) ^ r =
        Real.sqrt (p : ℝ) ^ (-(r : ℤ) * twoRhoPairing a) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hδ := congrArg (fun x : ℝ => x ^ r) hw
  simp only [mul_pow, hwPow] at hδ
  have hbase := (I.satakeCosetValue_eq_orbitalValue hn f hf hJ hJc F (b * t) hreg).2
  have hconj := (I.satakeCosetValue_eq_orbitalValue hn f hf hJ hJc F
    (g * (b * t) * g⁻¹) hreg').2
  have htranslate : g * (b * t) * g⁻¹ = (g * b * g⁻¹) * (g * t * g⁻¹) := by group
  have hconjLeft := finsum_satakeCosetValue_mul_level I F
    (J.mul_mem (J.mul_mem hg hb) (J.inv_mem hg)) (g * t * g⁻¹)
  rw [← htranslate] at hconjLeft
  rw [finsum_satakeCosetValue_mul_level I F hb, I.finsum_satakeCosetValue F ht, hHaar] at hbase
  rw [hconjLeft, I.finsum_satakeCosetValue F (IsWeylPoint.conj_cocharacterPoint hΦ C e hgW ht), hHaar,
    finsum_orbitalValue_weyl I hn hgW hreg.diagonal F] at hconj
  simp only [satakeRealCoefficient, hbase, hconj]
  rw [mul_right_comm, hδ, mul_right_comm]

private theorem satakeTransform_mem_rationalSatakeImage (hn : 0 < n) (r : ℕ)
    (f : BaseField p →ₐ[ℚ] S) (hf : e.comp f = baseEmbedding p)
    (hFrob : ∀ x, (geometricFrobenius p ^ r) (e x) = e x)
    (hHaar : ∀ u : Sˣ, (distribHaarChar S u : ℝ) = ‖e u‖ ^ r)
    (hJ : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G))
    (hcochar : ∀ a, cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a →
      ∃ t : G, IsCocharacterPoint hΦ C e a t)
    (hWeyl : ∀ s, IsGaloisFixedWeylElement (frobeniusCMPerm hΦ θ ^ r) s →
      ∃ g ∈ J, IsWeylPoint hΦ C e s g)
    (hregular : ∀ {a : Cocharacter E n} {t : G}, IsCocharacterPoint hΦ C e a t →
      ∃ b ∈ J, IsRegularDiagonalPoint (C := C) (e := e) (b * t) ∧
        ∀ i k, ‖pointMatrices C e (b * t) i k k‖ =
          ‖(p : PadicAlgCl p)‖ ^ labelledExponent hΦ a i k)
    (F : LevelHeckeAlgebra ℚ J) :
    satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r I F ∈
      rationalSatakeImage (frobeniusCMPerm hΦ θ) p r := by
  have hsupport (a : Cocharacter E n)
      (ha : a ∈ (satakeTransform hΦ C e r I F).support) :
      cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a :=
    satakeTransform_support_frobenius_fixed I hn hFrob F ha
  refine ⟨hsupport, ?_, fun a => ⟨F.val.mapDomain I.exponent a, satakeTransform_apply I r F a⟩⟩
  intro s hs a
  by_cases ha : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a
  · obtain ⟨t, ht⟩ := hcochar a ha
    obtain ⟨g, hg, hgW⟩ := hWeyl s hs
    obtain ⟨b, hb, hreg, hnorm⟩ := hregular ht
    rw [← ofReal_satakeRealCoefficient, ← ofReal_satakeRealCoefficient,
      satakeRealCoefficient_weyl I r hn f hf hHaar hJ hJc F hg hgW ht hb hreg hnorm]
  · have hb : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) (weylAct s a) ≠ weylAct s a := by
      rw [← hs a]
      intro he
      apply ha
      have hfst := congrArg (fun x : Cocharacter E n => x.1) he
      refine Prod.ext hfst ?_
      funext τ k
      simpa only [weylAct, Equiv.symm_apply_apply] using
        congrArg (fun x : Cocharacter E n => x.2 τ (s τ k)) he
    have hzero (a : Cocharacter E n) (ha : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a ≠ a) :
        satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r I F a = 0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun hm => ha (hsupport a hm)
    rw [hzero _ ha, hzero _ hb]

end Coefficients

variable [Module.Finite ℚ A] {C : GeometricChart c θ}

/-- Each base chart Satake transform belongs to the relative Weyl-invariant rational image. -/
theorem satakeTransform_base_mem_rationalSatakeImage (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := BaseField p)
      hΦ C (baseEmbedding p) c.level) (F : LevelHeckeAlgebra ℚ c.level) :
    satakeTransform (σ := σ) (c := c) (θ := θ) (S := BaseField p)
      hΦ C (baseEmbedding p) 1 I F ∈ rationalSatakeImage (frobeniusCMPerm hΦ θ) p 1 := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  let := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  let : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
  let : Algebra ℚ (BaseField p) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)
  obtain ⟨hJ, hJc⟩ := (chartLevelTopology.{u, v, w, 0} σ n hn p hunr c θ C).1
  refine satakeTransform_mem_rationalSatakeImage I hn 1 (AlgHom.id ℚ (BaseField p))
    (AlgHom.comp_id _) (geometricFrobenius_pow_baseEmbedding 1)
    distribHaarChar_baseEmbedding hJ hJc ?_ ?_ (fun ht =>
      exists_regular_mul_baseCocharacterPoint hn hunr ht) F
  · exact fun a ha => exists_baseCocharacterPoint hn hunr (a := a) (by simpa using ha)
  · exact fun s hs => exists_baseWeylPoint hΦ C hn hunr (s := s) (by simpa using hs)

private local instance (F : PadicField.{uS} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero ℚ_[p] F.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

/-- Each extension chart Satake transform belongs to the relative Weyl-invariant rational image. -/
theorem satakeTransform_extension_mem_rationalSatakeImage (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {r : ℕ}
    (X : FrobeniusExtension.{uS} p r)
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := X.field.Carrier)
      hΦ C (X.embedding.restrictScalars ℚ) (integralLevel C (X.embedding.restrictScalars ℚ)))
    (F : LevelHeckeAlgebra ℚ (integralLevel C (X.embedding.restrictScalars ℚ))) :
    satakeTransform (σ := σ) (c := c) (θ := θ) (S := X.field.Carrier)
      hΦ C (X.embedding.restrictScalars ℚ) r I F ∈ rationalSatakeImage (frobeniusCMPerm hΦ θ) p r := by
  let := X.localData.topology
  let := X.localData.valuativeRel
  let := X.localData.localField
  obtain ⟨hJ, hJc⟩ := (chartLevelTopology.{u, v, w, uS} σ n hn p hunr c θ C).2 r X
  have hHaar (u : X.field.Carrierˣ) :
      (distribHaarChar X.field.Carrier u : ℝ) = ‖X.embedding u‖ ^ r := by
    rw [distribHaarChar_padicEmbedding X.field X.localData X.embedding u, X.cyclic.2.1]
  have hf : (X.embedding.restrictScalars ℚ).comp X.baseMap = baseEmbedding p :=
    AlgHom.ext fun x => X.embedding.commutes (baseFieldEquiv p x)
  refine satakeTransform_mem_rationalSatakeImage I hn r X.baseMap hf
    X.geometricFrobenius_pow_fixes hHaar hJ hJc
    (fun a ha => exists_extensionCocharacterPoint hn hunr X (a := a) ha)
    (fun s hs => exists_extensionWeylPoint hΦ C hn hunr X (s := s) hs)
    (fun ht => exists_regular_mul_extensionCocharacterPoint hn hunr X ht) F

end Langlands.Shimura.KottwitzLocal
