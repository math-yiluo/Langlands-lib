import Langlands.Shimura.Unitary.KottwitzSplitSelfDualFactorMeasures
import Langlands.Shimura.Unitary.KottwitzSplitSelfDualConjugation
import Langlands.TraceFormula.PiOrbitalProductFormula
import Langlands.TraceFormula.PiQuotientMeasure
import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Langlands.TraceFormula.TwistedOrbitalProduct
import Langlands.TraceFormula.SplitOrbitalMatching

/-! # The singular orbital identity at the split charts from its factors

The orbital integrals of `f_j` and the twisted orbital integrals of `φ_j` at the split charts as
products over the upper places and the multiplier, and the singular orbital identity at the
split charts from the factor singular identity, the multiplier fundamental lemma, the product
formulas for self-dual measures and the split rank formula
(`splitChartSingularOrbitalIdentity_of_factor`). -/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section PiTwist

variable {ι : Type*} [Fintype ι] {G : ι → Type v} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, SecondCountableTopology (G i)]

/-- The twisted orbit function of a product function for a product twist is the product of the
factor twisted orbit functions. -/
theorem twistedOrbitFunction_piTwist (θ : ∀ i, G i →* G i) (δ : ∀ i, G i)
    (f : ∀ i, G i → ℂ) :
    twistedOrbitFunction (piTwist θ) δ (fun x => ∏ i, f i (x i)) =
      (fun q => ∏ i, twistedOrbitFunction (θ i) (δ i) (f i) (q i)) ∘
        piLeftQuotientHomeomorph (fun i => twistedCentralizer (θ i) (δ i))
          (twistedCentralizer (piTwist θ) δ) (mem_twistedCentralizer_piTwist θ δ) := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- **Twisted orbital integrals of product functions.** If the coset space of the twisted
centralizer of `δ` for a product twist carries the product of the factor quotient measures,
the twisted orbital integral of a product function is the product of the factor twisted orbital
integrals. -/
theorem twistedOrbitalIntegral_piTwist (θ : ∀ i, G i →* G i) (δ : ∀ i, G i)
    (ν : Measure (LeftQuotient (twistedCentralizer (piTwist θ) δ)))
    (ν' : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) (δ i))))
    [∀ i, SigmaFinite (ν' i)]
    (he : MeasurePreserving (piLeftQuotientHomeomorph (fun i => twistedCentralizer (θ i) (δ i))
      (twistedCentralizer (piTwist θ) δ) (mem_twistedCentralizer_piTwist θ δ)) ν
        (Measure.pi ν'))
    (f : ∀ i, G i → ℂ) :
    twistedOrbitalIntegral (piTwist θ) δ ν (fun x => ∏ i, f i (x i)) =
      ∏ i, twistedOrbitalIntegral (θ i) (δ i) (ν' i) (f i) := by
  let : ∀ i, SecondCountableTopology (LeftQuotient (twistedCentralizer (θ i) (δ i))) := fun i =>
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  unfold twistedOrbitalIntegral
  rw [twistedOrbitFunction_piTwist]
  exact (he.integral_comp
    (piLeftQuotientHomeomorph _ _ (mem_twistedCentralizer_piTwist θ δ)).measurableEmbedding
    (fun p => ∏ i, twistedOrbitFunction (θ i) (δ i) (f i) (p i))).trans
      (integral_fintype_prod_eq_prod _)

end PiTwist

section Helpers

/-- Products of signs `(-1)^{a_i - b_i}` add the lengths. -/
theorem prod_neg_one_zpow_toNat {ι : Type*} [Fintype ι] (a b : ι → ℕ∞) (ha : ∀ i, a i ≠ ⊤)
    (hb : ∀ i, b i ≠ ⊤) :
    ∏ i, (-1 : ℂ) ^ (((a i).toNat : ℤ) - (b i).toNat) =
      (-1 : ℂ) ^ ((((∑ i, a i) + 1).toNat : ℤ) - ((∑ i, b i) + 1).toNat) := by
  classical
  have hsum : ∀ c : ι → ℕ∞, (∀ i, c i ≠ ⊤) → ((∑ i, c i) + 1).toNat = (∑ i, (c i).toNat) + 1 := by
    intro c hc
    have : ∑ i, c i = ((∑ i, (c i).toNat : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (ENat.natCast_toNat (hc i)).symm
    rw [this, ← Nat.cast_one, ← Nat.cast_add, ENat.toNat_natCast]
  rw [hsum a ha, hsum b hb]
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  have key : ∀ s : Finset ι, ∏ i ∈ s, (-1 : ℂ) ^ (((a i).toNat : ℤ) - (b i).toNat) =
      (-1 : ℂ) ^ (∑ i ∈ s, (((a i).toNat : ℤ) - (b i).toNat)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.sum_insert his, zpow_add₀ hne, ih]
  rw [key Finset.univ]
  congr 1
  push_cast
  rw [Finset.sum_sub_distrib]
  ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A Haar measure that is a multiple `l • M` of a Haar measure has `l ≠ 0` and `l ≠ ⊤`. -/
theorem smul_ne_zero_ne_top_of_isHaarMeasure (m M : Measure G) [m.IsHaarMeasure]
    [M.IsHaarMeasure] (l : ENNReal) (h : m = l • M) : l ≠ 0 ∧ l ≠ ⊤ := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have hpos : 0 < M K := Measure.measure_pos_of_mem_nhds M hK1
  have hfin : m K < ⊤ := hK.measure_lt_top
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have hmpos : 0 < m K := Measure.measure_pos_of_mem_nhds m hK1
    rw [h, hl, zero_smul, Measure.coe_zero, Pi.zero_apply] at hmpos
    exact lt_irrefl _ hmpos
  · rw [h, hl, Measure.smul_apply, smul_eq_mul, ENNReal.top_mul hpos.ne'] at hfin
    exact lt_irrefl _ hfin

/-- If a product of Haar measures on locally compact groups is right invariant, so is every
factor. -/
theorem isMulRightInvariant_factors_of_prod {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, LocallyCompactSpace (H i)] [∀ i, T2Space (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
    [∀ i, SigmaFinite (μ i)] (ν : Measure G) [ν.IsHaarMeasure] [SigmaFinite ν] [T2Space G]
    [((Measure.pi μ).prod ν).IsMulRightInvariant] :
    (∀ i, (μ i).IsMulRightInvariant) ∧ ν.IsMulRightInvariant := by
  classical
  choose K hK hK1 using fun i => exists_compact_mem_nhds (1 : H i)
  obtain ⟨K₂, hK₂, hK₂1⟩ := exists_compact_mem_nhds (1 : G)
  have hpos : ∀ i, μ i (K i) ≠ 0 := fun i => (Measure.measure_pos_of_mem_nhds _ (hK1 i)).ne'
  have hfin : ∀ i, μ i (K i) ≠ ⊤ := fun i => (hK i).measure_lt_top.ne
  have hmeas : ∀ i, MeasurableSet (K i) := fun i => (hK i).isClosed.measurableSet
  have hpi : (Measure.pi μ).IsMulRightInvariant :=
    isMulRightInvariant_fst_of_prod (Measure.pi μ) ν K₂ hK₂.isClosed.measurableSet
      (Measure.measure_pos_of_mem_nhds ν hK₂1).ne' hK₂.measure_lt_top.ne
  refine ⟨fun k => isMulRightInvariant_of_pi μ K hmeas hpos hfin k, ?_⟩
  refine isMulRightInvariant_snd_of_prod (Measure.pi μ) ν (Set.univ.pi K)
    (MeasurableSet.univ_pi hmeas) ?_ ?_
  · rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hpos i
  · rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hfin i

end Helpers

section OrdinaryProduct

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

attribute [local instance] padicFieldCharZero
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel
attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower
attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing
attribute [local instance] baseField_properSpace

local instance generalLinearSecondCountableA {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n F.Carrier) :=
  padicGeneralLinear_secondCountable F n

local instance generalLinearLocallyCompactA {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearLocallyCompactSpace n

local instance sphericalHaarRightInvariantA {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    (sphericalHaar F n).IsMulRightInvariant := by
  rw [sphericalHaar_eq_generalLinearHaar F n]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier n

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Orbital integrals of `f_j` as products over the factors.** Given right invariant Haar
measures `my_w` and `m₁` on the centralizers of the coordinates of `x` and compatible quotient
measures, there is a quotient measure `ν₀` compatible with `mF` and the transported product of
the `my_w` and `m₁` for which the orbital integral of `f_j` at `x` is the product of the factor
orbital integrals of the base changed factor test functions. -/
theorem exists_ordinaryProduct (B : SphericalBaseChange hΦ D)
    (F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))
    (b : ∀ w : UpperPlace E K p, SphericalHeckeAlgebra
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r →ₐ[ℂ]
      SphericalHeckeAlgebra (splitPlaceField w.1) r)
    (hb : ∀ w : UpperPlace E K p, IsUnramifiedBaseChangeHom (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r (b w))
    (b₁ : SphericalHeckeAlgebra D.extension.field 0 →ₐ[ℂ]
      SphericalHeckeAlgebra (PadicField.rational p) 0)
    (hb₁ : IsUnramifiedBaseChangeHom (PadicField.rational p) D.extension.field
      (localDegree p θ nfun * j) 0 b₁)
    (x : LocalPoints σ (rationalPrimePlace p))
    (mF : Measure (LocalPoints σ (rationalPrimePlace p))) [mF.IsHaarMeasure]
    (hmF : mF (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = 1)
    (my : ∀ w : UpperPlace E K p, Measure (glCentralizer ((baseCoordinates c hsplit x).1 w)))
    (hmy : ∀ w, (my w).IsHaarMeasure) (hmyR : ∀ w, (my w).IsMulRightInvariant)
    (m₁ : Measure (glCentralizer (baseCoordinates c hsplit x).2)) [m₁.IsHaarMeasure]
    [m₁.IsMulRightInvariant]
    (ν : ∀ w : UpperPlace E K p,
      Measure (LeftQuotient (glCentralizer ((baseCoordinates c hsplit x).1 w))))
    (hν : ∀ w, IsCompatible (glCentralizer ((baseCoordinates c hsplit x).1 w))
      (sphericalHaar (splitPlaceField w.1) r) (my w) (ν w))
    (ν₁ : Measure (LeftQuotient (glCentralizer (baseCoordinates c hsplit x).2)))
    (hν₁ : IsCompatible (glCentralizer (baseCoordinates c hsplit x).2)
      (sphericalHaar (PadicField.rational p) 0) m₁ ν₁) :
    ∃ (M₀ : Measure (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x))
      (ν₀ : Measure (LeftQuotient
        (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x))),
      M₀ = ((Measure.pi my).prod m₁).map (ordinaryCentralizerCoordinates c hsplit x).symm ∧
      ∃ _ : M₀.IsMulRightInvariant,
      IsCompatible (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x)
        mF M₀ ν₀ ∧
      twistedOrbitalIntegral (MonoidHom.id _) x ν₀ (complexHeckeFunction B.fj) =
        (∏ w, orbitalIntegral ((baseCoordinates c hsplit x).1 w) (ν w)
          ⇑(b w (List.ofFn (factorTestFunction D hsplit F w)).prod)) *
          orbitalIntegral (baseCoordinates c hsplit x).2 ν₁ ⇑(b₁ (multiplierTestFunction D)) := by
  classical
  have := nonempty_upperPlace hsplit
  let fw (w : UpperPlace E K p) : SchwartzBruhat (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) :=
    (b w (List.ofFn (factorTestFunction D hsplit F w)).prod).val
  let f₁ : SchwartzBruhat (GeneralLinear 1 (PadicField.rational p).Carrier) :=
    (b₁ (multiplierTestFunction D)).val
  let e := (baseCoordinates c hsplit).symm
  let y := e.symm x
  let Cw (w : UpperPlace E K p) := twistedCentralizer (MonoidHom.id _) (y.1 w)
  let Cπ := twistedCentralizer (MonoidHom.id _) y.1
  let C₁ := twistedCentralizer (MonoidHom.id _) y.2
  -- transport the data to the coordinates `y`
  let my' : ∀ w, Measure (Cw w) := my
  let m₁' : Measure C₁ := m₁
  let ν' : ∀ w, Measure (LeftQuotient (Cw w)) := ν
  let ν₁' : Measure (LeftQuotient C₁) := ν₁
  have hmy' : ∀ w, (my' w).IsHaarMeasure := hmy
  have hmyR' : ∀ w, (my' w).IsMulRightInvariant := hmyR
  have : m₁'.IsHaarMeasure := inferInstanceAs (m₁.IsHaarMeasure)
  have : m₁'.IsMulRightInvariant := inferInstanceAs (m₁.IsMulRightInvariant)
  have hν' : ∀ w, IsCompatible (Cw w) (sphericalHaar (splitPlaceField w.1) r) (my' w) (ν' w) := hν
  have hν₁' : IsCompatible C₁ (sphericalHaar (PadicField.rational p) 0) m₁' ν₁' := hν₁
  have hCw (w : UpperPlace E K p) :
      IsClosed (Cw w : Set (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) :=
    isClosed_twistedCentralizer_of_continuous (MonoidHom.id _) continuous_id (y.1 w)
  have hCπ := isClosed_of_forall_mem_iff Cw Cπ (mem_twistedCentralizer_pi y.1) hCw
  have hC₁ := isClosed_twistedCentralizer_of_continuous (MonoidHom.id _) continuous_id y.2
  let μw (w : UpperPlace E K p) := sphericalHaar (splitPlaceField w.1) r
  obtain ⟨mπ, hmπ, hmπR, hmπval, νπ, hνπ, hprod⟩ :=
    exists_compatible_piLeftQuotient Cw Cπ (mem_twistedCentralizer_pi y.1) hCw μw my' hmy' hmyR'
      ν' hν'
  have : ∀ w, SigmaFinite (ν' w) := fun w => by
    let : (ν' w).Regular := (hν' w).regular
    let := leftQuotient_locallyCompactSpace (Cw w)
    let := (leftQuotient_isOpenQuotientMap (Cw w)).secondCountableTopology
    infer_instance
  have hπ := orbitalIntegral_piTensor y.1 νπ ν' hprod fw
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  let : LocallyCompactSpace Cπ := hCπ.locallyCompactSpace
  let : SecondCountableTopology Cπ := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace C₁ := hC₁.locallyCompactSpace
  let : SecondCountableTopology C₁ := IsEmbedding.subtypeVal.secondCountableTopology
  have : ∀ w, LocallyCompactSpace (Cw w) := fun w => (hCw w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (Cw w) := fun w =>
    IsEmbedding.subtypeVal.secondCountableTopology
  let hθ : ∀ z, MonoidHom.id _ (e z) = e (MonoidHom.id _ z.1, MonoidHom.id _ z.2) :=
    fun _ => rfl
  have hP := twistedOrbitalProduct e (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) hθ x
    (Measure.pi μw) (sphericalHaar (PadicField.rational p) 0) mπ m₁' νπ ν₁' hCπ hC₁ hνπ hν₁'
  -- the product measure is the transported product
  have : ∀ w, SigmaFinite ((my' w).map (Subtype.val : Cw w → _)) := fun w =>
    (hCw w).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
  let φπ := piSubgroupEquiv Cw Cπ (mem_twistedCentralizer_pi y.1)
  have hφ : Measurable (φπ.symm : (∀ w, Cw w) → Cπ) := (map_continuous φπ.symm).measurable
  have hmπ' : mπ = (Measure.pi my').map φπ.symm := by
    apply hCπ.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    refine hmπval.trans ?_
    refine (Measure.pi_map_pi (fun w => measurable_subtype_coe.aemeasurable)).symm.trans ?_
    exact (Measure.map_map measurable_subtype_coe hφ).symm
  have key : ((Measure.pi my').map φπ.symm).prod m₁' =
      ((Measure.pi my').prod m₁').map (Prod.map φπ.symm id) := by
    rw [← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id]
  have hm₀ : twistedCentralizerProductMeasure e (MonoidHom.id _) (MonoidHom.id _)
      (MonoidHom.id _) hθ x mπ m₁' =
      ((Measure.pi my).prod m₁).map (ordinaryCentralizerCoordinates c hsplit x).symm := by
    unfold twistedCentralizerProductMeasure productSubgroupMeasure
    rw [hmπ', key, Measure.map_map (map_continuous (prodSubgroupHomeomorph Cπ C₁).symm).measurable
        (hφ.prodMap measurable_id),
      Measure.map_map (map_continuous (twistedCentralizerProductEquiv e (MonoidHom.id _)
        (MonoidHom.id _) (MonoidHom.id _) hθ x)).measurable
        ((map_continuous (prodSubgroupHomeomorph Cπ C₁).symm).measurable.comp
          (hφ.prodMap measurable_id))]
    rfl
  refine ⟨_, twistedOrbitProductMeasure e (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) hθ x
    νπ ν₁', hm₀, inferInstance, ?_, ?_⟩
  · rw [eq_map_baseCoordinates_symm D.geometric hsplit D.baseOpen mF hmF]
    exact hP.1
  · have htest : complexHeckeFunction B.fj = fun g =>
        SchwartzBruhat.piTensor fw (e.symm g).1 * f₁ (e.symm g).2 := by
      funext g
      have h := complexHeckeFunction_fj_eq_splitProductBaseChange D hsplit F B b hb b₁ hb₁
        (e.symm g)
      change complexHeckeFunction B.fj (e (e.symm g)) = _ at h
      rw [e.apply_symm_apply] at h
      exact h
    rw [htest, hP.2 (SchwartzBruhat.piTensor fw) f₁]
    change orbitalIntegral y.1 νπ (SchwartzBruhat.piTensor fw) * orbitalIntegral y.2 ν₁' f₁ = _
    rw [hπ]
    rfl

end OrdinaryProduct

section TwistedProduct

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero
attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower
attribute [local instance] splitPlaceFieldTopology extensionFieldTopology
attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing
attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel
attribute [local instance] matchingFactorGeneralLinearLocallyCompact matchingFactorGeneralLinearT2
  matchingFactorGeneralLinearSecondCountable

local instance twistedProductExtensionTopologicalRing (D' : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsTopologicalRing D'.extension.field.Carrier :=
  extension_isTopologicalRing D'

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Twisted orbital integrals of `φ_j` as products over the factors.** Given right invariant
Haar measures `mz_w` and `mz₁` on the twisted centralizers of the coordinates of `δ` and
compatible quotient measures, there is a quotient measure `ν₀` compatible with `mU` and the
transported product of the `mz_w` and `mz₁` for which the twisted orbital integral of `φ_j` at
`δ` is the product of the factor twisted orbital integrals. -/
theorem exists_twistedProduct
    (F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))
    (δ : D.ExtensionPoints)
    (mU : Measure D.ExtensionPoints) [mU.IsHaarMeasure]
    (hmU : mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1)
    (mz : ∀ w : UpperPlace E K p, Measure (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
      ((canonicalExtensionCoordinates D hsplit δ).1 w)))
    [∀ w, (mz w).IsHaarMeasure] [∀ w, (mz w).IsMulRightInvariant]
    (mz₁ : Measure (twistedCentralizer (canonicalMultiplierTwist D)
      (canonicalExtensionCoordinates D hsplit δ).2)) [mz₁.IsHaarMeasure] [mz₁.IsMulRightInvariant]
    (ν : ∀ w : UpperPlace E K p, Measure (LeftQuotient (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
      ((canonicalExtensionCoordinates D hsplit δ).1 w))))
    (hν : ∀ w, IsCompatible (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
      ((canonicalExtensionCoordinates D hsplit δ).1 w)) (upperFactorHaar D F w) (mz w) (ν w))
    (ν₁ : Measure (LeftQuotient (twistedCentralizer (canonicalMultiplierTwist D)
      (canonicalExtensionCoordinates D hsplit δ).2)))
    (hν₁ : IsCompatible (twistedCentralizer (canonicalMultiplierTwist D)
      (canonicalExtensionCoordinates D hsplit δ).2) (canonicalMultiplierHaar D) mz₁ ν₁) :
    ∃ (M₀ : Measure (twistedCentralizer D.twist δ))
      (ν₀ : Measure (LeftQuotient (twistedCentralizer D.twist δ))),
      M₀ = ((Measure.pi mz).prod mz₁).map (twistedCentralizerCoordinates D hsplit δ).symm ∧
      ∃ _ : M₀.IsMulRightInvariant,
      IsCompatible (twistedCentralizer D.twist δ) mU M₀ ν₀ ∧
      twistedOrbitalIntegral D.twist δ ν₀ (complexHeckeFunction D.phi) =
        (∏ w, twistedOrbitalIntegral
          (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
          ((canonicalExtensionCoordinates D hsplit δ).1 w) (ν w)
            (upperFactorFunction D hsplit F w)) *
          twistedOrbitalIntegral (canonicalMultiplierTwist D)
            (canonicalExtensionCoordinates D hsplit δ).2 ν₁ ⇑(multiplierTestFunction D) := by
  classical
  have := nonempty_upperPlace hsplit
  let e := (canonicalExtensionCoordinates D hsplit).symm
  let y := e.symm δ
  let θw := fun w : UpperPlace E K p =>
    (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
  let Cw (w : UpperPlace E K p) := twistedCentralizer (θw w) (y.1 w)
  let Cπ := twistedCentralizer (piTwist θw) y.1
  let C₁ := twistedCentralizer (canonicalMultiplierTwist D) y.2
  -- transport the data to the coordinates `y`
  let mz' : ∀ w, Measure (Cw w) := mz
  let mz₁' : Measure C₁ := mz₁
  let ν' : ∀ w, Measure (LeftQuotient (Cw w)) := ν
  let ν₁' : Measure (LeftQuotient C₁) := ν₁
  have hmz' : ∀ w, (mz' w).IsHaarMeasure := ‹∀ w, (mz w).IsHaarMeasure›
  have hmzR' : ∀ w, (mz' w).IsMulRightInvariant := ‹∀ w, (mz w).IsMulRightInvariant›
  have : mz₁'.IsHaarMeasure := inferInstanceAs (mz₁.IsHaarMeasure)
  have : mz₁'.IsMulRightInvariant := inferInstanceAs (mz₁.IsMulRightInvariant)
  have hν' : ∀ w, IsCompatible (Cw w) (upperFactorHaar D F w) (mz' w) (ν' w) := hν
  have hν₁' : IsCompatible C₁ (canonicalMultiplierHaar D) mz₁' ν₁' := hν₁
  have hθw : ∀ w, Continuous (θw w) := fun w =>
    continuous_entrywiseAut_of_isModuleTopology (factorFrobeniusOver D w.1) (r + 1)
  have hCw (w : UpperPlace E K p) : IsClosed (Cw w : Set (GeneralLinear (r + 1)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))) :=
    isClosed_twistedCentralizer_of_continuous (θw w) (hθw w) (y.1 w)
  have hCπ := isClosed_of_forall_mem_iff Cw Cπ (mem_twistedCentralizer_piTwist θw y.1) hCw
  have hC₁ := isClosed_twistedCentralizer_of_continuous (canonicalMultiplierTwist D)
    (continuous_canonicalMultiplierTwist D) y.2
  let μw (w : UpperPlace E K p) := upperFactorHaar D F w
  obtain ⟨mπ, hmπ, hmπR, hmπval, νπ, hνπ, hprod⟩ :=
    exists_compatible_piLeftQuotient Cw Cπ (mem_twistedCentralizer_piTwist θw y.1) hCw μw mz'
      hmz' hmzR' ν' hν'
  have : ∀ w, SigmaFinite (ν' w) := fun w => by
    let : (ν' w).Regular := (hν' w).regular
    let := leftQuotient_locallyCompactSpace (Cw w)
    let := (leftQuotient_isOpenQuotientMap (Cw w)).secondCountableTopology
    infer_instance
  have hπ := twistedOrbitalIntegral_piTwist θw y.1 νπ ν' hprod
    (fun w => upperFactorFunction D hsplit F w)
  let : LocallyCompactSpace Cπ := hCπ.locallyCompactSpace
  let : SecondCountableTopology Cπ := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace C₁ := hC₁.locallyCompactSpace
  let : SecondCountableTopology C₁ := IsEmbedding.subtypeVal.secondCountableTopology
  have : ∀ w, LocallyCompactSpace (Cw w) := fun w => (hCw w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (Cw w) := fun w =>
    IsEmbedding.subtypeVal.secondCountableTopology
  have hθ : ∀ z, D.twist (e z) = e (piTwist θw z.1, canonicalMultiplierTwist D z.2) := by
    intro z
    apply (canonicalExtensionCoordinates D hsplit).injective
    rw [canonicalExtensionCoordinates_twist]
    change canonicalExtensionTwist D (canonicalExtensionCoordinates D hsplit
      ((canonicalExtensionCoordinates D hsplit).symm z)) =
      canonicalExtensionCoordinates D hsplit ((canonicalExtensionCoordinates D hsplit).symm _)
    rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hP := twistedOrbitalProduct e (piTwist θw) (canonicalMultiplierTwist D) D.twist hθ δ
    (Measure.pi μw) (canonicalMultiplierHaar D) mπ mz₁' νπ ν₁' hCπ hC₁ hνπ hν₁'
  have : ∀ w, SigmaFinite ((mz' w).map (Subtype.val : Cw w → _)) := fun w =>
    (hCw w).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
  let φπ := piSubgroupEquiv Cw Cπ (mem_twistedCentralizer_piTwist θw y.1)
  have hφ : Measurable (φπ.symm : (∀ w, Cw w) → Cπ) := (map_continuous φπ.symm).measurable
  have hmπ' : mπ = (Measure.pi mz').map φπ.symm := by
    apply hCπ.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    refine hmπval.trans ?_
    refine (Measure.pi_map_pi (fun w => measurable_subtype_coe.aemeasurable)).symm.trans ?_
    exact (Measure.map_map measurable_subtype_coe hφ).symm
  have key : ((Measure.pi mz').map φπ.symm).prod mz₁' =
      ((Measure.pi mz').prod mz₁').map (Prod.map φπ.symm id) := by
    rw [← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id]
  have hm₀ : twistedCentralizerProductMeasure e (piTwist θw) (canonicalMultiplierTwist D)
      D.twist hθ δ mπ mz₁' =
      ((Measure.pi mz).prod mz₁).map (twistedCentralizerCoordinates D hsplit δ).symm := by
    unfold twistedCentralizerProductMeasure productSubgroupMeasure
    rw [hmπ', key, Measure.map_map (map_continuous (prodSubgroupHomeomorph Cπ C₁).symm).measurable
        (hφ.prodMap measurable_id),
      Measure.map_map (map_continuous (twistedCentralizerProductEquiv e (piTwist θw)
        (canonicalMultiplierTwist D) D.twist hθ δ)).measurable
        ((map_continuous (prodSubgroupHomeomorph Cπ C₁).symm).measurable.comp
          (hφ.prodMap measurable_id))]
    rfl
  refine ⟨_, twistedOrbitProductMeasure e (piTwist θw) (canonicalMultiplierTwist D) D.twist hθ δ
    νπ ν₁', hm₀, inferInstance, ?_, ?_⟩
  · have hmU' : Measure.map e ((Measure.pi μw).prod (canonicalMultiplierHaar D)) = mU := by
      refine (congrArg (Measure.map e)
        (map_canonicalExtensionCoordinates D hsplit F mU hmU)).symm.trans ?_
      rw [Measure.map_map (map_continuous e).measurable
        (map_continuous (canonicalExtensionCoordinates D hsplit)).measurable]
      have : (e ∘ canonicalExtensionCoordinates D hsplit) = id :=
        funext fun g => (canonicalExtensionCoordinates D hsplit).symm_apply_apply g
      rw [this, Measure.map_id]
    rw [← hmU']
    exact hP.1
  · have htest : complexHeckeFunction D.phi = fun g =>
        (fun z : ∀ w : UpperPlace E K p, GeneralLinear (r + 1)
            (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) =>
          ∏ w, upperFactorFunction D hsplit F w (z w)) (e.symm g).1 *
          multiplierTestFunction D (e.symm g).2 := by
      funext g
      exact (canonicalExtensionFunction_coordinates D hsplit F g).symm
    rw [htest]
    have h2 := hP.2 (fun z : ∀ w : UpperPlace E K p, GeneralLinear (r + 1)
        (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) =>
          ∏ w, upperFactorFunction D hsplit F w (z w))
      (fun g : CanonicalMultiplierGroup D => ⇑(multiplierTestFunction D) g)
    refine h2.trans ?_
    rw [hπ]
    rfl

end TwistedProduct

section Main

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

attribute [local instance] padicFieldCharZero
attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower
attribute [local instance] splitPlaceFieldTopology extensionFieldTopology
attribute [local instance] heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  heckeGeneralLinearT2 heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing
attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel
attribute [local instance] matchingFactorGeneralLinearLocallyCompact matchingFactorGeneralLinearT2
  matchingFactorGeneralLinearSecondCountable
attribute [local instance] baseField_properSpace

local instance mainExtensionTopologicalRing (D' : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsTopologicalRing D'.extension.field.Carrier :=
  extension_isTopologicalRing D'

local instance mainGeneralLinearSecondCountable {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n F.Carrier) :=
  padicGeneralLinear_secondCountable F n

local instance mainGeneralLinearLocallyCompact {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearLocallyCompactSpace n

local instance mainSphericalHaarRightInvariant {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    (sphericalHaar F n).IsMulRightInvariant := by
  let := heckeFieldTopology F
  let := heckeFieldValuativeRel F
  let := heckeFieldLocalField F
  rw [sphericalHaar_eq_generalLinearHaar F n]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier n

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance mainSplitPlaceFieldBaseAlgebra (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

/-- Scaling a measure by a nonnegative real is scaling by its image in `ℝ≥0∞`. -/
theorem nnreal_smul_measure_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (b : NNReal) :
    b • μ = (b : ENNReal) • μ :=
  Measure.ext fun _ _ => rfl

local instance mainSubgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The self-dual singular identity at exact norms from its factors.** Assume the factor
singular identity `UpperFactorSingularIdentityStatement` and the product formulas for self-dual
measures `SelfDualPiStatement`. At every semisimple `gamma` of a split chart of positive rank,
`ExactNormSelfDualIdentityAt` holds. -/
theorem exactNormSelfDualIdentityAt_of_factor
    (hF1 : UpperFactorSingularIdentityStatement.{u, v, w, uU})
    (hPi₀ : SelfDualPiStatement.{0, v, v, 0}) (hPi₁ : SelfDualPiStatement.{0, v, max v uU, uU})
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
    (B : SphericalBaseChange hΦ D) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hss : IsSemisimple D.geometric gamma) :
    ExactNormSelfDualIdentityAt hsplit B gamma := by
  classical
  intro x δ hx hN mF mU hmF hmU hrF hrU hlevF hlevU ψ mx _ _ md _ _ nx nd hcx hcd hsd
  obtain ⟨hndx, hndδ, l, hlx, hld⟩ := hsd
  have := nonempty_upperPlace hsplit
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  have := baseField_locallyCompactSpace p
  -- factor data
  let F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1) := fun w =>
    (nonempty_splitFactorData D w.1 _ D.cmUnramified
      (placeLabelAlgHom_mem_iff D.geometric (Nat.succ_pos r) w.1)).some
  choose b hb using fun w : UpperPlace E K p =>
    (unramifiedBaseChangeHom p (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r).exists
  obtain ⟨b₁, hb₁⟩ := (unramifiedBaseChangeHom p (PadicField.rational p) D.extension.field
    (localDegree p θ nfun * j) 0).exists
  let y := baseCoordinates c hsplit x
  let z := canonicalExtensionCoordinates D hsplit δ
  have hn : ∀ w, cyclicNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) (z.1 w) =
      baseChange (splitPlaceField w.1).Carrier _ (r + 1) (y.1 w) := fun w => by
    rw [← canonicalExtensionCoordinates_norm_fst, hN]
    exact extensionCoordinates_extendPoints_fst D hsplit x w
  have hn₁ : cyclicNorm D.extension.frobenius (localDegree p θ nfun * j)
      ((z.2 : CanonicalMultiplierGroup D) : GeneralLinear 1 D.extension.field.Carrier) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier) y.2 := by
    rw [← canonicalExtensionCoordinates_norm_snd, hN]
    exact extensionCoordinates_extendPoints_snd D hsplit x
  obtain ⟨Ψ, hΨ, hmatch₁⟩ := multiplier_twistedMatchingVia D b₁ hb₁ hn₁
  -- the measurable structures on the centralizer algebras
  let : ∀ w, MeasurableSpace (upperCommutant c hsplit x w) := fun w => borel _
  have : ∀ w, BorelSpace (upperCommutant c hsplit x w) := fun w => ⟨rfl⟩
  let : ∀ w, MeasurableSpace (upperCommutant c hsplit x w)ˣ := fun w => borel _
  have : ∀ w, BorelSpace (upperCommutant c hsplit x w)ˣ := fun w => ⟨rfl⟩
  let : ∀ w, MeasurableSpace (upperTwistedCommutant D hsplit δ w) := fun w => borel _
  have : ∀ w, BorelSpace (upperTwistedCommutant D hsplit δ w) := fun w => ⟨rfl⟩
  let : ∀ w, MeasurableSpace (upperTwistedCommutant D hsplit δ w)ˣ := fun w => borel _
  have : ∀ w, BorelSpace (upperTwistedCommutant D hsplit δ w)ˣ := fun w => ⟨rfl⟩
  let : MeasurableSpace (multiplierTwistedAlgebra D hsplit δ) := borel _
  have : BorelSpace (multiplierTwistedAlgebra D hsplit δ) := ⟨rfl⟩
  let : MeasurableSpace (multiplierTwistedAlgebra D hsplit δ)ˣ := borel _
  have : BorelSpace (multiplierTwistedAlgebra D hsplit δ)ˣ := ⟨rfl⟩
  let : MeasurableSpace (BaseField p) := borel _
  have : BorelSpace (BaseField p) := ⟨rfl⟩
  let : MeasurableSpace (BaseField p)ˣ := borel _
  have : BorelSpace (BaseField p)ˣ := ⟨rfl⟩
  let : MeasurableSpace (chartCentralizerAlgebra c hsplit x) := borel _
  have : BorelSpace (chartCentralizerAlgebra c hsplit x) := ⟨rfl⟩
  let : MeasurableSpace (chartCentralizerAlgebra c hsplit x)ˣ := borel _
  have : BorelSpace (chartCentralizerAlgebra c hsplit x)ˣ := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D hsplit δ) := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D hsplit δ) := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D hsplit δ)ˣ := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D hsplit δ)ˣ := ⟨rfl⟩
  -- the global centralizer measures as products of factor measures
  have hmx := eq_smul_map_ordinaryCentralizerCoordinates_symm c hsplit hPi₀ ψ x hndx mx l hlx
  have hmd := eq_smul_map_twistedCentralizerCoordinates_symm D hsplit hPi₁ ψ δ hndδ Ψ hΨ md l
    hld
  obtain ⟨hndxw, -⟩ := upperCommutantTraceForm_nondegenerate c hsplit x hndx
  obtain ⟨hndδw, hndm⟩ := upperTwistedTraceForm_nondegenerate D hsplit δ hndδ
  rw [map_multiplierTwistedCentralizerUnitsEquiv_symm D hsplit ψ δ Ψ hndm] at hmd
  -- topological structure of the factor algebras
  have := isModuleTopology_upperCommutant c hsplit x
  have := isModuleTopology_upperTwistedCommutant D hsplit δ
  have := finiteDimensional_upperTwistedCommutant D hsplit δ
  have : ∀ w, FiniteDimensional (BaseField p) (upperCommutant c hsplit x w) := fun w =>
    FiniteDimensional.finiteDimensional_submodule
      (Subalgebra.toSubmodule (upperCommutant c hsplit x w))
  have : ∀ w, IsTopologicalRing (upperCommutant c hsplit x w) := fun w =>
    inferInstanceAs (IsTopologicalRing (upperCommutant c hsplit x w).toSubring)
  have : ∀ w, IsTopologicalRing (upperTwistedCommutant D hsplit δ w) := fun w =>
    inferInstanceAs (IsTopologicalRing (upperTwistedCommutant D hsplit δ w).toSubring)
  have : ∀ w, LocallyCompactSpace (upperCommutant c hsplit x w) := fun w =>
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperCommutant c hsplit x w)).1
  have : ∀ w, LocallyCompactSpace (upperTwistedCommutant D hsplit δ w) := fun w =>
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperTwistedCommutant D hsplit δ w)).1
  have : ∀ w, IsFiniteDimensionalOverLocalField (BaseField p) (upperCommutant c hsplit x w) :=
    fun w => ⟨inferInstance, inferInstance⟩
  have : ∀ w, IsFiniteDimensionalOverLocalField (BaseField p)
      (upperTwistedCommutant D hsplit δ w) := fun w => ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p) (BaseField p) :=
    ⟨inferInstance, inferInstance⟩
  have : ∀ w, SecondCountableTopology (upperCommutant c hsplit x w) := fun w =>
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : ∀ w, SecondCountableTopology (upperTwistedCommutant D hsplit δ w) := fun w =>
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : SecondCountableTopology (BaseField p) :=
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : ∀ w, CompactOpenExhaustion (upperCommutant c hsplit x w) := fun w =>
    IsFiniteDimensionalOverLocalField.compactOpenExhaustion
  have : ∀ w, CompactOpenExhaustion (upperTwistedCommutant D hsplit δ w) := fun w =>
    IsFiniteDimensionalOverLocalField.compactOpenExhaustion
  have : CompactOpenExhaustion (BaseField p) :=
    IsFiniteDimensionalOverLocalField.compactOpenExhaustion
  -- the factor measures
  let Uw := fun w => unitHaarOfAdditive (upperCommutant c hsplit x w)
    (pairingSelfDualMeasure ψ (upperCommutantTraceForm c hsplit x w))
  let U₁ := unitHaarOfAdditive (BaseField p) (pairingSelfDualMeasure ψ (baseFieldMulForm p))
  let U'w := fun w => unitHaarOfAdditive (upperTwistedCommutant D hsplit δ w)
    (pairingSelfDualMeasure ψ (upperTwistedTraceForm D hsplit δ w))
  have : ∀ w, (pairingSelfDualMeasure ψ (upperCommutantTraceForm c hsplit x w)).IsAddHaarMeasure :=
    fun w => isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ
      (upperCommutantTraceForm_isSymm c hsplit x w) (hndxw w))
  have : ∀ w, (pairingSelfDualMeasure ψ (upperTwistedTraceForm D hsplit δ w)).IsAddHaarMeasure :=
    fun w => isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ
      (upperTwistedTraceForm_isSymm D hsplit δ w) (hndδw w))
  have : (pairingSelfDualMeasure ψ (baseFieldMulForm p)).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ
      (baseFieldMulForm_isSymm (p := p)) (upperCommutantTraceForm_nondegenerate c hsplit x hndx).2)
  have hUw : ∀ w, (Uw w).IsHaarMeasure := fun w =>
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have hU'w : ∀ w, (U'w w).IsHaarMeasure := fun w =>
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have hU₁ : U₁.IsHaarMeasure := isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  let my : ∀ w, Measure (glCentralizer (y.1 w)) := fun w =>
    (Uw w).map (upperCentralizerUnitsEquiv c hsplit x w).symm
  let m₁ : Measure (glCentralizer y.2) := U₁.map (multiplierCentralizerUnitsEquiv y.2).symm
  let mz : ∀ w, Measure (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom (z.1 w)) := fun w =>
    (U'w w).map (upperTwistedCentralizerUnitsEquiv D hsplit δ w).symm
  let mz₁ := m₁.map Ψ
  have hmy : ∀ w, (my w).IsHaarMeasure := fun w =>
    (upperCentralizerUnitsEquiv c hsplit x w).symm.isHaarMeasure_map (Uw w)
  have hm₁ : m₁.IsHaarMeasure := (multiplierCentralizerUnitsEquiv y.2).symm.isHaarMeasure_map U₁
  have hmz : ∀ w, (mz w).IsHaarMeasure := fun w =>
    (upperTwistedCentralizerUnitsEquiv D hsplit δ w).symm.isHaarMeasure_map (U'w w)
  have hmz₁ : mz₁.IsHaarMeasure := Ψ.isHaarMeasure_map m₁
  -- the centralizers are locally compact and second countable
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  have : T2Space D.extension.field.Carrier := D.extension.localData.fieldT2
  have : LocallyCompactSpace D.extension.field.Carrier := by
    let := D.extension.localData.valuativeRel
    exact D.extension.localData.localField.toLocallyCompactSpace
  have := D.extension.localData.moduleTopology
  have : SecondCountableTopology D.extension.field.Carrier :=
    secondCountable_of_isModuleTopology ℚ_[p] D.extension.field.Carrier
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution D.extension.field.Carrier
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution
    D.extension.field.Carrier
  have := points_secondCountableTopology σ.rationalInvolution D.extension.field.Carrier
  have hCx : IsClosed (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x :
      Set (LocalPoints σ (rationalPrimePlace p))) :=
    isClosed_twistedCentralizer_of_continuous _ continuous_id x
  have : LocallyCompactSpace (twistedCentralizer
      (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x) := hCx.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer
      (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hCδ := isClosed_twistedCentralizer_twist D δ
  have : LocallyCompactSpace (twistedCentralizer D.twist δ) := hCδ.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer D.twist δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hCw : ∀ w, IsClosed (glCentralizer (y.1 w) :
      Set (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) := fun w =>
    isClosed_twistedCentralizer_of_continuous _ continuous_id _
  have : ∀ w, LocallyCompactSpace (glCentralizer (y.1 w)) := fun w =>
    (hCw w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (glCentralizer (y.1 w)) := fun w =>
    TopologicalSpace.Subtype.secondCountableTopology _
  have hC₁ : IsClosed (glCentralizer y.2 : Set (GeneralLinear 1 (PadicField.rational p).Carrier)) :=
    isClosed_twistedCentralizer_of_continuous _ continuous_id _
  have : LocallyCompactSpace (glCentralizer y.2) := hC₁.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer y.2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hCzw : ∀ w, IsClosed (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom (z.1 w) :
      Set (GeneralLinear (r + 1) (w.1.1.adicCompletion K ⊗[BaseField p]
        D.extension.field.Carrier))) := fun w =>
    isClosed_twistedCentralizer_of_continuous _
      (continuous_entrywiseAut_of_isModuleTopology (factorFrobeniusOver D w.1) (r + 1)) _
  have : ∀ w, LocallyCompactSpace (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom (z.1 w)) := fun w =>
    (hCzw w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom (z.1 w)) := fun w =>
    TopologicalSpace.Subtype.secondCountableTopology _
  have hCz₁ : IsClosed (twistedCentralizer (canonicalMultiplierTwist D) z.2 :
      Set (CanonicalMultiplierGroup D)) :=
    isClosed_twistedCentralizer_of_continuous _ (continuous_canonicalMultiplierTwist D) _
  have : LocallyCompactSpace (twistedCentralizer (canonicalMultiplierTwist D) z.2) :=
    hCz₁.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer (canonicalMultiplierTwist D) z.2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  -- the transported product measures and the scalar `l`
  let M₀ := ((Measure.pi my).prod m₁).map (ordinaryCentralizerCoordinates c hsplit x).symm
  let M'₀ := ((Measure.pi mz).prod mz₁).map (twistedCentralizerCoordinates D hsplit δ).symm
  have : M₀.IsHaarMeasure := (ordinaryCentralizerCoordinates c hsplit x).symm.isHaarMeasure_map _
  have : M'₀.IsHaarMeasure := (twistedCentralizerCoordinates D hsplit δ).symm.isHaarMeasure_map _
  have hmx' : mx = l • M₀ := hmx
  have hmd' : md = l • M'₀ := hmd
  obtain ⟨hl0, hltop⟩ := smul_ne_zero_ne_top_of_isHaarMeasure mx M₀ l hmx'
  -- right invariance of the factor measures
  have hM₀ : M₀ = l⁻¹ • mx := by
    rw [hmx', smul_smul, ENNReal.inv_mul_cancel hl0 hltop, one_smul]
  have hM'₀ : M'₀ = l⁻¹ • md := by
    rw [hmd', smul_smul, ENNReal.inv_mul_cancel hl0 hltop, one_smul]
  have : M₀.IsMulRightInvariant := by rw [hM₀]; infer_instance
  have : M'₀.IsMulRightInvariant := by rw [hM'₀]; infer_instance
  have hP₀ : (Measure.pi my).prod m₁ = M₀.map (ordinaryCentralizerCoordinates c hsplit x) := by
    change _ = (Measure.map (ordinaryCentralizerCoordinates c hsplit x).symm _).map _
    rw [Measure.map_map (map_continuous _).measurable (map_continuous _).measurable]
    have : (⇑(ordinaryCentralizerCoordinates c hsplit x) ∘
        ⇑(ordinaryCentralizerCoordinates c hsplit x).symm) = id :=
      funext fun a => (ordinaryCentralizerCoordinates c hsplit x).apply_symm_apply a
    rw [this, Measure.map_id]
  have hP'₀ : (Measure.pi mz).prod mz₁ = M'₀.map (twistedCentralizerCoordinates D hsplit δ) := by
    change _ = (Measure.map (twistedCentralizerCoordinates D hsplit δ).symm _).map _
    rw [Measure.map_map (map_continuous _).measurable (map_continuous _).measurable]
    have : (⇑(twistedCentralizerCoordinates D hsplit δ) ∘
        ⇑(twistedCentralizerCoordinates D hsplit δ).symm) = id :=
      funext fun a => (twistedCentralizerCoordinates D hsplit δ).apply_symm_apply a
    rw [this, Measure.map_id]
  have : ((Measure.pi my).prod m₁).IsMulRightInvariant := by
    rw [hP₀]
    exact isMulRightInvariant_map _ M₀
  have : ((Measure.pi mz).prod mz₁).IsMulRightInvariant := by
    rw [hP'₀]
    exact isMulRightInvariant_map _ M'₀
  obtain ⟨hmyR, hm₁R⟩ := isMulRightInvariant_factors_of_prod my m₁
  obtain ⟨hmzR, hmz₁R⟩ := isMulRightInvariant_factors_of_prod mz mz₁
  -- compatible quotient measures on the factors
  have hνw : ∀ w, ∃ ν, IsCompatible (glCentralizer (y.1 w))
      (sphericalHaar (splitPlaceField w.1) r) (my w) ν := fun w => by
    have : (sphericalHaar (splitPlaceField w.1) r).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : (my w).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    exact compatibleMeasureExists _ (hCw w) _ _
  choose νw hνw using hνw
  have hν₁ : ∃ ν, IsCompatible (glCentralizer y.2) (sphericalHaar (PadicField.rational p) 0)
      m₁ ν := by
    have : (sphericalHaar (PadicField.rational p) 0).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : m₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    exact compatibleMeasureExists _ hC₁ _ _
  obtain ⟨ν₁, hν₁⟩ := hν₁
  have hν'w : ∀ w, ∃ ν, IsCompatible (twistedCentralizer
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom (z.1 w))
      (upperFactorHaar D F w) (mz w) ν := fun w => by
    have : (upperFactorHaar D F w).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : (mz w).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    exact compatibleMeasureExists _ (hCzw w) _ _
  choose ν'w hν'w using hν'w
  have hν'₁ : ∃ ν, IsCompatible (twistedCentralizer (canonicalMultiplierTwist D) z.2)
      (canonicalMultiplierHaar D) mz₁ ν := by
    have : (canonicalMultiplierHaar D).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : mz₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    exact compatibleMeasureExists _ hCz₁ _ _
  obtain ⟨ν'₁, hν'₁⟩ := hν'₁
  -- the product formulas
  obtain ⟨M₀', ν₀, hM₀', _, hν₀, hO⟩ := exists_ordinaryProduct D hsplit B F b hb b₁ hb₁ x mF
    hlevF my hmy hmyR m₁ νw hνw ν₁ hν₁
  obtain ⟨M'₀', ν'₀, hM'₀', _, hν'₀, hTO⟩ := exists_twistedProduct D hsplit F δ mU hlevU mz mz₁
    ν'w hν'w ν'₁ hν'₁
  -- the quotient measures scale inversely to the centralizer measures
  have hinv : l⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hl0
  let b' : NNReal := l⁻¹.toNNReal
  have hb'c : (b' : ENNReal) = l⁻¹ := ENNReal.coe_toNNReal hinv
  have hM₀b : M₀' = b' • mx := by
    rw [hM₀', nnreal_smul_measure_eq, hb'c]
    exact hM₀
  have hM'₀b : M'₀' = b' • md := by
    rw [hM'₀', nnreal_smul_measure_eq, hb'c]
    exact hM'₀
  have : M₀'.IsMulRightInvariant := by rw [hM₀']; infer_instance
  have : M'₀'.IsMulRightInvariant := by rw [hM'₀']; infer_instance
  have hsx := hcx.smul_eq_smul hCx hν₀ (a := 1) (one_smul _ _).symm hM₀b
  have hsd := hcd.smul_eq_smul hCδ hν'₀ (a := 1) (one_smul _ _).symm hM'₀b
  rw [one_smul] at hsx hsd
  -- the factor identities
  have hFw : ∀ w, orbitalIntegral (y.1 w) (νw w)
      ⇑(b w (List.ofFn (factorTestFunction D hsplit F w)).prod) =
      (-1 : ℂ) ^ (((Module.length (factorCommutant w.1 (y.1 w))
          (factorCommutant w.1 (y.1 w))).toNat : ℤ) -
        (Module.length (factorTwistedCommutant D w.1 (z.1 w))
          (factorTwistedCommutant D w.1 (z.1 w))).toNat) *
        twistedOrbitalIntegral (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
          (z.1 w) (ν'w w) (upperFactorFunction D hsplit F w) := fun w => by
    have hssw : IsSemisimpleMatrix ((y.1 w : GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w.1).Carrier) :=
      isSemisimple_chart_of_isStablyConjugate D.geometric hss hx w.1
    have : (show Measure (sigmaCentralizer (factorFrobeniusOver D w.1) (r + 1) (z.1 w)) from
      mz w).IsHaarMeasure := hmz w
    have : (show Measure (sigmaCentralizer (factorFrobeniusOver D w.1) (r + 1) (z.1 w)) from
      mz w).IsMulRightInvariant := hmzR w
    exact hF1 E K A σ r p c θ nfun j D hsplit F w (b w) (hb w) (y.1 w) (z.1 w) hssw (hn w) ψ
      (my w) (mz w) (νw w) (ν'w w) (hνw w) (hν'w w)
      (factorSelfDualMeasures_upper D hsplit ψ x δ w (hndxw w) (hndδw w))
  -- the multiplier identity
  have h₁ := (hmatch₁ m₁ mz₁ ν₁ ν'₁ hν₁ hν'₁ rfl).2.2
  have h₁' : orbitalIntegral y.2 ν₁ ⇑(b₁ (multiplierTestFunction D)) =
      twistedOrbitalIntegral (canonicalMultiplierTwist D) z.2 ν'₁ ⇑(multiplierTestFunction D) := h₁
  -- the sign
  have : ∀ w, FiniteDimensional (BaseField p) (factorCommutant w.1 (y.1 w)) := fun w =>
    finiteDimensional_factorCommutant w.1 _
  have : ∀ w, FiniteDimensional (BaseField p) (factorTwistedCommutant D w.1 (z.1 w)) := fun w =>
    finiteDimensional_factorTwistedCommutant D w.1 _
  have hsign : ∏ w : UpperPlace E K p, (-1 : ℂ) ^ (((Module.length (factorCommutant w.1 (y.1 w))
      (factorCommutant w.1 (y.1 w))).toNat : ℤ) -
        (Module.length (factorTwistedCommutant D w.1 (z.1 w))
          (factorTwistedCommutant D w.1 (z.1 w))).toNat) =
      (-1 : ℂ) ^ (((Module.length (chartCentralizerAlgebra c hsplit x)
          (chartCentralizerAlgebra c hsplit x)).toNat : ℤ) -
        (Module.length (twistedChartCentralizerAlgebra D hsplit δ)
          (twistedChartCentralizerAlgebra D hsplit δ)).toNat) := by
    rw [length_chartCentralizerAlgebra c hsplit x, length_twistedChartCentralizerAlgebra D hsplit δ]
    exact prod_neg_one_zpow_toNat _ _ (fun w => length_self_ne_top (BaseField p) _)
      (fun w => length_self_ne_top (BaseField p) _)
  -- conclusion
  have e₁ : twistedOrbitalIntegral (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x
      (b' • ν₀) (complexHeckeFunction B.fj) =
      b' • twistedOrbitalIntegral (MonoidHom.id _) x ν₀ (complexHeckeFunction B.fj) :=
    integral_smul_nnreal_measure _ _
  have e₂ : twistedOrbitalIntegral D.twist δ (b' • ν'₀) (complexHeckeFunction D.phi) =
      b' • twistedOrbitalIntegral D.twist δ ν'₀ (complexHeckeFunction D.phi) :=
    integral_smul_nnreal_measure _ _
  rw [← hsx, ← hsd, e₁, e₂, hO, hTO, Finset.prod_congr rfl fun w _ => hFw w, h₁',
    Finset.prod_mul_distrib, hsign, NNReal.smul_def, NNReal.smul_def, Complex.real_smul,
    Complex.real_smul]
  ring

end Main

/-- **The singular orbital identity at the split charts from its components.** Assume
the factor singular identity (`UpperFactorSingularIdentityStatement`), the product formulas for
self-dual measures (`SelfDualPiStatement`, in the two universes needed) and the comparison of
split ranks with lengths at the split charts (`SplitChartCentralizerLengthStatement`, whose
premise is `GroupScheme.semisimpleUnitsSplitRank`). Then
`SplitChartSingularOrbitalIdentityStatement` holds. -/
theorem splitChartSingularOrbitalIdentity_of_factor
    (hF1 : UpperFactorSingularIdentityStatement.{u, v, w, uU})
    (hPi₀ : SelfDualPiStatement.{0, v, v, 0}) (hPi₁ : SelfDualPiStatement.{0, v, max v uU, uU})
    (hlen : SplitChartCentralizerLengthStatement.{u, v, w, uU}) :
    SplitChartSingularOrbitalIdentityStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B _ _ _ gamma hss
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos D.rank_pos).symm⟩
  exact singularOrbitalIdentityAt_of_nondegenerateSelfDual hsplit B hss
    (nondegenerateSelfDualSingularOrbitalIdentityAt_of_exactNorm hlen hsplit B hss
      (exactNormSelfDualIdentityAt_of_factor hF1 hPi₀ hPi₁ D hsplit B hss))

end Langlands.Shimura.KottwitzLocal
