import Langlands.BaseChange.KappaParabolicConstantTerm
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.BaseChange.CyclicInductionLeviLiftStatement
import Langlands.BaseChange.LeviNormDescent
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.Representation.Classification.SupercuspidalTwist

/-!
# Descent of `κ`-weighted orbital integrals to a block Levi subgroup

For a nonarchimedean local field `E`, a block shape `B` of `n`, a continuous character `κ` of
`Eˣ` and a point `d` of the block Levi `M` whose image in `G = GL_n(E)` is regular semisimple
with centralizer inside `M`, the `κ ∘ det`-weighted orbital integral of `φ` at `d` on `G` is
`μG(K) · c` times the `κ ∘ det`-weighted orbital integral on `M` of the `κ`-weighted constant
term `kappaParabolicConstantTerm`, when the commutator maps `u ↦ x⁻¹ u⁻¹ x u` of the radical
multiply its Haar measure by `c · δ_P(x)^{1/2}` at the conjugates `x` of `d` in `M`. See the
paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure GeneralLinear HarmonicAnalysis
open JacquetLanglands QuotientIntegration TraceFormula TwistedVanDijk _root_.Topology
open scoped ENNReal NNReal

universe v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Centralizer

variable {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E] {n : ℕ}
  (B : BlockShape n) (d : B.Levi E)

/-- If the centralizer of a block diagonal element lies in the Levi subgroup, the block diagonal
embedding identifies the centralizer of the element in the Levi product with its centralizer
in `GL_n`. -/
def leviCentralizerEquiv (hC : glCentralizer (B.leviEmbedding E d) ≤ B.leviSubgroup E) :
    twistedCentralizer (MonoidHom.id (B.Levi E)) d ≃ₜ* glCentralizer (B.leviEmbedding E d) := by
  let H := glCentralizer (B.leviEmbedding E d)
  let e : H.subgroupOf (B.leviSubgroup E) ≃ₜ* H :=
    { Subgroup.subgroupOfEquivOfLe hC with
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine (subgroupContinuousMulEquiv (B.leviEquivContinuous E) _ _ fun m => ?_).trans e
  change twistedConj (MonoidHom.id (GeneralLinear n E)) (B.leviEmbedding E m)
      (B.leviEmbedding E d) = B.leviEmbedding E d ↔
    twistedConj (MonoidHom.id (B.Levi E)) m d = d
  simp only [twistedConj, MonoidHom.id_apply, ← map_inv, ← map_mul]
  exact (B.leviEmbedding_injective E).eq_iff

@[simp] theorem leviCentralizerEquiv_apply_val
    (hC : glCentralizer (B.leviEmbedding E d) ≤ B.leviSubgroup E)
    (z : twistedCentralizer (MonoidHom.id (B.Levi E)) d) :
    (leviCentralizerEquiv B d hC z).val = B.leviEmbedding E z.val := rfl

end Centralizer

section RegularCentralizer

variable {R : Type v} [Field R] {n : ℕ} (B : BlockShape n)

/-- The characteristic polynomials of the blocks of a regular semisimple block diagonal element
are pairwise coprime. -/
theorem pairwise_isCoprime_charpoly_of_isRegularSemisimple (m : B.Levi R)
    (hm : IsRegularSemisimple (B.leviEmbedding R m)) :
    Pairwise fun i j => IsCoprime (m i).val.charpoly (m j).val.charpoly := by
  classical
  intro i j hij
  have hsep : (∏ k, (m k).val.charpoly).Separable := by
    have := hm
    unfold IsRegularSemisimple at this
    rwa [charpoly_leviEmbedding] at this
  have hdvd : (m i).val.charpoly * (m j).val.charpoly ∣ ∏ k, (m k).val.charpoly := by
    have h := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ
      (fun k => (m k).val.charpoly) (Finset.subset_univ _)
    rwa [Finset.prod_pair hij] at h
  exact (hsep.of_dvd hdvd).isCoprime

/-- The centralizer of a regular semisimple block diagonal element lies in the Levi
subgroup. -/
theorem glCentralizer_le_leviSubgroup_of_isRegularSemisimple (m : B.Levi R)
    (hm : IsRegularSemisimple (B.leviEmbedding R m)) :
    glCentralizer (B.leviEmbedding R m) ≤ B.leviSubgroup R :=
  glCentralizer_le_leviSubgroup B m (pairwise_isCoprime_charpoly_of_isRegularSemisimple B m hm)

end RegularCentralizer

section WeightedOrbit

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {N : ℕ}

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- The orbit of `γ` under conjugation is the range of `x ↦ x⁻¹ γ x`. -/
theorem range_conj_eq_orbit {G : Type*} [Group G] (γ : G) :
    Set.range (fun x : G => twistedConj (MonoidHom.id G) x γ) =
      MulAction.orbit (ConjAct G) γ := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨ConjAct.toConjAct x⁻¹, ?_⟩
    change ConjAct.toConjAct x⁻¹ • γ = x⁻¹ * γ * MonoidHom.id G x
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv, MonoidHom.id_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨(ConjAct.ofConjAct c)⁻¹, ?_⟩
    change ((ConjAct.ofConjAct c)⁻¹)⁻¹ * γ * MonoidHom.id G (ConjAct.ofConjAct c)⁻¹ = c • γ
    rw [ConjAct.smul_def, inv_inv, MonoidHom.id_apply]

/-- At a regular semisimple element, the weighted orbit function of a continuous compactly
supported function is continuous and compactly supported. -/
theorem continuous_hasCompactSupport_weightedOrbitFunction
    (ω : GeneralLinear N E →* Circle) (hωc : Continuous ω) (γ : GeneralLinear N E)
    (hγ : IsRegularSemisimple γ)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GeneralLinear N E)) γ, ω c = 1)
    (f : GeneralLinear N E → ℂ) (hf : Continuous f) (hf₀ : HasCompactSupport f) :
    Continuous (weightedOrbitFunction ω γ hω f) ∧
      HasCompactSupport (weightedOrbitFunction ω γ hω f) := by
  let H := twistedCentralizer (MonoidHom.id (GeneralLinear N E)) γ
  have hClosed : IsClosed (Set.range fun x : GeneralLinear N E =>
      twistedConj (MonoidHom.id (GeneralLinear N E)) x γ) := by
    rw [range_conj_eq_orbit]
    exact isClosed_regularSemisimpleOrbit γ hγ
  have hj := isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id (GeneralLinear N E))
    continuous_id γ hClosed
  have hEq : twistedOrbitFunction (MonoidHom.id (GeneralLinear N E)) γ f =
      f ∘ twistedOrbitFunction (MonoidHom.id (GeneralLinear N E)) γ id := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  have hcs : HasCompactSupport (twistedOrbitFunction (MonoidHom.id (GeneralLinear N E)) γ f) := by
    rw [hEq]
    exact hf₀.comp_isClosedEmbedding hj
  refine ⟨?_, hcs.mono ?_⟩
  · apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    change Continuous fun x : GeneralLinear N E => (ω x : ℂ) * f (x⁻¹ * γ * x)
    exact (continuous_subtype_val.comp hωc).mul
      (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  · intro q hq
    induction q using Quotient.inductionOn with
    | h g =>
      change (ω g : ℂ) * f (g⁻¹ * γ * g) ≠ 0 at hq
      exact right_ne_zero_of_mul hq

end WeightedOrbit

section Descent

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

local notation "G" => GeneralLinear n E
local notation "M" => B.Levi E
local notation "U" => B.unipotentSubgroup E
local notation "K" => integralGL E n

variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

set_option maxHeartbeats 1000000 in
/-- **Descent of `κ`-weighted orbital integrals.** Let `d` be a point of the block Levi `M`
whose image in `G = GL_n(E)` is regular semisimple with centralizer in `M`, such that `κ ∘ det`
is trivial on the centralizers. Suppose the commutator map `u ↦ x⁻¹ u⁻¹ x u` of the radical
multiplies its Haar measure by `c · δ_P(x)^{1/2}` at every conjugate `x = a⁻¹ d a` of `d` in `M`.
Then for compatible quotient measures formed from Haar measures on the two centralizers that
correspond under `leviCentralizerEquiv`,
`Λ^G_κ(φ, d) = μG(K) · c · Λ^M_κ(φ^κ_P, d)`, where `φ^κ_P = kappaParabolicConstantTerm`. -/
theorem weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward
    [MeasurableSpace M] [BorelSpace M]
    (κ : Eˣ →* Circle) (hκ : Continuous κ) (d : M)
    (hd : IsRegularSemisimple (B.leviEmbedding E d))
    (hC : glCentralizer (B.leviEmbedding E d) ≤ B.leviSubgroup E)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (B.leviEmbedding E d),
      (κ.comp determinant) c = 1)
    (hωM : ∀ c ∈ twistedCentralizer (MonoidHom.id M) d, leviKappaCharacter κ B c = 1)
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure (glCentralizer (B.leviEmbedding E d)))
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (νG : Measure (LeftQuotient (glCentralizer (B.leviEmbedding E d))))
    (hνG : IsCompatible _ μG μH νG)
    (μA : Measure (twistedCentralizer (MonoidHom.id M) d)) [μA.IsHaarMeasure]
    [μA.IsMulRightInvariant] (hmap : μA.map (leviCentralizerEquiv B d hC) = μH)
    (νM : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id M) d)))
    (hνM : IsCompatible _ (orbitalDescentLeviHaar E B) μA νM)
    (c : ℝ≥0)
    (hpush : ∀ a : M, let x := a⁻¹ * d * a
      (orbitalDescentRadicalHaar (E := E) B).map (twistedRadicalFibre (1 : E ≃ₐ[E] E) B x) =
        (c * NNReal.sqrt ((LocalFieldData.ofInstances E).leviModulus B x : ℝ≥0)) •
          orbitalDescentRadicalHaar (E := E) B)
    (φ : SchwartzBruhat G) :
    weightedOrbitalIntegral (κ.comp determinant) (B.leviEmbedding E d) hω νG ⇑φ =
      (μG.real K : ℂ) * (c : ℂ) *
        weightedOrbitalIntegral (leviKappaCharacter κ B) d hωM νM
          ⇑(kappaParabolicConstantTerm E B κ hκ φ) := by
  let H := glCentralizer (B.leviEmbedding E d)
  let A := twistedCentralizer (MonoidHom.id M) d
  let e := leviCentralizerEquiv B d hC
  let : νG.Regular := hνG.regular
  let : νM.Regular := hνM.regular
  have hH : IsClosed (H : Set G) :=
    isClosed_twistedCentralizer (MonoidHom.id G) continuous_id _
  have hA : IsClosed (A : Set M) :=
    isClosed_twistedCentralizer (MonoidHom.id M) continuous_id d
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let μU := orbitalDescentRadicalHaar (E := E) B
  let μK := standardCompactHaar E n
  let μUK := μU.prod μK
  let μ := νM.prod μUK
  let t (p : U × K) : G := (p.1 : G) * (p.2 : G)
  have he (a : A) : (e a).val = B.leviEmbedding E a.val := rfl
  let qmap := quotientProductMap A H (B.leviEmbeddingContinuous E) t
    (fun a => he a ▸ (e a).property)
  have hqc : Continuous qmap :=
    continuous_quotientProductMap A H (B.leviEmbeddingContinuous E) t
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)) _
  have hν : νG = (μG K).toNNReal • μ.map qmap :=
    quotientMeasure_eq_smul_iwasawa B A H hA hH e he μG (orbitalDescentLeviHaar E B)
      μU μK (orbitalDescentLeviHaar_integral E B) (orbitalDescentRadicalHaar_integral B)
      μA μH hmap νM νG hνM hνG
  have hωc : Continuous (κ.comp determinant : G →* Circle) :=
    hκ.comp (Matrix.GeneralLinearGroup.continuous_det (n := Fin n) (R := E))
  let f := weightedOrbitFunction (κ.comp determinant) (B.leviEmbedding E d) hω ⇑φ
  obtain ⟨hfc, hf₀⟩ := continuous_hasCompactSupport_weightedOrbitFunction
    (κ.comp determinant) hωc (B.leviEmbedding E d) hd hω ⇑φ φ.continuous φ.hasCompactSupport
  have hf : Integrable f νG := hfc.integrable_of_hasCompactSupport hf₀
  have hK₀ : μG K ≠ 0 := (isOpen_integralGL (E := E) n).measure_ne_zero μG
    ⟨1, (integralGL E n).one_mem⟩
  have hKtop : μG K ≠ ⊤ := (isCompact_integralGL (E := E) n).measure_lt_top.ne
  have hν' : νG = μG K • μ.map qmap := by
    rw [hν, ← coe_nnreal_smul, ENNReal.coe_toNNReal hKtop]
  rw [hν'] at hf
  have hfmap := (integrable_smul_measure hK₀ hKtop).mp hf
  let g := f ∘ qmap
  have hg : Integrable g μ := hfmap.comp_measurable hqc.measurable
  have hdetU (y : U) : determinant (y : G) = 1 :=
    B.determinant_eq_one_of_mem_unipotentSubgroup y.property
  have hslice (a : M) (y : U) (k : K) :
      g (leftQuotientMap A a, y, k) =
        (leviKappaCharacter κ B a : ℂ) * (((κ (determinant (k : G)) : Circle) : ℂ) *
          φ ((k : G)⁻¹ * B.leviEmbedding E (a⁻¹ * d * a) *
            (twistedRadicalFibre (1 : E ≃ₐ[E] E) B (a⁻¹ * d * a) y : G) * (k : G))) := by
    change ((κ.comp determinant (B.leviEmbedding E a * ((y : G) * (k : G))) : Circle) : ℂ) *
      φ ((B.leviEmbedding E a * ((y : G) * (k : G)))⁻¹ * B.leviEmbedding E d *
        (B.leviEmbedding E a * ((y : G) * (k : G)))) = _
    have hx : B.leviEmbedding E (a⁻¹ * d * a) =
        (B.leviEmbedding E a)⁻¹ * B.leviEmbedding E d * B.leviEmbedding E a := by
      rw [map_mul, map_mul, map_inv]
    rw [coe_twistedRadicalFibre, entrywiseAut_one_apply, hx]
    have hw : ((κ.comp determinant (B.leviEmbedding E a * ((y : G) * (k : G))) : Circle) : ℂ) =
        (leviKappaCharacter κ B a : ℂ) * ((κ (determinant (k : G)) : Circle) : ℂ) := by
      simp only [MonoidHom.comp_apply, map_mul, hdetU y, map_one, one_mul, Circle.coe_mul,
        leviKappaCharacter]
    rw [hw, mul_assoc]
    congr 2
    exact congrArg φ (by group)
  have hfibre (q : LeftQuotient A) (hq : Integrable (fun p => g (q, p)) μUK) :
      (∫ p, g (q, p) ∂μUK) = (c : ℂ) *
        weightedOrbitFunction (leviKappaCharacter κ B) d hωM
          ⇑(kappaParabolicConstantTerm E B κ hκ φ) q := by
    induction q using Quotient.inductionOn with
    | h a =>
      let x := a⁻¹ * d * a
      let I (y : U) := ∫ k : K, ((κ (determinant (k : G)) : Circle) : ℂ) *
        φ ((k : G)⁻¹ * B.leviEmbedding E x * (y : G) * (k : G)) ∂μK
      have hI : StronglyMeasurable I := by
        apply StronglyMeasurable.integral_prod_right
        have hdet : Continuous (fun p : U × K => determinant (p.2 : G)) :=
          (Matrix.GeneralLinearGroup.continuous_det (n := Fin n) (R := E)).comp
            (continuous_subtype_val.comp continuous_snd)
        have hcont : Continuous (fun p : U × K => ((κ (determinant (p.2 : G)) : Circle) : ℂ) *
            φ ((p.2 : G)⁻¹ * B.leviEmbedding E x * (p.1 : G) * (p.2 : G))) :=
          (continuous_subtype_val.comp (hκ.comp hdet)).mul (φ.continuous.comp
            ((((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const).mul
              (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp continuous_snd)))
        exact hcont.stronglyMeasurable
      have hterm := kappaParabolicConstantTerm_apply_unipotentSubgroup B κ hκ μU
        (orbitalDescentRadicalHaar_integral B) μK φ x
      calc
        (∫ p, g (Quotient.mk _ a, p) ∂μUK) =
            (leviKappaCharacter κ B a : ℂ) *
              ∫ y, I (twistedRadicalFibre (1 : E ≃ₐ[E] E) B x y) ∂μU := by
          rw [integral_prod _ hq, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          change ∫ k, g (leftQuotientMap A a, y, k) ∂μK =
            (leviKappaCharacter κ B a : ℂ) * I (twistedRadicalFibre (1 : E ≃ₐ[E] E) B x y)
          simp only [hslice a y, I]
          exact integral_const_mul _ _
        _ = (leviKappaCharacter κ B a : ℂ) *
            ∫ y, I y ∂(μU.map (twistedRadicalFibre (1 : E ≃ₐ[E] E) B x)) := by
          rw [integral_map (continuous_twistedRadicalFibre (1 : E ≃ₐ[E] E) B x).measurable.aemeasurable
            hI.aestronglyMeasurable]
        _ = (c : ℂ) * weightedOrbitFunction (leviKappaCharacter κ B) d hωM
              ⇑(kappaParabolicConstantTerm E B κ hκ φ) (Quotient.mk _ a) := by
          rw [hpush a, ← coe_nnreal_smul, integral_smul_measure, weightedOrbitFunction_mk]
          change _ = (c : ℂ) * ((leviKappaCharacter κ B a : ℂ) *
            kappaParabolicConstantTerm E B κ hκ φ x)
          rw [hterm, LocalFieldData.leviHalfModulus_apply, ENNReal.coe_toReal, Complex.real_smul]
          have hI' : ∫ y, I y ∂μU = ∫ y, ∫ k, φ ((k : G)⁻¹ * B.leviEmbedding E x *
              (y : G) * (k : G)) * ((κ (determinant (k : G)) : Circle) : ℂ) ∂μK ∂μU := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
            exact mul_comm _ _
          rw [hI']
          push_cast
          ring
  change (∫ q, f q ∂νG) = _
  rw [hν', integral_smul_measure, integral_map hqc.measurable.aemeasurable hfc.aestronglyMeasurable]
  change (μG K).toReal • (∫ p, g p ∂μ) = _
  rw [integral_prod _ hg,
    integral_congr_ae (hg.prod_right_ae.mono fun q hq => hfibre q hq), integral_const_mul,
    Complex.real_smul, ← mul_assoc]
  rfl

end Descent

end Langlands.BaseChange
