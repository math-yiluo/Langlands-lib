import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalNonvanishingStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanConvergence
import Langlands.Representation.RealReductive.InductionAveragedSection
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalCell

/-!
# Nonvanishing of continued Jacquet functionals for cuspidal inducing data

For a smooth vector `v` with `ω(v) ≠ 0` and a bump function `φ` concentrated near the long
representative, the average `F(g) = ∫_S φ(g s) (σ ⊗ e^{ν+ρ})(s) v ds` over the inducing subgroup
is a smooth section whose Jacquet integrand is continuous, compactly supported, and has
integral with nonzero real part after multiplication by `conj ω(v)`. Analytic continuation
along a line to the convergence chamber transfers this to the continued functional.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup MeasureTheory Filter Set
open scoped _root_.Topology ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

/-- The real part of `w (∫ β • f) z` is the integral of `β · Re(w f z)`. -/
theorem re_mul_integral_smul_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {β : X → ℝ}
    {f : X → ℂ} (hi : Integrable (fun x => β x • f x) μ) (w z : ℂ) :
    (w * ((∫ x, β x • f x ∂μ) * z)).re = ∫ x, β x * (w * (f x * z)).re ∂μ := by
  have e : w * ((∫ x, β x • f x ∂μ) * z) = ∫ x, w * (β x • f x * z) ∂μ := by
    rw [integral_const_mul, integral_mul_const]
  rw [e]
  refine ((Complex.reCLM.integral_comp_comm ((hi.mul_const z).const_mul w)).symm.trans ?_)
  congr 1
  funext x
  rw [Complex.reCLM_apply, Complex.real_smul,
    show w * (↑(β x) * f x * z) = ↑(β x) * (w * (f x * z)) by ring, Complex.re_ofReal_mul]

section Cell

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {U : Subgroup G}

/-- For a Jacquet cell whose opposite group is the opposite radical, conjugation
`n ↦ k⁻¹ n⁻¹ k` by the long representative `k` identifies the cell domain with the opposite
radical. -/
theorem cellChart_mem (c : JacquetCell U) (h : c.opp = P.coverNbar (MonoidHom.id G))
    (n : c.domain) : c.long⁻¹ * (n : G)⁻¹ * c.long ∈ P.coverNbar (MonoidHom.id G) := by
  rw [← h]
  exact (c.mem_domain _).mp (inv_mem n.2)

theorem cellChart_symm_mem (c : JacquetCell U) (h : c.opp = P.coverNbar (MonoidHom.id G))
    (m : P.coverNbar (MonoidHom.id G)) : c.long * (m : G)⁻¹ * c.long⁻¹ ∈ c.domain := by
  rw [c.mem_domain, h]
  have e : c.long⁻¹ * (c.long * (m : G)⁻¹ * c.long⁻¹) * c.long = (m : G)⁻¹ := by group
  rw [e]
  exact inv_mem m.2

/-- For a Jacquet cell whose opposite group is the opposite radical, conjugation
`n ↦ k⁻¹ n⁻¹ k` by the long representative `k` identifies the cell domain with the opposite
radical. -/
def cellChart (c : JacquetCell U) (h : c.opp = P.coverNbar (MonoidHom.id G)) :
    c.domain ≃ₜ P.coverNbar (MonoidHom.id G) where
  toFun n := ⟨c.long⁻¹ * (n : G)⁻¹ * c.long, cellChart_mem c h n⟩
  invFun m := ⟨c.long * (m : G)⁻¹ * c.long⁻¹, cellChart_symm_mem c h m⟩
  left_inv n := Subtype.ext (by simp only; group)
  right_inv m := Subtype.ext (by simp only; group)
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).subtype_mk _

theorem mk_cellChart (c : JacquetCell U) (h : c.opp = P.coverNbar (MonoidHom.id G))
    (n : c.domain) (s : P.inducingSubgroup) :
    (QuotientGroup.mk (c.long⁻¹ * ((n : G)⁻¹ * c.long * s)) : G ⧸ P.inducingSubgroup) =
      P.oppositeCellMap (cellChart c h n) := by
  change _ = (QuotientGroup.mk (c.long⁻¹ * (n : G)⁻¹ * c.long) : G ⧸ P.inducingSubgroup)
  have e : (c.long⁻¹ * ((n : G)⁻¹ * c.long * s))⁻¹ * (c.long⁻¹ * (n : G)⁻¹ * c.long) =
      (s : G)⁻¹ := by group
  exact QuotientGroup.eq.mpr (e ▸ inv_mem s.2)

/-- **Neighbourhoods of the long representative in the open cell.** For an open set `W` of
pairs `(n, s)` in the cell domain times the inducing subgroup containing `(1, 1)`, some open
neighbourhood `O` of `k` contains `n⁻¹ k s` only for `(n, s) ∈ W`, and for every compact
`T ⊆ O` the elements `n` with `n⁻¹ k s ∈ T` for some `s` lie in a compact set. -/
theorem exists_cell_nhds (c : JacquetCell U) (h : c.opp = P.coverNbar (MonoidHom.id G))
    {W : Set (c.domain × P.inducingSubgroup)} (hW : IsOpen W) (h1 : (1, 1) ∈ W) :
    ∃ O : Set G, IsOpen O ∧ c.long ∈ O ∧
      (∀ (n : c.domain) (s : P.inducingSubgroup), (n : G)⁻¹ * c.long * s ∈ O → (n, s) ∈ W) ∧
      ∀ T ⊆ O, IsCompact T → ∃ C : Set c.domain, IsCompact C ∧
        ∀ (n : c.domain) (s : P.inducingSubgroup), (n : G)⁻¹ * c.long * s ∈ T → n ∈ C := by
  set k := c.long with hk
  let E : c.domain → G ⧸ P.inducingSubgroup := P.oppositeCellMap ∘ cellChart c h
  have hE : Topology.IsOpenEmbedding E :=
    P.isOpenEmbedding_oppositeCellMap.comp (cellChart c h).isOpenEmbedding
  let q : G → G ⧸ P.inducingSubgroup := fun g => QuotientGroup.mk (k⁻¹ * g)
  have hq : Continuous q := QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id)
  have hqE : ∀ (n : c.domain) (s : P.inducingSubgroup), q ((n : G)⁻¹ * k * s) = E n :=
    mk_cellChart c h
  obtain ⟨W₁, W₂, hW₁, hW₂, h1₁, h1₂, hW₁₂⟩ := isOpen_prod_iff.mp hW 1 1 h1
  obtain ⟨W₂', hW₂', rfl⟩ := isOpen_induced_iff.mp hW₂
  let f : c.domain × G → G := fun p => k⁻¹ * (p.1 : G) * p.2
  have hf : Continuous f :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_snd
  have hf1 : ((1 : c.domain), k) ∈ f ⁻¹' W₂' := by
    have e : f ((1 : c.domain), k) = ((1 : P.inducingSubgroup) : G) := by
      simp only [f, OneMemClass.coe_one, mul_one, inv_mul_cancel]
    rw [mem_preimage, e]
    exact h1₂
  obtain ⟨W₄, O₂, hW₄, hO₂, h1₄, hk₂, hW₄₂⟩ := isOpen_prod_iff.mp (hW₂'.preimage hf) 1 k hf1
  let O₁ := q ⁻¹' (E '' (W₁ ∩ W₄))
  have hO₁ : IsOpen O₁ := (hE.isOpenMap _ (hW₁.inter hW₄)).preimage hq
  have hk₁ : k ∈ O₁ := by
    refine ⟨1, ⟨h1₁, h1₄⟩, ?_⟩
    have e := hqE 1 1
    simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one] at e
    exact e.symm
  have hmem : ∀ (n : c.domain) (s : P.inducingSubgroup), (n : G)⁻¹ * k * s ∈ O₁ →
      n ∈ W₁ ∩ W₄ := by
    intro n s hns
    obtain ⟨m, hm, hmn⟩ := hns
    rw [hqE] at hmn
    exact hE.injective hmn ▸ hm
  refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, ⟨hk₁, hk₂⟩, fun n s hns => ?_, fun T hT hTc => ?_⟩
  · obtain ⟨hn₁, hn₄⟩ := hmem n s hns.1
    refine hW₁₂ ⟨hn₁, ?_⟩
    have hs := hW₄₂ (⟨hn₄, hns.2⟩ : (n, (n : G)⁻¹ * k * s) ∈ W₄ ×ˢ O₂)
    have e : f (n, (n : G)⁻¹ * k * s) = s := by simp only [f]; group
    rw [mem_preimage, e] at hs
    exact hs
  · refine ⟨E ⁻¹' (q '' T), (hE.isInducing.isCompact_preimage_iff ?_).mpr (hTc.image hq),
      fun n s hns => ⟨_, hns, hqE n s⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨m, -, hm⟩ := (hT ht).1
    exact ⟨m, hm⟩

end Cell

section Core

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} {B P : ParabolicPair R}
  {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : Module.Dual ℂ σ.Space}

/-- **Open-cell sections with nonzero Jacquet integral.** For a generic cell, a unitary `σ`
and a Whittaker functional continuous on smooth vectors, every exponent carries a smooth
section whose Jacquet integrand is continuous, compactly supported and has nonzero
integral. -/
theorem exists_integral_ne_zero (hc : GenericCell B P c χ) (hσ : σ.IsUnitary)
    (hs : SmoothWhittaker c χ σ ℓ) (ν : P.ComplexDual) :
    ∃ F : P.normalizedInductionSmooth σ ν, Continuous (integrand c χ ℓ F) ∧
      HasCompactSupport (integrand c χ ℓ F) ∧ ∫ n, integrand c χ ℓ F n ∂c.μ ≠ 0 := by
  classical
  have _ := R.secondCountableTopology
  have _ := R.t2Space
  have _ := R.locallyCompactSpace
  have _ : LocallyCompactSpace P.inducingSubgroup :=
    P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ := c.haar
  obtain ⟨v, hv, ha⟩ := hs.nonzero
  set k := c.long with hk
  let ι : G → 𝔸 := fun g => (R.toUnits g : 𝔸)
  let e : P.inducingSubgroup → ℂ := fun s => ℓ (P.inducingRep σ ν s v)
  have he : Continuous e := P.continuous_apply_inducingRep σ ν v ℓ hs.continuous hv
  have he1 : e 1 = ℓ v := by simp only [e, map_one]; rfl
  let χ' : c.domain → ℂ := fun n => (χ (Subgroup.inclusion c.le n) : ℂ)
  have hχ' : Continuous χ' := hc.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hχ0 : ∀ n, χ' n ≠ 0 := fun n => Units.ne_zero _
  have hχ1 : χ' 1 = 1 := by simp only [χ', map_one, Units.val_one]
  set w := conj (ℓ v) with hw
  let W : Set (c.domain × P.inducingSubgroup) := {p | 0 < (w * (e p.2 * (χ' p.1)⁻¹)).re}
  have hW : IsOpen W := isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_const.mul ((he.comp continuous_snd).mul
      ((hχ'.comp continuous_fst).inv₀ fun p => hχ0 p.1))))
  have h1 : ((1 : c.domain), (1 : P.inducingSubgroup)) ∈ W := by
    change 0 < (w * (e 1 * (χ' 1)⁻¹)).re
    rw [he1, hχ1, inv_one, mul_one, hw, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr ha
  obtain ⟨O, hO, hkO, hOW, hOC⟩ := exists_cell_nhds c hc.opposite hW h1
  have hι : Topology.IsEmbedding ι := Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding
  obtain ⟨V, hV, rfl⟩ := hι.isInducing.isOpen_iff.mp hO
  have hVn : V ∩ range (Units.val : 𝔸ˣ → 𝔸) ∈ 𝓝 (ι k) :=
    (hV.inter Units.isOpenEmbedding_val.isOpen_range).mem_nhds ⟨hkO, R.toUnits k, rfl⟩
  obtain ⟨φ, hφV, hφc, hφd, hφr, hφk⟩ := exists_contDiff_tsupport_subset (n := ⊤) hVn
  have hφu : tsupport φ ⊆ range (Units.val : 𝔸ˣ → 𝔸) := hφV.trans inter_subset_right
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => (hφr ⟨y, rfl⟩).1
  let T := ι ⁻¹' tsupport φ
  have hTO : T ⊆ ι ⁻¹' V := fun t ht => (hφV ht).1
  obtain ⟨C, hC, hCT⟩ := hOC T hTO (R.isCompact_preimage_coe_toUnits hφc hφu)
  let μS : Measure P.inducingSubgroup := Measure.haar
  let F : P.normalizedInductionSmooth σ ν :=
    ⟨P.averagedSection σ ν μS φ v, P.averagedSection_mem σ ν μS v hφd hφc hφu⟩
  have hF : ∀ n : c.domain, integrand c χ ℓ F n =
      (∫ s : P.inducingSubgroup, φ (ι ((n : G)⁻¹ * k) * ι (s : G)) • e s ∂μS) * (χ' n)⁻¹ := fun n =>
    congrArg (· * (χ' n)⁻¹)
      (P.apply_averagedSection σ ν μS v hσ ℓ hs.continuous hv hφd hφc hφu _)
  have hint : ∀ n : c.domain,
      Integrable (fun s : P.inducingSubgroup => φ (ι ((n : G)⁻¹ * k) * ι (s : G)) • e s) μS := fun n =>
    P.integrable_averaged μS hφd hφc hφu he _
  have hpt : ∀ (n : c.domain) (s : P.inducingSubgroup),
      0 ≤ φ (ι ((n : G)⁻¹ * k) * ι (s : G)) * (w * (e s * (χ' n)⁻¹)).re := by
    intro n s
    by_cases h0 : φ (ι ((n : G)⁻¹ * k) * ι (s : G)) = 0
    · rw [h0, zero_mul]
    · have hT : (n : G)⁻¹ * k * s ∈ T := by
        change (R.toUnits ((n : G)⁻¹ * k * s) : 𝔸) ∈ tsupport φ
        rw [ParabolicPair.toUnits_mul_coe]
        exact subset_tsupport _ h0
      exact mul_nonneg (hφ0 _) (hOW n s (hTO hT)).le
  have hre : ∀ n : c.domain, (w * integrand c χ ℓ F n).re =
      ∫ s : P.inducingSubgroup, φ (ι ((n : G)⁻¹ * k) * ι (s : G)) * (w * (e s * (χ' n)⁻¹)).re ∂μS := fun n => by
    rw [hF n]
    exact re_mul_integral_smul_mul (hint n) w _
  have hnn : ∀ n : c.domain, 0 ≤ (w * integrand c χ ℓ F n).re := fun n => by
    rw [hre]
    exact integral_nonneg (hpt n)
  have hpos1 : 0 < (w * integrand c χ ℓ F 1).re := by
    rw [hre]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) ?_ ?_
      (fun s => hpt 1 s) ?_
    · exact (P.continuous_weight hφd _).mul
        (Complex.continuous_re.comp (continuous_const.mul (he.mul continuous_const)))
    · exact (P.hasCompactSupport_weight hφc hφu _).mul_right
    · have hk1 : φ (ι (((1 : c.domain) : G)⁻¹ * k) * ι ((1 : P.inducingSubgroup) : G)) = 1 := by
        simpa only [ι, OneMemClass.coe_one, inv_one, one_mul, map_one, Units.val_one,
          mul_one] using hφk
      rw [hk1, one_mul]
      exact (h1 : 0 < (w * (e 1 * (χ' 1)⁻¹)).re).ne'
  have hcont : Continuous (integrand c χ ℓ F) := by
    have h1' : Continuous fun n : c.domain => ℓ (F.val ((n : G)⁻¹ * k)) :=
      (P.continuous_apply_averagedSection σ ν μS v hσ ℓ hs.continuous hv hφd hφc hφu).comp
        (continuous_subtype_val.inv.mul continuous_const)
    exact h1'.mul (hχ'.inv₀ hχ0)
  have hsupp : HasCompactSupport (integrand c χ ℓ F) := by
    refine HasCompactSupport.intro hC fun n hn => ?_
    by_contra hne
    have hne' : P.averagedSection σ ν μS φ v ((n : G)⁻¹ * k) ≠ 0 := fun h0 => by
      apply hne
      change ℓ (P.averagedSection σ ν μS φ v ((n : G)⁻¹ * k)) * (χ' n)⁻¹ = 0
      rw [h0, map_zero, zero_mul]
    obtain ⟨s, hs'⟩ := P.exists_of_averagedSection_ne_zero σ ν μS v hne'
    exact hn (hCT n s hs')
  have hint' : Integrable (integrand c χ ℓ F) c.μ := hcont.integrable_of_hasCompactSupport hsupp
  refine ⟨F, hcont, hsupp, fun h0 => ?_⟩
  have hcs : HasCompactSupport fun n => (w * integrand c χ ℓ F n).re :=
    (hsupp.mul_left (f := fun _ => w)).comp_left Complex.zero_re
  have hpos : 0 < ∫ n, (w * integrand c χ ℓ F n).re ∂c.μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      (Complex.continuous_re.comp (continuous_const.mul hcont)) hcs (fun n => hnn n) hpos1.ne'
  have e' : (w * ∫ n, integrand c χ ℓ F n ∂c.μ).re = ∫ n, (w * integrand c χ ℓ F n).re ∂c.μ := by
    rw [← integral_const_mul]
    exact (Complex.reCLM.integral_comp_comm (hint'.const_mul w)).symm
  rw [← e', h0, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end Core

/-- **Wallach II §15.4.2.** For a cuspidal parabolic pair and a generic irreducible unitary
discrete series of the zero Levi, a family of Whittaker functionals continuing the Jacquet
integrals is nonzero at every exponent. -/
theorem cuspidalJacquetNonvanishing : CuspidalJacquetNonvanishing.{u, v, b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ℓ Ω hc _ hσ _ hs h x hx
  obtain ⟨p, A, hp0, ⟨x', d, rfl⟩, hA⟩ := h.through x
  subst hp0
  obtain ⟨F, hFc, hFs, hF⟩ := exists_integral_ne_zero hc hσ hs (x' + (0 : ℂ) • d)
  let f : ∀ z : ℂ, P.normalizedInductionSmooth σ (x' + z • d) := fun z =>
    flatTransport σ (x' + (0 : ℂ) • d) (x' + z • d) F
  have hf : Flat σ (fun z => x' + z • d) f := fun z k hk =>
    (flatTransport_compact σ _ _ F ⟨k, hk⟩).trans (flatTransport_compact σ _ _ F ⟨k, hk⟩).symm
  have hf0 : f 0 = F := flatTransport_self σ _ F
  have _ := c.haar
  have hint : ∀ z, Integrable (integrand c χ ℓ (f z)) c.μ := by
    intro z
    have e : integrand c χ ℓ (f z) = fun n : c.domain => Complex.exp (((x' + (0 : ℂ) • d) - (x' + z • d))
        (P.iwasawaHeight ((n : G)⁻¹ * c.long))) * integrand c χ ℓ F n := by
      funext n
      simp only [integrand, f, flatTransport_apply, map_smul, smul_eq_mul, mul_assoc]
    rw [e]
    refine Continuous.integrable_of_hasCompactSupport ?_ hFs.mul_left
    exact (Complex.continuous_exp.comp
      ((((x' + (0 : ℂ) • d) - (x' + z • d) : P.ComplexDual) :
        P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional.comp
        (P.continuous_iwasawaHeight.comp (continuous_subtype_val.inv.mul continuous_const)))).mul
      hFc
  have h1 := hf.analytic_jacquet (c := c) (χ := χ) (ω := ℓ) isOpen_univ fun z _ => hint z
  have h2 := hA.analytic f hf
  obtain ⟨z₀, hz₀⟩ := hA.nonempty
  have heq : (fun z => ∫ n, integrand c χ ℓ (f z) n ∂c.μ) =ᶠ[𝓝 z₀]
      fun z => (Ω (x' + z • d)).val (f z) :=
    Filter.eventually_of_mem (hA.openRegion.mem_nhds hz₀) fun z hz => (hA.integral z hz (f z)).2
  have h0 := h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (mem_univ z₀) heq
    (mem_univ 0)
  simp only [hf0] at h0
  apply hF
  rw [h0]
  simp only at hx
  rw [hx]
  rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
