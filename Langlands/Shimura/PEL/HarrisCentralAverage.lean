import Langlands.Shimura.PEL.HarrisKottwitzRealInputs
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisKottwitzCentreNormalization
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Analysis.CompactLinearParameterIntegralProof
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Averaging a Harris test function over the compact centre

For a compact subgroup `K` of the centre of the real points of a similitude group, a
continuous character `ψ : K → ℂˣ` and a finite measure `ν` on `K`, the average
`g ↦ ∫_K ψ(z)⁻¹ f(z g) dν(z)` of a smooth function `f` is smooth. For the Harris group and
the compact centre `Z₁ = Z(ℝ) ∩ G₁`, averaging a test function against the inverse of a
continuous central character `χ` with the probability Haar measure gives a test function that
is covariant by `χ` under the whole real centre and has the same integrated operator on every
representation with central character `χ⁻¹`. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set
open scoped TensorProduct Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

section General

variable {A : Type*} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  (K : Subgroup (σ.Points ℝ)) [MeasurableSpace K]

/-- The average `g ↦ ∫_K ψ(z)⁻¹ f(z g) dν(z)` over a subgroup `K`. -/
def centralAverage (ν : Measure K) (ψ : K →* ℂˣ) (f : σ.Points ℝ → ℂ) (g : σ.Points ℝ) : ℂ :=
  ∫ z : K, (((ψ z)⁻¹ : ℂˣ) : ℂ) * f ((z : σ.Points ℝ) * g) ∂ν

variable {K}

omit [MeasurableSpace K] in
private theorem mul_comm_of_le_center (hK : K ≤ Subgroup.center (σ.Points ℝ)) (z : K)
    (g : σ.Points ℝ) : (z : σ.Points ℝ) * g = g * z :=
  ((Subgroup.mem_center_iff.mp (hK z.2)) g).symm

/-- Averaging commutes with a central translation along which `f` is covariant. -/
theorem centralAverage_mul_of_mem_center (hK : K ≤ Subgroup.center (σ.Points ℝ))
    (ν : Measure K) (ψ : K →* ℂˣ) {f : σ.Points ℝ → ℂ} {s : σ.Points ℝ} {a : ℂ}
    (hf : ∀ g, f (s * g) = a * f g) (g : σ.Points ℝ) :
    centralAverage K ν ψ f (s * g) = a * centralAverage K ν ψ f g := by
  unfold centralAverage
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [← mul_assoc, mul_comm_of_le_center hK z s, mul_assoc, hf]
  ring

/-- A left-invariant average is covariant by `ψ` under `K`. -/
theorem centralAverage_mul_self (hK : K ≤ Subgroup.center (σ.Points ℝ))
    [TopologicalSpace K] [IsTopologicalGroup K] [BorelSpace K]
    (ν : Measure K) [IsMulLeftInvariant ν] (ψ : K →* ℂˣ) (f : σ.Points ℝ → ℂ)
    (z₁ : K) (g : σ.Points ℝ) :
    centralAverage K ν ψ f ((z₁ : σ.Points ℝ) * g) =
      (ψ z₁ : ℂ) * centralAverage K ν ψ f g := by
  unfold centralAverage
  let H : K → ℂ := fun y => (((ψ y)⁻¹ : ℂˣ) : ℂ) * f ((y : σ.Points ℝ) * g)
  have hH : ∀ z : K, (((ψ z)⁻¹ : ℂˣ) : ℂ) * f ((z : σ.Points ℝ) * ((z₁ : σ.Points ℝ) * g)) =
      (ψ z₁ : ℂ) * H (z₁ * z) := by
    intro z
    have hc : (z : σ.Points ℝ) * (z₁ : σ.Points ℝ) = (z₁ : σ.Points ℝ) * z :=
      mul_comm_of_le_center hK z z₁
    simp only [H, Subgroup.coe_mul, map_mul, mul_inv_rev, Units.val_mul]
    rw [← mul_assoc (z : σ.Points ℝ), hc]
    have hu : (ψ z₁ : ℂ) * (((ψ z₁)⁻¹ : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (((ψ z)⁻¹ : ℂˣ) : ℂ) * f ((z₁ : σ.Points ℝ) * z * g)
        = ((ψ z₁ : ℂ) * (((ψ z₁)⁻¹ : ℂˣ) : ℂ)) *
            ((((ψ z)⁻¹ : ℂˣ) : ℂ) * f ((z₁ : σ.Points ℝ) * z * g)) := by rw [hu, one_mul]
      _ = _ := by ring
  simp_rw [hH]
  rw [integral_const_mul, integral_mul_left_eq_self H z₁]

omit [MeasurableSpace K] in
/-- The algebra coordinate is continuous for the topology on the real points. -/
private theorem continuous_realElement' :
    letI : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _
    Continuous fun g : σ.Points ℝ => g.realElement := by
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _
  exact Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)

variable [Module.Finite ℚ A]

/-- **Smoothness of central averages.** For a compact subgroup `K` of the centre, a finite
measure `ν` on `K` and a continuous weight `w`, the function `g ↦ ∫_K w(z) f(z g) dν(z)` is
smooth when `f` is. The proof covers `K` by finitely many open sets on which the local models
of `f` at the points `g₀ z` stay valid near `g₀`, splits `w` by a subordinate partition of
unity, and differentiates each piece under the integral sign. -/
theorem isSmoothReal_centralIntegral (hK : K ≤ Subgroup.center (σ.Points ℝ))
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [BorelSpace K]
    (hKtop : Continuous fun z : K => (z : σ.Points ℝ))
    (ν : Measure K) [IsFiniteMeasure ν] {w : K → ℂ} (hw : Continuous w)
    {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothReal f) :
    σ.IsSmoothReal fun g => ∫ z : K, w z * f ((z : σ.Points ℝ) * g) ∂ν := by
  intro d c g₀
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _
  have : IsTopologicalRing (ℝ ⊗[ℚ] A) := IsModuleTopology.isTopologicalRing ℝ _
  have hre : Continuous fun z : K => (z : σ.Points ℝ).realElement :=
    continuous_realElement'.comp hKtop
  have hc : Continuous c := IsModuleTopology.continuous_of_linearMap c.toLinearMap
  let R : K → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun z =>
    AlgebraInvolution.coordinateRightMul c (z : σ.Points ℝ).realElement
  have hRapply (z : K) (y : Fin d → ℝ) :
      R z y = c (c.symm y * (z : σ.Points ℝ).realElement) := rfl
  have hR : Continuous R := by
    refine continuous_clm_apply.mpr fun y => ?_
    simp only [hRapply]
    exact hc.comp (continuous_const.mul hre)
  have hRcoord (z : K) (g : σ.Points ℝ) :
      R z (c g.realElement) = c (g * (z : σ.Points ℝ)).realElement := by
    rw [hRapply, LinearEquiv.symm_apply_apply, AlgebraInvolution.Points.realElement_mul]
  -- local models of `f` at the points `g₀ z`
  have hloc := fun z : K => hf d c (g₀ * z)
  choose Ω F hΩ hmem hF hfF using hloc
  have hjoint : Continuous fun p : K × (Fin d → ℝ) => R p.1 p.2 :=
    (hR.comp continuous_fst).clm_apply continuous_snd
  have htube (z : K) : ∃ U : Set K, ∃ V : Set (Fin d → ℝ), IsOpen U ∧ IsOpen V ∧ z ∈ U ∧
      c g₀.realElement ∈ V ∧ U ×ˢ V ⊆ (fun p : K × (Fin d → ℝ) => R p.1 p.2) ⁻¹' Ω z := by
    refine isOpen_prod_iff.mp ((hΩ z).preimage hjoint) z (c g₀.realElement) ?_
    change R z (c g₀.realElement) ∈ Ω z
    rw [hRcoord]
    exact hmem z
  choose U V hU hV hzU hgV hUV using htube
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun z _ => mem_iUnion.mpr ⟨z, hzU z⟩)
  have hcover : (univ : Set K) ⊆ ⋃ i : t, U i := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ : ∃ i ∈ t, z ∈ U i := by simpa using ht hz
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t => U i) (fun i => hU i) hcover
  let V₀ : Set (Fin d → ℝ) := ⋂ i ∈ t, V i
  have hV₀ : IsOpen V₀ := isOpen_biInter_finset fun i _ => hV i
  have hgV₀ : c g₀.realElement ∈ V₀ := mem_iInter₂.mpr fun i _ => hgV i
  have hV₀V (i : t) : V₀ ⊆ V i := biInter_subset_of_mem i.2
  -- the good region of each piece
  have hgood (i : t) (z : K) (hz : z ∈ tsupport (ψ i)) (y : Fin d → ℝ) (hy : y ∈ V₀) :
      R z y ∈ Ω i := by
    have hp : (z, y) ∈ U i ×ˢ V i := ⟨hψ i hz, hV₀V i hy⟩
    exact hUV i hp
  let weight (i : t) : K → ℂ := fun z => ((ψ i z : ℝ) : ℂ) * w z
  have hweight (i : t) : Continuous (weight i) :=
    (Complex.continuous_ofReal.comp (ψ i).continuous).mul hw
  refine ⟨V₀, fun y => ∑ i : t, ∫ z in tsupport (ψ i), weight i z * F i (R z y) ∂ν, hV₀, hgV₀,
    ?_, ?_⟩
  · refine ContDiffOn.sum fun i _ => ?_
    exact (Langlands.Analysis.compactLinearParameterIntegral K (Fin d → ℝ) (Fin d → ℝ) ν
      (tsupport (ψ i)) (isClosed_tsupport _).isCompact V₀ hV₀ (Ω i) (hΩ i) (weight i)
      (hweight i) R hR (F i) (hF i) (hgood i)).1
  · intro g hg
    have hsum (z : K) : ∑ i : t, ((ψ i z : ℝ) : ℂ) = 1 := by
      have h1 := ψ.sum_eq_one (mem_univ z)
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
    have hfc : Continuous f := continuous_of_isSmoothReal σ hf
    have hfg : Continuous fun z : K => f ((z : σ.Points ℝ) * g) :=
      hfc.comp (hKtop.mul (continuous_const : Continuous fun _ : K => g))
    have hint (i : t) : Integrable (fun z : K => ((ψ i z : ℝ) : ℂ) *
        (w z * f ((z : σ.Points ℝ) * g))) ν := by
      have hcont : Continuous fun z : K => ((ψ i z : ℝ) : ℂ) *
          (w z * f ((z : σ.Points ℝ) * g)) :=
        (Complex.continuous_ofReal.comp (ψ i).continuous).mul (hw.mul hfg)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ z : K, w z * f ((z : σ.Points ℝ) * g) ∂ν
        = ∫ z : K, ∑ i : t, ((ψ i z : ℝ) : ℂ) * (w z * f ((z : σ.Points ℝ) * g)) ∂ν := by
          congr 1
          funext z
          rw [← Finset.sum_mul, hsum, one_mul]
      _ = ∑ i : t, ∫ z : K, ((ψ i z : ℝ) : ℂ) * (w z * f ((z : σ.Points ℝ) * g)) ∂ν :=
          integral_finsetSum _ fun i _ => hint i
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport (ψ i))
            (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz]; simp)]
          refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun z hz => ?_
          have hgz : c (g * (z : σ.Points ℝ)).realElement ∈ Ω i := by
            rw [← hRcoord]
            exact hgood i z hz _ hg
          simp only [weight]
          rw [mul_comm_of_le_center hK z g, hfF i _ hgz, ← hRcoord]
          ring

/-- The average of a function compactly supported on the norm-one group over a compact
subgroup of the norm-one group is again compactly supported there. -/
theorem hasCompactSupport_centralAverage_normOne (hKn : K ≤ normOne σ) [TopologicalSpace K] [CompactSpace K]
    (hKtop : Continuous fun z : K => (z : σ.Points ℝ)) (ν : Measure K) (ψ : K →* ℂˣ)
    {f : σ.Points ℝ → ℂ} (hf : HasCompactSupport fun g : normOne σ => f g) :
    HasCompactSupport fun g : normOne σ => centralAverage K ν ψ f g := by
  have : T2Space (normOne σ) := t2Space_normOne σ
  let ι : K → normOne σ := fun z => ⟨z, hKn z.2⟩
  have hι : Continuous ι := hKtop.subtype_mk _
  let M : Set (normOne σ) :=
    (fun q : normOne σ × K => (ι q.2)⁻¹ * q.1) '' (tsupport (fun g : normOne σ => f g) ×ˢ univ)
  have hM : IsCompact M :=
    (hf.prod isCompact_univ).image ((hι.comp continuous_snd).inv.mul continuous_fst)
  refine HasCompactSupport.intro hM fun g hg => ?_
  by_contra hne
  apply hg
  obtain ⟨z, hz⟩ : ∃ z : K, f ((z : σ.Points ℝ) * g) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    simp [centralAverage, hall]
  refine ⟨(ι z * g, z), ⟨subset_tsupport _ ?_, mem_univ _⟩, ?_⟩
  · exact hz
  · simp

end General

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "Z₁" => ↥(Subgroup.center G ⊓ normOne σ)

/-- The inclusion of the compact centre `Z₁` in the full real centre. -/
abbrev centreNormOneToCentre : Z₁ →* Subgroup.center G := Subgroup.inclusion inf_le_left

/-- The inclusion of the compact centre `Z₁` in the norm-one group. -/
abbrev centreNormOneToNormOne : Z₁ →* G₁ := Subgroup.inclusion inf_le_right

local notation "Zs" => (Subgroup.center G ⊓ normOne σ : Subgroup G)

variable {D C} in
/-- **Integrated operators of the average.** On a representation with central character
`χ⁻¹`, averaging over `Z₁` against `χ⁻¹` with a probability measure does not change the
integrated action: the integrand of the average at `g` is the `ν`-average of the integrand of
`f` at the translates `z g`, and left invariance of `μ` removes the translation. -/
theorem integral_centralAverage_smul_action [MeasurableSpace Z₁] [BorelSpace Z₁]
    (ν : Measure Z₁) [IsProbabilityMeasure ν] {χ : Subgroup.center G →* ℂˣ}
    (f : TestFunction σ χ) (μ : Measure G₁) [IsMulLeftInvariant μ]
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹) (x : P.Space) :
    ∫ g : G₁, centralAverage Zs ν (χ.comp (centreNormOneToCentre D)) f.toFun g •
        P.action g x ∂μ =
      ∫ g : G₁, f.toFun g • P.action g x ∂μ := by
  have : Module.Finite ℚ A := D.finite_rat
  have : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  have : T2Space G₁ := t2Space_normOne σ
  have : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let ι : Z₁ →* G₁ := centreNormOneToNormOne D
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let Φ : G₁ → P.Space := fun g => f.toFun g • P.action g x
  have hfc : Continuous f.toFun := continuous_of_isSmoothReal σ f.smooth
  have hΦc : Continuous Φ := (hfc.comp continuous_subtype_val).smul
    (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  have hΦs : HasCompactSupport Φ := f.compact.smul_right
  have hpt (g : G₁) :
      centralAverage Zs ν (χ.comp (centreNormOneToCentre D)) f.toFun g • P.action g x =
        ∫ z : Z₁, Φ (ι z * g) ∂ν := by
    unfold centralAverage
    rw [← integral_smul_const]
    congr 1
    funext z
    have hz : P.action (z : G) (P.action g x) =
        (((χ⁻¹) (centreNormOneToCentre D z) : ℂˣ) : ℂ) • P.action g x := by
      have h := hP (centreNormOneToCentre D z) (P.action g x)
      exact h
    change _ = f.toFun ((z : G) * g) • P.action ((z : G) * g) x
    rw [map_mul, mul_apply_eq_comp, hz, smul_smul]
    congr 1
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply]
    ring
  have hint : Integrable (Function.uncurry fun (g : G₁) (z : Z₁) => Φ (ι z * g)) (μ.prod ν) := by
    have hc : Continuous (Function.uncurry fun (g : G₁) (z : Z₁) => Φ (ι z * g)) :=
      hΦc.comp ((hι.comp continuous_snd).mul continuous_fst)
    refine hc.integrable_of_hasCompactSupport ?_
    let M : Set (G₁ × Z₁) :=
      (fun q : G₁ × Z₁ => ((ι q.2)⁻¹ * q.1, q.2)) '' (tsupport Φ ×ˢ univ)
    have hM : IsCompact M := (hΦs.prod isCompact_univ).image
      (((hι.comp continuous_snd).inv.mul continuous_fst).prodMk continuous_snd)
    refine HasCompactSupport.intro hM fun p hp => ?_
    by_contra hne
    apply hp
    refine ⟨(ι p.2 * p.1, p.2), ⟨subset_tsupport _ hne, mem_univ _⟩, ?_⟩
    simp
  calc ∫ g : G₁, centralAverage Zs ν (χ.comp (centreNormOneToCentre D)) f.toFun g •
          P.action g x ∂μ
      = ∫ g : G₁, ∫ z : Z₁, Φ (ι z * g) ∂ν ∂μ := by simp_rw [hpt]
    _ = ∫ z : Z₁, ∫ g : G₁, Φ (ι z * g) ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ z : Z₁, ∫ g : G₁, Φ g ∂μ ∂ν := by
        congr 1
        funext z
        exact integral_mul_left_eq_self Φ (ι z)
    _ = ∫ g : G₁, f.toFun g • P.action g x ∂μ := by simp [Φ]

/-- **Central averaging of Harris test functions.** For a continuous central character `χ`,
every test function has a test function covariant by `χ` under the whole real centre with the
same traces on every representation with central character `χ⁻¹`, against every Haar
measure on `G₁`. It is the average of `f` over the compact centre `Z₁` against `χ⁻¹` with
the probability Haar measure. -/
theorem exists_centrallyCovariant_average {χ : Subgroup.center G →* ℂˣ} (hχ : Continuous χ)
    (f : TestFunction σ χ) :
    ∃ f' : TestFunction σ χ, IsCentrallyCovariant D f' ∧
      ∀ μ : Measure G₁, IsHaarMeasure μ → ∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → ∀ c : ℂ,
          (P.HasTrace μ f'.toFun c ↔ P.HasTrace μ f.toFun c) := by
  have : Module.Finite ℚ A := D.finite_rat
  have : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let : MeasurableSpace Z₁ := borel Z₁
  have : BorelSpace Z₁ := ⟨rfl⟩
  have : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let ν : Measure Z₁ := haarMeasure ⊤
  have : IsHaarMeasure ν := isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Z₁))
    rw [TopologicalSpace.PositiveCompacts.coe_top] at h
    exact h
  let ψ : Z₁ →* ℂˣ := χ.comp (centreNormOneToCentre D)
  have hψ : Continuous ψ := hχ.comp (continuous_subtype_val.subtype_mk _)
  have hKtop : Continuous fun z : Z₁ => (z : G) := continuous_subtype_val
  let avg : G → ℂ := centralAverage Zs ν ψ f.toFun
  have hsmooth : AlgebraInvolution.IsSmoothReal σ avg :=
    isSmoothReal_centralIntegral inf_le_left hKtop ν
      (Units.continuous_val.comp hψ.inv) f.smooth
  have hcompact : HasCompactSupport fun g : G₁ => avg g :=
    hasCompactSupport_centralAverage_normOne inf_le_right hKtop ν ψ f.compact
  have hequiv (r : positiveRealScalars) (g : G) :
      avg (scalarPoint σ r.1 * g) = (χ (scalarCentral σ r.1) : ℂ) * avg g :=
    centralAverage_mul_of_mem_center inf_le_left ν ψ (f.equivariant r) g
  let f' : TestFunction σ χ := ⟨avg, hsmooth, hcompact, hequiv⟩
  refine ⟨f', ?_, ?_⟩
  · intro z' g
    let s := scale σ (z' : G)
    have hs : (scalarPoint σ s)⁻¹ * (z' : G) ∈ Subgroup.center G :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (scalarCentral σ s).2) z'.2
    let z₁ : Z₁ := ⟨(normalized σ (z' : G) : G), Subgroup.mem_inf.mpr ⟨hs, (normalized σ (z' : G)).2⟩⟩
    have hz' : (z' : G) = scalarPoint σ s * (z₁ : G) := (scalarPoint_mul_normalized σ (z' : G)).symm
    have hχz' : χ z' = χ (scalarCentral σ s) * ψ z₁ := by
      change χ z' = χ (scalarCentral σ s) * χ (centreNormOneToCentre D z₁)
      rw [← map_mul]
      congr 1
      exact Subtype.ext hz'
    change avg ((z' : G) * g) = (χ z' : ℂ) * avg g
    have hself : avg ((z₁ : G) * g) = (ψ z₁ : ℂ) * avg g :=
      centralAverage_mul_self inf_le_left ν ψ f.toFun z₁ g
    rw [hz', mul_assoc, hequiv ⟨s, scale_mem_positiveRealScalars σ _⟩, hself, hχz',
      Units.val_mul, mul_assoc]
  · intro μ hμ P hP c
    rw [hasTrace_iff_integratedTestFunction, hasTrace_iff_integratedTestFunction]
    have : SigmaCompactSpace G₁ := by
      have : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
      have : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
      infer_instance
    have heq : P.integratedTestFunction μ f' = P.integratedTestFunction μ f :=
      ContinuousLinearMap.ext fun x =>
        integral_centralAverage_smul_action ν f μ P hP x
    rw [heq]

end Langlands.Shimura.KottwitzReal
