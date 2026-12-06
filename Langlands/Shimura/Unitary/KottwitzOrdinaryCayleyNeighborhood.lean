import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Shimura.Unitary.KottwitzOrdinaryCentralizerTangentSpace
import Langlands.Shimura.Unitary.KottwitzCayleyBoxVolume
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The topology of small ordinary centralizer Cayley boxes -/

noncomputable section

open Filter NumberField Topology
open scoped Ring TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.TraceFormula

section Inverse

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A]
variable {σ : SecondKindInvolution E K A}
variable {S : Type*} [Field S] [Algebra ℚ S] [CharZero S]

local notation "P" S => S ⊗[ℚ] A

private def inverseCayleyT (a : P S) : P S := (a - 1) * (a + 1)⁻¹ʳ

private theorem commute_ringInverse {B : Type*} [Ring B] {a b : B}
    (h : Commute a b) (hb : IsUnit b) : Commute a b⁻¹ʳ := by
  obtain ⟨u, rfl⟩ := hb
  rw [Ring.inverse_unit]
  exact Commute.units_inv_right h

private theorem inverseCayley_of_sqrt {x g : σ.rationalInvolution.Points S}
    (hg : g ∈ twistedCentralizer (MonoidHom.id _) x) (s : S) (hs : s ≠ 0)
    (hsq : (g.1.2 : S) = s ^ 2)
    (hu : IsUnit (s⁻¹ • (g.1.1 : P S) + 1)) :
    let t := inverseCayleyT (s⁻¹ • (g.1.1 : P S))
    IsCentralizerTangent (AlgHom.id ℚ S) x (ofCayley t s) ∧ IsCayleyPoint (ofCayley t s) g := by
  let ρ := σ.rationalInvolution.baseChange S
  let c := AlgebraInvolution.scalarUnits (A := P S) (Units.mk0 s hs)
  let v : (P S)ˣ := c⁻¹ * g.1.1
  have hv : (v : P S) = s⁻¹ • (g.1.1 : P S) := by
    change ((c⁻¹ : (P S)ˣ) : P S) * (g.1.1 : P S) = _
    rw [Algebra.smul_def]
    rfl
  rw [← hv] at hu ⊢
  let a := (v : P S) + 1
  let t := inverseCayleyT (v : P S)
  have he : a⁻¹ʳ * a = 1 := Ring.inverse_mul_cancel _ hu
  have ht : t * a = (v : P S) - 1 := by
    change ((v : P S) - 1) * a⁻¹ʳ * a = _
    rw [mul_assoc, he, mul_one]
  have htv : Commute t (v : P S) := by
    have ha : Commute (v : P S) a := (Commute.refl _).add_right (Commute.one_right _)
    exact (((Commute.refl _).sub_right (Commute.one_right _)).mul_right
      (commute_ringInverse ha hu)).symm
  have hta : a * t = (v : P S) - 1 :=
    ((htv.add_right (Commute.one_right _)).eq.symm).trans ht
  have hρg := (ρ.mem_similitudes_iff_units g.1).mp g.2
  have hρc : ρ.units c = c := Units.ext (AlgebraInvolution.apply_algebraMap _ _)
  have hcc : AlgebraInvolution.scalarUnits (A := P S) g.1.2 = c * c := by
    have hh : g.1.2 = (Units.mk0 s hs) ^ 2 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,
      Units.val_mk0] using hsq)
    rw [hh, map_pow, sq]
  have hρv : ρ.units v = v⁻¹ := by
    have hrg : ρ.units g.1.1 = g.1.1⁻¹ * (c * c) := by
      rw [← hcc, ← hρg, inv_mul_cancel_left]
    change ρ.units (c⁻¹ * g.1.1) = (c⁻¹ * g.1.1)⁻¹
    rw [AlgebraInvolution.units_mul, AlgebraInvolution.units_inv, hρc, hrg]
    group
  have hρv' : ρ (v : P S) = ((v⁻¹ : (P S)ˣ) : P S) := congrArg Units.val hρv
  have hρt : ρ t = -t := by
    have hh := congrArg ρ hta
    change ρ (a * t) = ρ ((v : P S) - 1) at hh
    rw [AlgebraInvolution.apply_mul, involution_sub, AlgebraInvolution.apply_one, hρv'] at hh
    have ha : ρ a = (((v⁻¹ : (P S)ˣ) : P S) + 1) := by
      change ρ ((v : P S) + 1) = _
      rw [map_add, hρv', AlgebraInvolution.apply_one]
    rw [ha] at hh
    have hh' := congrArg (fun z : P S => z * (v : P S)) hh
    change ρ t * (((v⁻¹ : (P S)ˣ) : P S) + 1) * (v : P S) =
      (((v⁻¹ : (P S)ˣ) : P S) - 1) * (v : P S) at hh'
    rw [mul_assoc, add_mul, sub_mul, Units.inv_mul, one_mul, add_comm 1] at hh'
    have hc : ρ t * a = (-t) * a := by
      rw [neg_mul, ht, neg_sub]
      exact hh'
    calc
      ρ t = ρ t * a * a⁻¹ʳ := (Ring.mul_inverse_cancel_right a _ hu).symm
      _ = -t * a * a⁻¹ʳ := congrArg (fun z : P S => z * a⁻¹ʳ) hc
      _ = -t := Ring.mul_inverse_cancel_right a _ hu
  have hc : Commute (x.1.1 : P S) t := by
    have hvx : Commute (x.1.1 : P S) (v : P S) := by
      rw [hv]
      exact ((commute_of_mem_twistedCentralizer_id hg).symm).smul_right _
    exact (hvx.sub_right (Commute.one_right _)).mul_right
      (commute_ringInverse (hvx.add_right (Commute.one_right _)) hu)
  refine ⟨(isCentralizerTangent_id_ofCayley_iff x t s).2 ⟨hρt, hc⟩, ?_⟩
  rw [isCayleyPoint_iff, cayleyT_ofCayley, cayleyS_ofCayley]
  have htunit : IsUnit (1 - t) := by
    have h : (1 - t) * a = algebraMap S (P S) 2 := by
      rw [sub_mul, one_mul, ht, ← one_add_one_eq_two, map_add, map_one]
      change (v : P S) + 1 - ((v : P S) - 1) = 1 + 1
      abel
    have hi : IsUnit a⁻¹ʳ := by
      rcases (show IsUnit a from hu) with ⟨u, hu'⟩
      rw [← hu', Ring.inverse_unit]
      exact Units.isUnit _
    rw [(Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu).2 h]
    exact ((isUnit_iff_ne_zero.mpr two_ne_zero).map (algebraMap S (P S))).mul hi
  have hvt : (v : P S) * (1 - t) = 1 + t := by
    change t * ((v : P S) + 1) = (v : P S) - 1 at ht
    rw [mul_add, mul_one] at ht
    rw [mul_sub, mul_one, ← htv.eq]
    have hvEq : (v : P S) = t * (v : P S) + t + 1 := eq_add_of_sub_eq ht.symm
    nth_rw 1 [hvEq]
    abel
  refine ⟨htunit, ?_, hsq⟩
  rw [hv, smul_mul_assoc] at hvt
  simpa only [smul_smul, mul_inv_cancel₀ hs, one_smul] using congrArg (s • ·) hvt

end Inverse

section Topology

open scoped Valued

variable {p : ℕ} [Fact p.Prime]

set_option hygiene false in
local notation "F₀" => BaseField p

local instance : Algebra ℚ F₀ :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)
private local instance : CharZero F₀ := Algebra.charZero_of_charZero ℚ F₀
private local instance : NontriviallyNormedField F₀ :=
  Valued.toNontriviallyNormedField F₀ (WithZero (Multiplicative ℤ))

private theorem exists_local_sqrt :
    ∃ s : F₀ → F₀, s 1 = 1 ∧ ContinuousAt s 1 ∧ ∀ᶠ a in 𝓝 (1 : F₀), s a ^ 2 = a := by
  have h : HasStrictDerivAt (fun a : F₀ => a ^ 2) 2 1 := by
    simpa using (hasStrictDerivAt_id (1 : F₀)).fun_pow 2
  let s := h.localInverse _ _ _ two_ne_zero
  exact ⟨s, by simpa using (h.eventually_left_inverse two_ne_zero).self_of_nhds,
    by simpa using (h.hasStrictFDerivAt_equiv two_ne_zero).localInverse_continuousAt,
    by simpa using h.eventually_right_inverse two_ne_zero⟩

private theorem continuousAt_ringInverse {B : Type*} [Ring B] [TopologicalSpace B]
    [IsTopologicalRing B] (he : IsOpenEmbedding (Units.val : Bˣ → B)) {b : B} (hb : IsUnit b) :
    ContinuousAt Ring.inverse b := by
  obtain ⟨u, rfl⟩ := hb
  apply he.continuousAt_iff.mp
  simpa only [Function.comp_def, Ring.inverse_unit] using
    (Units.continuous_val.comp continuous_inv).continuousAt (x := u)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A}

local notation "P" => F₀ ⊗[ℚ] A
local notation "G" x => twistedCentralizer (MonoidHom.id _) x

private local instance : TopologicalSpace P := moduleTopology F₀ P
private local instance : IsModuleTopology F₀ P := ⟨rfl⟩
local instance : IsTopologicalRing P := IsModuleTopology.isTopologicalRing F₀ P
local instance : ContinuousSMul F₀ P := IsModuleTopology.toContinuousSMul F₀ P

private theorem units_openEmbedding : IsOpenEmbedding (Units.val : Pˣ → P) :=
  finiteAlgebra_isOpenEmbedding_unitsVal (F := F₀)

private def pointCoordinates {x : σ.rationalInvolution.Points F₀} (g : G x) : P × F₀ :=
  (g.1.1.1.val, g.1.1.2.val)

private theorem pointCoordinates_embedding {x : σ.rationalInvolution.Points F₀} :
    IsEmbedding (pointCoordinates (x := x)) := by
  have h := (units_openEmbedding (A := A) (p := p)).isEmbedding.prodMap
    (finiteAlgebra_isOpenEmbedding_unitsVal (F := F₀) (A := F₀)).isEmbedding
  exact h.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

/-- In the range of the ordinary Cayley chart, the image of a compact coordinate set is
compact in the point centralizer. -/
theorem isCompact_chartImage_cayley_base (x : σ.rationalInvolution.Points F₀) {d : ℕ}
    (b : Fin d → P × F₀) {Y : Set (Fin d → F₀)} (hY : IsCompact Y)
    (hpt : ∀ a ∈ Y, ∃ g : G x, IsCayleyPoint (∑ i, a i • b i) g.val) :
    IsCompact (chartImage (fun (a : Fin d → F₀) (g : G x) =>
      IsCayleyPoint (∑ i, a i • b i) g.val) Y) := by
  classical
  let z (a : Y) : P × F₀ := ∑ i, (a : Fin d → F₀) i • b i
  choose f hf using fun a : Y => hpt a.val a.property
  have hz : Continuous z :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  have hT : Continuous (fun a : Y => cayleyT (z a)) := by
    unfold cayleyT
    exact (continuous_const (y := (2 : F₀)⁻¹)).smul (hz.fst.sub
      ((IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F₀ P)).comp
        (hz.snd.div_const _)))
  have hS : Continuous (fun a : Y => cayleyS (z a)) :=
    continuous_const.add (hz.snd.div_const _)
  have hden : Continuous (fun a : Y => (1 : P) - cayleyT (z a)) := continuous_const.sub hT
  have hi : Continuous (fun a : Y => ((1 : P) - cayleyT (z a))⁻¹ʳ) :=
    continuous_iff_continuousAt.mpr fun a =>
      (continuousAt_ringInverse units_openEmbedding (hf a).isUnit).comp
        (f := fun a : Y => (1 : P) - cayleyT (z a))
        (hden.continuousAt (x := a))
  have hformula (a : Y) : pointCoordinates (f a) =
      ((cayleyS (z a) • (1 + cayleyT (z a))) * ((1 : P) - cayleyT (z a))⁻¹ʳ,
        cayleyS (z a) ^ 2) := by
    refine Prod.ext ?_ (hf a).mult
    exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hf a).isUnit).2 (hf a).rel
  have hc : Continuous f := pointCoordinates_embedding.continuous_iff.mpr (by
    change Continuous (fun a : Y => pointCoordinates (f a))
    simp only [hformula]
    exact ((hS.smul (continuous_const.add hT)).mul hi).prodMk (hS.pow 2))
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  convert isCompact_range hc using 1
  ext g
  constructor
  · rintro ⟨a, ha, hag⟩
    exact ⟨⟨a, ha⟩, Subtype.ext ((hf ⟨a, ha⟩).unique hag)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, hf a⟩

/-- A positive-radius ordinary Cayley box contains an identity neighbourhood. -/
theorem chartImage_cayley_base_mem_nhds_one (x : σ.rationalInvolution.Points F₀) {d : ℕ}
    {b : Fin d → P × F₀}
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ F₀) x b) {r : ℝ} (hr : 0 < r) :
    chartImage (fun (a : Fin d → F₀) (g : G x) =>
      IsCayleyPoint (∑ i, a i • b i) g.val) (Metric.closedBall 0 r) ∈ 𝓝 (1 : G x) := by
  obtain ⟨s, hs1, hsc, hsq⟩ := exists_local_sqrt (p := p)
  let v (g : G x) : P := (s (pointCoordinates g).2)⁻¹ • (pointCoordinates g).1
  let z (g : G x) : P × F₀ := ofCayley (inverseCayleyT (v g)) (s (pointCoordinates g).2)
  have hp : Continuous (pointCoordinates (x := x)) :=
    (pointCoordinates_embedding (x := x)).continuous
  have hps : ContinuousAt (fun g : G x => s (pointCoordinates g).2) 1 :=
    hsc.comp (f := fun g : G x => (pointCoordinates g).2) (hp.snd.continuousAt (x := 1))
  have hroot : s (pointCoordinates (1 : G x)).2 = 1 := hs1
  have hv1 : v 1 = 1 := by
    change (s (pointCoordinates (1 : G x)).2)⁻¹ • (1 : P) = 1
    simp [hroot]
  have hv : ContinuousAt v 1 :=
    (hps.inv₀ (by rw [hroot]; exact one_ne_zero)).smul hp.fst.continuousAt
  have hu : IsUnit (v 1 + 1) := by
    rw [hv1, one_add_one_eq_two, ← map_ofNat (algebraMap F₀ P)]
    exact (isUnit_iff_ne_zero.mpr two_ne_zero).map (algebraMap F₀ P)
  have hv' : ContinuousAt (fun g : G x => v g + 1) 1 := hv.add continuousAt_const
  have ht : ContinuousAt (fun g : G x => inverseCayleyT (v g)) 1 :=
    (hv.sub continuousAt_const).mul
      ((continuousAt_ringInverse units_openEmbedding hu).comp (f := fun g : G x => v g + 1) hv')
  have ha := IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F₀ P)
  have hz : ContinuousAt z 1 := by
    unfold z ofCayley
    have hsub := hps.sub (continuousAt_const (y := (1 : F₀)))
    exact (((continuousAt_const (y := (2 : F₀))).smul ht).add
      (ha.continuousAt.comp (f := fun g : G x => s (pointCoordinates g).2 - 1) hsub)).prodMk
      ((continuousAt_const (y := (2 : F₀))).mul hsub)
  have hz1 : z 1 = 0 := by simp [z, hv1, hroot, inverseCayleyT, ofCayley]
  let L : (Fin d → F₀) →ₗ[F₀] P × F₀ := Fintype.linearCombination F₀ b
  have hker : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha0
    exact (hb.2 0 (ordinaryCentralizerTangentSpace x).zero_mem).unique ha0.symm (by simp)
  let c (g : G x) : Fin d → F₀ := L.leftInverse (z g)
  have hc : ContinuousAt c 1 :=
    (IsModuleTopology.continuous_of_linearMap L.leftInverse).continuousAt.comp hz
  have hc1 : c 1 = 0 := by simp [c, hz1]
  have hcsmall : ∀ᶠ g : G x in 𝓝 1, c g ∈ Metric.closedBall 0 r :=
    hc (by rw [hc1]; exact Metric.closedBall_mem_nhds _ hr)
  have hnonzero : ∀ᶠ g : G x in 𝓝 1, s (pointCoordinates g).2 ≠ 0 :=
    hps (show {a : F₀ | a ≠ 0} ∈ 𝓝 (s (pointCoordinates (1 : G x)).2) by
      rw [hroot]
      exact isOpen_ne.mem_nhds one_ne_zero)
  have hsq' : ∀ᶠ g : G x in 𝓝 1, s (pointCoordinates g).2 ^ 2 = (pointCoordinates g).2 :=
    (hp.snd.continuousAt (x := (1 : G x))).eventually hsq
  have hu' : ∀ᶠ g : G x in 𝓝 1, IsUnit (v g + 1) :=
    hv' (units_openEmbedding.isOpen_range.mem_nhds hu)
  filter_upwards [hcsmall, hnonzero, hsq', hu'] with g hg hsg hgSq hvg
  obtain ⟨htan, hpoint⟩ := inverseCayley_of_sqrt g.property _ hsg hgSq.symm hvg
  obtain ⟨a, ha, _⟩ := hb.2 (z g) htan
  change z g = L a at ha
  have hea : c g = a := by
    rw [show c g = L.leftInverse (z g) from rfl, ha, LinearMap.leftInverse_apply_of_inj hker]
  refine ⟨c g, hg, ?_⟩
  change IsCayleyPoint (L (c g)) g.val
  rw [hea, ← ha]
  exact hpoint

end Topology

end Langlands.Shimura.KottwitzLocal
