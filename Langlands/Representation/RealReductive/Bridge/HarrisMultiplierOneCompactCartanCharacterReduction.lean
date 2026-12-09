import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterStatement
import Langlands.Shimura.PEL.HarrisNormOneRegularCharacterReduction

/-! # Harish-Chandra's compact Cartan character formula on the multiplier-one Harris group
from one character function

Harish-Chandra's theorem (*Discrete series II*, 1966, §41, Theorem 16, p. 96; Knapp 1986,
Theorem 12.7, p. 436) gives, for a discrete series, a regular parameter `λ` with the
infinitesimal character of `λ` and one character function whose values on the regular
elements of a compact Cartan subgroup are given by his formula. This module states that
form of the theorem for the irreducible summands of the restriction of a Harris discrete
series to the multiplier-one subgroup `H = ker ν`
(`HarrisMultiplierOneCompactCartanCharacterExistenceStatement`), and proves that it implies
`HarrisMultiplierOneCompactCartanCharacterStatement`, in which the formula holds for every
regular character function and the parameter is compared with a given lower Verma central
character. Two regular character functions of the same action agree on the regular set,
and Gelfand's separation of the lower Verma central characters turns the infinitesimal
character of `λ` into the permutation relation of the target. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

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
local notation "H" => ↥(multiplier σ).ker
local notation "I" => (E →+* ℝ)
local notation "ε" => (-1 : ℂ) ^ (n - 1)
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "i₁" => harrisMultiplierOneInclusion D
local notation "reg" => {g : H | IsRegularSemisimple D C g.val}

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

/-- Harish-Chandra's character formula on the multiplier-one group `H`, in the form of his
theorem: one regular character function satisfies it.

Let `P` be a discrete series with central character `χ⁻¹` and `S` an irreducible
`(𝔤, K)`-submodule of its compact-finite vectors, on whose Hilbert closure `H` acts by
`harrisSummandAction`. Then there is a Harish-Chandra parameter `lam`: in every block `lam τ`
has distinct entries and differs from `ρ = ((n - 1)/2 - c)_c` by an integral weight, and the
Gelfand central elements of the block `τ` act on `S` by the lower Verma central character
of the weight `lam τ + ρ`, which is the infinitesimal character of the parameter `lam τ`;
and there is a regular character function `Ψ` of the action which takes, at every element
of `H` whose matrices are diagonal with distinct entries `d`, the value
`(-1)^(n-1) Σ_{w ∈ W_K} det(w) ξ_{w lam - δ}(d) / ∏_{α > 0} (1 - ξ_{-α}(d))`, with the
notation of `HarrisMultiplierOneCompactCartanCharacterStatement`. -/
def HarrisMultiplierOneCompactCartanCharacterExistenceStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite I
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsDiscreteSeries μ)
      (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
      (S : Submodule ℂ P.finitePart.toSubmodule)
      (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
      IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
        (restrictLieAction P.lie S hL) →
        let R₀ := harrisSummandAction P hP.1 hχ S hK hL
        letI : CompleteSpace (harrisSummandClosure P S) :=
          (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
        ∃ lam : I → Fin n → ℝ,
          (∀ τ, Function.Injective (lam τ)) ∧
          (∀ τ c, ∃ m : ℤ, lam τ c = (m : ℝ) + (((n : ℝ) - 1) / 2 - (c.val : ℝ))) ∧
          (∀ (τ : I) (k : ℕ), lift ((restrictLieAction P.lie S hL).comp j)
              (harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k)) =
            VermaShifted.character n
                (fun c => ((lam τ c : ℝ) : ℂ) - (c.val : ℂ) + ((n : ℂ) - 1) / 2)
              ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ • 1) ∧
          ∃ Ψ : H → ℂ, IsMultiplierOneRegularCharacter D C (fun g => R₀ g) μ χ Ψ ∧
            ∀ (g : H) (d : I → Fin n → ℂˣ), (∀ τ, Function.Injective (d τ)) →
              (∀ τ, pointMatrices D C g.val τ = Matrix.diagonal (fun i => (d τ i : ℂ))) →
              Ψ g = ε * (∑ k : harrisSignatureWeylSubgroup C.distinguished (hn),
                  harrisWeylSign ℂ k.val *
                    harrisTorusCharacter
                      (fun τ c => lam τ ((k.val τ).symm c) - harrisPositiveHalfSum lam τ c)
                      (fun τ c => (d τ c : ℂ))) /
                harrisPositiveRootProduct lam (fun τ c => (d τ c : ℂ))

/-- The existence form of Harish-Chandra's formula on `H` implies the formula for every
regular character function. -/
def HarrisMultiplierOneCompactCartanCharacterReductionStatement : Prop :=
  HarrisMultiplierOneCompactCartanCharacterExistenceStatement.{u,v,w,h} D C →
    HarrisMultiplierOneCompactCartanCharacterStatement.{u,v,w,h} D C

private theorem hasTrace_unique {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {R : X → V →L[ℂ] V} {ν : Measure X}
    {f : X → ℂ} {z z' : ℂ} (h : ClozelRealPlace.HasTrace R ν f 1 z)
    (h' : ClozelRealPlace.HasTrace R ν f 1 z') : z = z' := by
  obtain ⟨B, _, hB, hI⟩ := h
  obtain ⟨B', _, hB', hI'⟩ := h'
  have he : B = B' := ContinuousLinearMap.ext fun x => (hI x).2.trans (hI' x).2.symm
  rw [← hB, he, hB']

/-- Two regular character functions of the same action of `H` agree on the regular set,
when the character `r ↦ χ(r)` of the real scalars is continuous: a smooth bump on `G₁`
supported in `H` near a regular point, extended to `G` by `TestFunction.ofNormOne`, has the
same trace integral against both. -/
theorem eqOn_of_isMultiplierOneRegularCharacter
    {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {R : H → V →L[ℂ] V} (μ : Measure G₁) [μ.IsHaarMeasure] {χ : Subgroup.center G →* ℂˣ}
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    {Θ Ψ : H → ℂ} (hΘ : IsMultiplierOneRegularCharacter D C R μ χ Θ)
    (hΨ : IsMultiplierOneRegularCharacter D C R μ χ Ψ) : EqOn Θ Ψ reg := by
  let : Module.Finite ℚ A := D.finite_rat
  let : (μ.comap (i₁)).IsHaarMeasure := isHaarMeasure_comap_harrisMultiplierOneInclusion D μ
  have h (f : TestFunction σ χ) (hf : ∀ g : G₁, multiplier σ g.val ≠ 1 → f.toFun g.val = 0) :
      Integrable (fun g : H => f.toFun g.val * (Θ g - Ψ g)) (μ.comap (i₁)) ∧
        (∫ g : H, f.toFun g.val * (Θ g - Ψ g) ∂(μ.comap (i₁))) = 0 := by
    obtain ⟨hΘi, hΘt⟩ := hΘ.2 f hf
    obtain ⟨hΨi, hΨt⟩ := hΨ.2 f hf
    have hsub : (fun g : H => f.toFun g.val * (Θ g - Ψ g)) =
        fun g => f.toFun g.val * Θ g - f.toFun g.val * Ψ g := funext fun g => mul_sub _ _ _
    refine ⟨hsub ▸ hΘi.sub hΨi, ?_⟩
    rw [hsub, integral_sub hΘi hΨi, hasTrace_unique hΘt hΨt, sub_self]
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  let ℓ : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (D.realMatrixEquiv C x C.distinguished i i).re
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, Matrix.add_apply, Complex.add_re]
      map_smul' := fun r x => by
        simp only [map_smul, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, smul_eq_mul] }
  have hℓ : ℓ 1 = 1 := by
    change (D.realMatrixEquiv C 1 C.distinguished i i).re = 1
    rw [map_one, Pi.one_apply, Matrix.one_apply_eq, Complex.one_re]
  intro x hx
  by_contra hne
  let Δ (g : H) := Θ g - Ψ g
  have hΔx : Δ x ≠ 0 := sub_ne_zero.mpr hne
  have hreg : reg ∈ 𝓝 x :=
    ((isOpen_isRegularSemisimple D C).preimage continuous_subtype_val).mem_nhds hx
  have hΔ : ContinuousAt Δ x := (hΘ.1.continuousAt hreg).sub (hΨ.1.continuousAt hreg)
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    ((ContinuousLinearMap.mul ℂ ℂ (star (Δ x))).restrictScalars ℝ)
  have hpos : 0 < L (Δ x) := by
    change 0 < (starRingEnd ℂ (Δ x) * Δ x).re
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hΔx
  have hLΔ : ContinuousAt (fun g => L (Δ g)) x := L.continuous.continuousAt.comp' hΔ
  let U := {g : H | 0 < L (Δ g)}
  have hU : U ∈ 𝓝 x := hLΔ.eventually (Ioi_mem_nhds hpos)
  have ho := isOpenEmbedding_harrisMultiplierOneInclusion D
  obtain ⟨b, hb, hbs, hbc, hB, hnonneg, hbx⟩ :=
    exists_normOne_smoothBump D C ((i₁) x) (ho.image_mem_nhds.mpr hU)
  let f := TestFunction.ofNormOne σ ℓ hℓ χ hχ _ hbs (hbc.comp_left Complex.ofReal_zero)
  have hfg (g : G₁) : f.toFun g.val = (b g : ℂ) :=
    TestFunction.ofNormOne_apply σ ℓ hℓ χ hχ _ hbs (hbc.comp_left Complex.ofReal_zero) g
  have hf (g : G₁) (hg : multiplier σ g.val ≠ 1) : f.toFun g.val = 0 := by
    rw [hfg]
    by_contra hne'
    have hbg : b g ≠ 0 := fun hzero => hne' (by simp [hzero])
    obtain ⟨y, _, rfl⟩ := hB (subset_tsupport _ hbg)
    exact hg y.prop
  let J (g : H) := b ((i₁) g) * L (Δ g)
  have hpt (g : H) : L (f.toFun g.val * Δ g) = J g := by
    change L (f.toFun ((i₁) g).val * Δ g) = _
    rw [hfg]
    exact L.map_smul (b ((i₁) g)) (Δ g)
  have hJ : Integrable J (μ.comap (i₁)) :=
    (L.integrable_comp (h f hf).1).congr (Eventually.of_forall hpt)
  have hz : (∫ g : H, J g ∂(μ.comap (i₁))) = 0 := by
    simp_rw [← hpt]
    rw [L.integral_comp_comm (h f hf).1, (h f hf).2, map_zero]
  have hJx : 0 < J x := by simpa [J, hbx] using hpos
  have hcont : ContinuousAt J x := (hb.continuousAt.comp ho.continuous.continuousAt).mul hLΔ
  have hJnonneg (g : H) : 0 ≤ J g := by
    by_cases hbg : b ((i₁) g) = 0
    · simp [J, hbg]
    · obtain ⟨y, hy, hy'⟩ := hB (subset_tsupport _ hbg)
      have hgy : y = g := ho.injective hy'
      exact mul_nonneg (hnonneg _) (show 0 < L (Δ g) from hgy ▸ hy).le
  have hJpos : 0 < ∫ g : H, J g ∂(μ.comap (i₁)) :=
    (integral_pos_iff_support_of_nonneg hJnonneg hJ).2
      (measure_pos_of_mem_nhds _ (hcont.eventually_ne hJx.ne'))
  exact (ne_of_gt hJpos) hz

/-- A real point whose matrices are diagonal with distinct entries is regular semisimple. -/
theorem isRegularSemisimple_of_pointMatrices_eq_diagonal {g : G} (d : I → Fin n → ℂ)
    (hd : ∀ τ, Function.Injective (d τ))
    (hg : ∀ τ, pointMatrices D C g τ = Matrix.diagonal (d τ)) :
    IsRegularSemisimple D C g := by
  intro τ
  rw [hg τ, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
    show (fun i => Polynomial.X - Polynomial.C (d τ i)) =
      (fun a => Polynomial.X - Polynomial.C a) ∘ d τ from rfl, ← Multiset.map_map,
    Polynomial.roots_multiset_prod_X_sub_C]
  exact Finset.univ.nodup.map (hd τ)

/-- If the Gelfand central elements act on a nonzero module by the lower Verma central
characters of two weights `x` and `y`, then `x + (0, 1, …, n - 1)` is a permutation of
`y + (0, 1, …, n - 1)`. -/
theorem exists_perm_of_gel_action_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (T : ℕ → Module.End ℂ V) (x y : Fin n → ℂ)
    (hx : ∀ k, T k = VermaShifted.character n x
      ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ • 1)
    (hy : ∀ k, T k = VermaShifted.character n y
      ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ • 1) :
    ∃ s : Equiv.Perm (Fin n), ∀ a, x a + (a.val : ℂ) = y (s a) + ((s a).val : ℂ) := by
  apply GelfandSeparation.exists_perm_of_gel_eq
  intro k
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hz : VermaShifted.character n x ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ =
      VermaShifted.character n y ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ := by
    have hv' := LinearMap.congr_fun ((hx k).symm.trans (hy k)) v
    simp only [LinearMap.smul_apply, Module.End.one_apply] at hv'
    exact smul_left_injective ℂ hv hv'
  simpa only [VermaShifted.character_apply, VermaCentral.gam_gel, _root_.map_sum,
    GelfandSeparation.gv] using hz

/-- `HarrisMultiplierOneCompactCartanCharacterExistenceStatement` implies
`HarrisMultiplierOneCompactCartanCharacterStatement`. -/
theorem harrisMultiplierOneCompactCartanCharacterReduction :
    HarrisMultiplierOneCompactCartanCharacterReductionStatement.{u,v,w,h} D C := by
  intro hpre χ μ hμ P hP hχ S hK hL hirr ν hν
  obtain ⟨lam, hinj, hint, hgel, Ψ₀, hΨ₀, hform⟩ := hpre χ μ hμ P hP hχ S hK hL hirr
  have : Nontrivial S := hirr.1
  have hξ : Continuous (χ⁻¹) := P.continuous_of_hasCentralCharacter hχ
  have hχc : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) := by
    have hcentre : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
    have hinv : Continuous fun z => (χ⁻¹ z)⁻¹ := hξ.inv
    simp only [MonoidHom.inv_apply, inv_inv] at hinv
    exact Units.continuous_val.comp (hinv.comp hcentre)
  refine ⟨lam, hinj, hint, fun τ => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_perm_of_gel_action_eq _ (ν τ)
      (fun c => ((lam τ c : ℝ) : ℂ) - (c.val : ℂ) + ((n : ℂ) - 1) / 2) (hν τ) (hgel τ)
    exact ⟨s, fun c => by linear_combination -(hs c)⟩
  · intro Ψ hΨ g d hd hg
    have hreg : g ∈ reg := isRegularSemisimple_of_pointMatrices_eq_diagonal D C
      (fun τ i => (d τ i : ℂ)) (fun τ _ _ hab => hd τ (Units.ext hab)) hg
    rw [← hform g d hd hg]
    have := hμ
    exact eqOn_of_isMultiplierOneRegularCharacter D C μ hχc hΨ hΨ₀ hreg

end Langlands.RealReductive.Bridge
