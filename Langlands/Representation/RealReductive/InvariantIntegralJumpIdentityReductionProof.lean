import Langlands.Representation.RealReductive.InvariantIntegralJumpDerivative

/-! # Reduction of the invariant integral jump identity by compact approximation -/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Langlands.RealReductive.Jump
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan H)
  {P : Finset (H →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem H P)

local notation "E" => R.cartanZeroLieAlgebra H
local notation "C" => R.rhoCover H P

local notation "U" => R.rhoCoverImaginaryRegularSet H P
local notation "Sm" => R.IsRhoCoverSmoothOn H P U
local notation "W" => R.rhoCoverIteratedDerivative H P

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ENNReal NNReal

private theorem orbitSub {Γ : Type*} [Group Γ] (A : Subgroup Γ) (y : Γ) (f g : Γ → ℂ) :
    centralizingOrbitFunction A y (f - g) =
      centralizingOrbitFunction A y f - centralizingOrbitFunction A y g := by
  by_cases ha : A ≤ Subgroup.centralizer {y}
  · funext q
    induction q using Quotient.inductionOn with
    | _ z => simp only [Pi.sub_apply, centralizingOrbitFunction_mk ha]
  · simp [centralizingOrbitFunction, ha]

theorem tendstoBound {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) {u : ℕ → ℂ} {z : ℂ}
    (hu : ∀ i, edist z (u i) ≤ b i) : Tendsto u atTop (𝓝 z) := by
  rw [tendsto_iff_edist_tendsto_0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => bot_le) (fun i => (edist_comm _ _).trans_le (hu i))

theorem tendstoLimits {l : Filter ℝ} [l.NeBot] {F : ℝ → ℂ} {A : ℕ → ℝ → ℂ}
    {L : ℂ} {M : ℕ → ℂ} (hL : Tendsto F l (𝓝 L)) (hM : ∀ i, Tendsto (A i) l (𝓝 (M i)))
    {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ i, ∀ᶠ t in l, edist (F t) (A i t) ≤ b i) : Tendsto M atTop (𝓝 L) := by
  exact tendstoBound hb fun i => le_of_tendsto (hL.edist (hM i)) (he i)

variable (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (μH : Measure (R.cartanSubgroup H)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
  (ν : Measure (LeftQuotient (R.cartanSubgroup H)))
  (hc : IsCompatible (R.cartanSubgroup H) μ μH ν)
  (reg : InvariantIntegralRegularityStatement.{u,v})

include reg hR hh hP hc in
theorem approxBound {f : R.zeroGroup → ℂ} {g : ℕ → R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) (hg : ∀ i, R.schwartzSpace d (g i))
    (ha : ∀ l r s, Tendsto (fun i => schwartzDerivativeSeminorm d l r s (f - g i)) atTop (𝓝 0))
    {F : C → ℂ} (hF : Sm F)
    (he : ∀ x ∈ R.rhoCoverRegularSet H P, F x = R.invariantIntegral H P ν f x)
    {B : ℕ → C → ℂ} (hB : ∀ i, Sm (B i))
    (heB : ∀ i x, x ∈ R.rhoCoverRegularSet H P → B i x = R.invariantIntegral H P ν (g i) x)
    (w : List E) : ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧
      ∀ i x, x ∈ U → edist (W w F x) (W w (B i) x) ≤ b i := by
  obtain ⟨hint,_,hbd,_⟩ := reg 𝔸 G R hR H hh P hP d μ μH ν hc
  obtain ⟨K,n,l,r,s,hK⟩ := hbd w 0 le_rfl
  let e (i : ℕ) (j : Fin n) := schwartzDerivativeSeminorm d (l j) (r j) (s j) (f - g i)
  refine ⟨fun i => (K : ℝ≥0∞) * ∑ j, e i j, ?_, ?_⟩
  · have hs : Tendsto (fun i => ∑ j, e i j) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun j _ => ha (l j) (r j) (s j))
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) hs
      (Or.inr ENNReal.coe_ne_top)
  intro i x hx
  have hsub : R.schwartzSpace d (f - g i) := (schwartzSubmodule d).sub_mem hf (hg i)
  have hs : Sm (F - B i) := by
    simpa [sub_eq_add_neg] using smoothAdd hR hh hP hF (hB i) (-1)
  have heq : ∀ y ∈ R.rhoCoverRegularSet H P, (F - B i) y = R.invariantIntegral H P ν (f - g i) y := by
    intro y hy
    rw [Pi.sub_apply, he y hy, heB i y hy]
    unfold invariantIntegral cartanOrbitalIntegral
    simp only [orbitSub, Pi.sub_apply, integral_sub (hint f hf y hy) (hint _ (hg i) y hy), mul_sub]
  refine le_trans ?_ (hK _ hsub _ hs heq)
  unfold rhoCoverSchwartzSeminorm
  apply le_iSup_of_le x
  apply le_iSup_of_le hx
  simp only [Real.rpow_zero, one_mul, wordSub hR hh hP w hF (hB i) hx, edist_dist, dist_eq_norm]
  exact le_rfl


include reg hR hh hP hc in
theorem regularApprox {f : R.zeroGroup → ℂ} {g : ℕ → R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) (hg : ∀ i, R.schwartzSpace d (g i))
    (ha : ∀ l r s, Tendsto (fun i => schwartzDerivativeSeminorm d l r s (f - g i)) atTop (𝓝 0))
    (w : List E) : ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧
      ∀ i x, x ∈ R.rhoCoverRegularSet H P →
        edist (W w (R.invariantIntegral H P ν f) x) (W w (R.invariantIntegral H P ν (g i)) x) ≤ b i := by
  have ext := (reg 𝔸 G R hR H hh P hP d μ μH ν hc).2.1
  obtain ⟨F,hF,he⟩ := ext f hf
  choose B hB heB using fun i => ext (g i) (hg i)
  obtain ⟨b,hb,h⟩ := approxBound hR hh hP d μ μH ν hc reg hf hg ha hF he hB heB w
  refine ⟨b,hb,?_⟩
  intro i x hx
  rw [← regularEq hR hh hP w he hx, ← regularEq hR hh hP w (heB i) hx]
  exact h i x (fun α hα _ => hx α hα)

end Langlands.RealReductive.Jump

namespace Langlands.RealReductive
universe u v
open Jump RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The fixed Cayley jump identity follows from local descent, rank-one profiles,
regularity, and compact approximation in the Schwartz seminorms. -/
theorem invariantIntegralJumpIdentityReduction :
    InvariantIntegralJumpIdentityReductionStatement.{u,v} := by
  intro descent prof reg density 𝔸 _ _ _ _ _ G _ _ _ R hR H hh α hα T Y V hT hp hbr
    H' V' κ hH' hV' hκ hh' P hP x hx hxβ P' hP' x' hx' hreg d μ _ μH _ _ ν μH' _ _ ν' hc hc'
  obtain ⟨c,hc0,hd⟩ := descent 𝔸 G R hR H hh α hα T Y V hT hp hbr H' V' κ hH' hV' hκ hh'
    P hP x hx hxβ P' hP' x' hx' hreg d μ μH ν μH' ν' hc hc'
  refine ⟨c,hc0,?_⟩
  intro f hf S hS heS w L M hL hM
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP] at hL hM
  let a := Complex.imCLM.toLinearMap.comp (α.comp (R.cartanZeroToCartan H))
  obtain ⟨g,hg,ha⟩ := density 𝔸 G R hR d f hf
  have hg' := fun i => (hg i).1
  have ext := (reg 𝔸 G R hR H' hh' P' hP' d μ μH' ν' hc').2.1
  choose B hB heB using fun i => ext (g i) (hg' i)
  have hs : Tendsto (fun i => w.foldr (Jump.twist V' a κ) (B i) x') atTop
      (𝓝 (w.foldr (Jump.twist V' a κ) S x')) := by
    apply tendstoTwist hR hh' hP' V' a κ x' hreg hS hB _ w []
    intro l
    obtain ⟨b,hb,h⟩ := approxBound hR hh' hP' d μ μH' ν' hc' reg hf hg' ha hS heS hB heB l
    exact tendstoBound hb fun i => h i x' hreg
  let y (t : ℝ) := x * R.rhoCoverExp hR hh hP (t • T)
  let A (i : ℕ) (t : ℝ) := R.rhoCoverIteratedDerivative H P w (R.invariantIntegral H P ν (g i)) (y t)
  have hcompact (i : ℕ) : ∃ l m : ℂ, Tendsto (A i) (𝓝[>] 0) (𝓝 l) ∧
      Tendsto (A i) (𝓝[<] 0) (𝓝 m) ∧ l - m = c * w.foldr (Jump.twist V' a κ) (B i) x' := by
    obtain ⟨φ,hφ,hcφ,hnear⟩ := hd (g i) (hg' i) (hg i).2
    apply compactLimits hR hh hP hh' hP' x x' T V' a κ prof _ (B i) c w hreg (hB i) φ hφ hcφ
    filter_upwards [hnear] with p hq ht
    obtain ⟨_,hr,he,he'⟩ := hq ht
    exact ⟨he, (congrArg (c * ·) (heB i _ hr)).trans he'⟩
  choose l m hl hm he using hcompact
  have hy : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → y t ∈ R.rhoCoverRegularSet H P := by
    obtain ⟨_,_,_,hnear⟩ := hd (g 0) (hg' 0) (hg 0).2
    have ht : Tendsto (fun t : ℝ => ((0 : R.cartanZeroLieAlgebra H),t)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hnear] with t hq hne
    simpa [y] using (hq hne).1
  obtain ⟨b,hb,hbd⟩ := regularApprox hR hh hP d μ μH ν hc reg hf hg' ha w
  have hleft : Tendsto l atTop (𝓝 L) := by
    apply tendstoLimits hL hl hb
    intro i
    filter_upwards [hy.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    exact hbd i _ (ht (ne_of_gt ht'))
  have hright : Tendsto m atTop (𝓝 M) := by
    apply tendstoLimits hM hm hb
    intro i
    filter_upwards [hy.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    exact hbd i _ (ht (ne_of_lt ht'))
  exact tendsto_nhds_unique ((hleft.sub hright).congr he) (hs.const_mul c)

end Langlands.RealReductive
