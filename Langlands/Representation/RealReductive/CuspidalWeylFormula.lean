import Langlands.Representation.RealReductive.CuspidalWeylNumerator
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.CuspidalCartanMoment

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup.CuspidalWeyl
attribute [local instance 100] LieRing.ofAssociativeRing
open Classical MeasureTheory
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "B" => R.compactCartanSubgroup 𝔱
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (B)
local notation "W" => R.compactWeylGroup 𝔱

private theorem orbital_conj (h : R.zeroGroup = ⊤)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (f : G → ℂ) (a t : G) :
    (∫ x : R.zeroGroup, f ((x : G)⁻¹ * (a⁻¹ * t * a) * (x : G)) ∂μ) =
      ∫ x : R.zeroGroup, f ((x : G)⁻¹ * t * (x : G)) ∂μ := by
  rw [← integral_mul_left_eq_self (μ := μ) (fun x : R.zeroGroup => f ((x : G)⁻¹ * t * (x : G)))
    ((R.fullSliceEquiv h).symm a)]
  apply integral_congr_ae
  filter_upwards with x
  change _ = f (((a * (x : G))⁻¹ * t) * (a * (x : G)))
  simp only [mul_inv_rev, mul_assoc]

private theorem summed [ConnectedSpace G] (h : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    {P Q : Finset V} (hP : R.IsCartanPositiveSystem 𝔱 P) (hQ : R.IsCartanPositiveSystem 𝔱 Q)
    {lam : V} {χ : B →* ℂˣ} (hχ : R.IsCharacterDifferential 𝔱 χ (lam - rho (P : Set V)))
    {ξ : W → (B →* ℂˣ)} {d : W → ℂ}
    (hd : ∀ (n : N) (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
        (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
        R.IsCharacterDifferential 𝔱 (ξ (QuotientGroup.mk n))
          (R.weylAct 𝔱 n hn' lam - rho (Q : Set V)) ∧
        d (QuotientGroup.mk n) =
          ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ))
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (f : G → ℂ) (φ : B → ℂ)
    (hφ : ∀ (X : 𝔱) (t : B), (t : G) = R.exp X → R.IsRegular (t : G) →
      φ t = factor P X * ∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ)
    (X : 𝔱) (t : B) (hx : (t : G) = R.exp X) (hr : R.IsRegular (t : G)) :
    factor Q X * (∑ᶠ w : W, d w * (ξ w t : ℂ)) *
      (∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ) =
    (-1 : ℂ) ^ (P \ Q).card * ∑ᶠ w : W,
      φ (R.compactWeylConjugation 𝔱 w⁻¹ t) * (χ (R.compactWeylConjugation 𝔱 w⁻¹ t) : ℂ) := by
  let := R.finite_compactWeylGroup_of_isCompactCartan ht
  let := Fintype.ofFinite (W)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine QuotientGroup.induction_on w fun n => ?_
  have hn := (compactCartanCharacterData R 𝔱 ht).2.1 _ n.2
  have hn' := (compactCartanCharacterData R 𝔱 ht).2.1 _ (n⁻¹).2
  obtain ⟨hξ,hd'⟩ := hd n hn hn'
  let u := R.compactWeylConjugation 𝔱 (QuotientGroup.mk n)⁻¹ t
  let Y := cartanAdjointInv (conjSubalgebra_eq_of_mapsTo hn) X
  have hu : (u : G) = (n : G)⁻¹ * (t : G) * (n : G) := by
    unfold u
    rw [← QuotientGroup.mk_inv, R.compactWeylConjugation_mk, Subgroup.coe_inv, inv_inv]
  have hy : (u : G) = R.exp Y := by
    unfold Y
    rw [hu, hx, coe_cartanAdjointInv, R.exp_adjoint_eq, inv_inv]
  have hru : R.IsRegular (u : G) := by
    rw [hu]
    simpa only [inv_inv] using (R.isRegular_conjugate_iff (n : G)⁻¹ t).mpr hr
  have he := hφ Y u hy hru
  rw [hu, orbital_conj h] at he
  rw [term h ht hP hQ hχ n hn hn' hξ hd' X t u hx hy, he]
  change (-1 : ℂ) ^ (P \ Q).card * (factor P Y * (χ u : ℂ)) * _ =
    _ * (factor P Y * _ * (χ u : ℂ))
  ring

/-- A regular frequency yields a character formula whose weighted orbital integral is a
constant multiple of the Weyl sum of the original Fourier integrand. -/
theorem formula [ConnectedSpace G] (h : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    {Δ : Set V} (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : V} (hlam : R.IsRegularParameter 𝔱 lam)
    {χ : B →* ℂˣ} (hc : Continuous χ) (hχ : R.IsCharacterDifferential 𝔱 χ (lam - rho Δ))
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (f : G → ℂ) (φ : B → ℂ)
    (hφ : ∀ (X : 𝔱) (t : B), (t : G) = R.exp X → R.IsRegular (t : G) →
      φ t = (∏ᶠ α ∈ Δ, (1 - Complex.exp (α X))) *
        ∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ) :
    R.IsHarishChandraParameter 𝔱 lam ∧ ∃ (Θ : R.zeroGroup → ℂ) (c : ℂ),
      R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ ∧ c ≠ 0 ∧
      ∀ t : B, R.IsRegular (t : G) →
        (|R.weylDiscriminant (t : G)| : ℝ) * Θ ((R.fullSliceEquiv h).symm (t : G)) *
          (∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ) =
        c * ∑ᶠ w : W, φ (R.compactWeylConjugation 𝔱 w⁻¹ t) *
          (χ (R.compactWeylConjugation 𝔱 w⁻¹ t) : ℂ) := by
  obtain ⟨P,hP,rfl⟩ := finite_system ht hΔ
  have hpos := (compactCartanCharacterData R 𝔱 ht).2.2.2.1 _ hlam
  obtain ⟨Q,hQ,hq⟩ := finite_system ht hpos
  have hi := change_integral ht hP hQ (lam := lam) ⟨χ,hc,hχ⟩
  refine ⟨⟨_, hpos, fun α ha => ha.2.le, hq ▸ hi⟩, ?_⟩
  obtain ⟨ξ,d,hξ,hd⟩ := numerator h ht hQ hi
  let ζ (α : V) := (R.cartanRootCharacter 𝔱 (-α)).comp (R.compactCartanToCartan ht)
  let D (t : B) := ∏ α ∈ Q, (1 - (ζ α t : ℂ))
  have hD (X : 𝔱) (t : B) (hx : (t : G) = R.exp X) : D t = factor Q (-X) := by
    refine Finset.prod_congr rfl fun α ha => ?_
    have hneg := (compactCartanRootNegation R 𝔱 ht α (hQ.isCartanRoot ha)).2
    simp only [ζ, MonoidHom.comp_apply, cartanRootCharacter_eq_exp_of_coe_eq_exp
      ht.isThetaStableCartan hneg X (R.compactCartanToCartan ht t) hx, LinearMap.neg_apply, map_neg]
  let s := (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)
  let M (t : B) := s * ∑ᶠ w : W, d w * (ξ w t : ℂ)
  let Θ (g : R.zeroGroup) := if hg : (g : G) ∈ B then M ⟨g,hg⟩ / D ⟨g,hg⟩ else 0
  have he (g : R.zeroGroup) (hg : (g : G) ∈ B) (hr : R.IsRegular (g : G)) :
      Θ g * D ⟨g,hg⟩ = M ⟨g,hg⟩ := by
    obtain ⟨X,hx⟩ := compactCartanExponential R 𝔱 ht ⟨g,hg⟩
    have hn : D ⟨g,hg⟩ ≠ 0 := by
      rw [hD X _ hx.symm]
      suffices hh : factor Q X * factor Q (-X) ≠ 0 from right_ne_zero_of_mul hh
      rw [← factor_disc ht hQ X ⟨g,hg⟩ hx.symm]
      exact Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hr)
    unfold Θ
    rw [dite_eq_left hg, div_mul_cancel₀ _ hn]
  refine ⟨Θ, s * (-1) ^ (P \ Q).card, ⟨ξ,d,ζ,hξ,?_,?_,?_⟩, by unfold s; simp, ?_⟩
  · rw [← hq]
    exact hd
  · intro α ha b Y hY
    exact complexAdjoint_eq_cartanRootCharacter_smul ht.isThetaStableCartan
      (compactCartanRootNegation R 𝔱 ht α ha.1).2 (R.compactCartanToCartan ht b) hY
  · intro g hg hr
    rw [← hq, show (∏ᶠ α ∈ (Q : Set V), (1 - (ζ α ⟨g,hg⟩ : ℂ))) = D ⟨g,hg⟩ from
      finprod_mem_finset_eq_prod (fun α => 1 - (ζ α ⟨g,hg⟩ : ℂ)) Q]
    exact he g hg hr
  · intro t hr
    obtain ⟨X,hx⟩ := compactCartanExponential R 𝔱 ht t
    have he' : Θ ((R.fullSliceEquiv h).symm (t : G)) * D t = M t := he _ t.2 hr
    have hf := summed h ht hP hQ hχ hd μ f φ (by
      intro Y u hy hu
      rw [hφ Y u hy hu, show (∏ᶠ α ∈ (P : Set V), (1 - Complex.exp (α Y))) = factor P Y from
        finprod_mem_finset_eq_prod (fun α => 1 - Complex.exp (α Y)) P]
      ) X t hx.symm hr
    rw [factor_disc ht hQ X t hx.symm, ← hD X t hx.symm, mul_assoc (factor Q X),
      mul_comm (D t), he', mul_assoc s, ← hf]
    unfold M
    ring

end Langlands.RealReductive.RealReductiveGroup.CuspidalWeyl
