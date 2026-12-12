import Langlands.Covering.CentralCoverStabilizerInvariance
import Langlands.Global.CuspidalTestExpansion.StabilizerTransitivity

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)
open EisensteinConstantTerm

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P V : GroupScheme (Spec (CommRingCat.of F))}
  (p : P ⟶ G) (j : V ⟶ G)
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)

local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
local notation "wA" => innerAdelicPoint F G w
local notation "wR" => rationalInnerPoint F G w
local notation "Λ" => stabilizerRationalSubgroup F p j wA

variable (σ) in
/-- The rational stabilizer coset sum with the chosen lifts of the representative and radical. -/
def coverStabilizerCosetSum (Φ : E → ℂ) (e : E) : ℂ :=
  ∑' c : AmbientCosets Γ Λ, Φ ((σ wR)⁻¹ * jV (c.out : Vₐ) * e)

variable {jV}
  (hjV : IsUnipotentLift π σ _ jV) (Φ : E → ℂ)
  (hΦP : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e)

include hjV hΦP

private theorem coverStabilizerSlice_mul (e : E) (a : Λ) (x : Vₐ) :
    Φ ((σ wR)⁻¹ * jV (a.val * x) * e) = Φ ((σ wR)⁻¹ * jV x * e) := by
  rw [← coverStabilizerIntegrand_mk p j w hjV Φ hΦP,
    ← coverStabilizerIntegrand_mk p j w hjV Φ hΦP]
  congr 1
  exact (LeftCosetSpace.mk_eq_mk_iff Λ _ _).mpr (by simp)

/-- Right multiplication of the rational index by a rational radical point gives
left invariance of the sum under its lifted action. -/
theorem coverStabilizerCosetSum_mul_left (δ : Vₐ) (hδ : δ ∈ Γ) (e : E) :
    coverStabilizerCosetSum p j w σ jV Φ (jV δ * e) = coverStabilizerCosetSum p j w σ jV Φ e := by
  let f : Vₐ → ℂ := fun a => Φ ((σ wR)⁻¹ * jV a * e)
  have hf : ∀ a ∈ Λ, ∀ x, f (a * x) = f x :=
    fun a ha x => coverStabilizerSlice_mul p j w hjV Φ hΦP e ⟨a, ha⟩ x
  simpa only [coverStabilizerCosetSum, f, mul_one, map_mul, mul_assoc] using
    tsum_out_mul_left hf hδ 1

variable [IsTopologicalGroup E]

/-- A summable majorant on the inducing rational cosets yields continuity of the
stabilizer coset sum. The map of cosets is induced by multiplication by `w⁻¹`. -/
theorem continuous_coverStabilizerCosetSum (hΦ : Continuous Φ) (b : ParabolicRationalCosets F p → ℝ)
    (hb : Summable b) (hb₀ : ∀ c, 0 ≤ b c) (W : E → ℝ) (hW : Continuous W)
    (hbound : ∀ (c : ParabolicRationalCosets F p) (e : E), ‖Φ (σ c.out * e)‖ ≤ b c * W e) :
    Continuous (coverStabilizerCosetSum p j w σ jV Φ) := by
  classical
  have hr : ∀ c : AmbientCosets Γ Λ, ((c.out : Γ) : Vₐ).val ∈ rationalSubgroup F G := fun c =>
    rationalImage_le_rationalSubgroup j ((mem_rationalSubgroup_range_iff j _).mp c.out.2)
  let t (c : AmbientCosets Γ Λ) : rationalSubgroup F G := wR⁻¹ * ⟨_, hr c⟩
  let κ (c : AmbientCosets Γ Λ) : ParabolicRationalCosets F p := Quotient.mk _ (t c)
  have hκ : ∀ c e, Φ ((σ wR)⁻¹ * jV (c.out : Vₐ) * e) = Φ (σ (κ c).out * e) := by
    intro c e
    have hrel : QuotientGroup.rightRel (parabolicRationalSubgroup F p) (κ c).out (t c) :=
      Quotient.exact (Quotient.out_eq (κ c))
    have hmem := QuotientGroup.rightRel_apply.mp hrel
    have hp : (t c * (κ c).out⁻¹).val ∈ rationalImage F p := by
      rw [rationalImage_eq_map]
      exact hmem
    have hleft := hΦP _ hp (σ (κ c).out * e)
    simpa [t, map_mul, map_inv, hjV.rational _ (hr c), mul_assoc] using hleft
  have hκinj : Function.Injective κ := by
    intro c c' hcc
    have h := Quotient.exact hcc
    change QuotientGroup.rightRel _ (t c) (t c') at h
    rw [QuotientGroup.rightRel_apply, parabolicRationalSubgroup, Subgroup.mem_subgroupOf,
      ← rationalImage_eq_map] at h
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    apply Quotient.sound
    show QuotientGroup.rightRel _ c.out c'.out
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, mem_stabilizerRationalSubgroup_iff]
    refine ⟨Subgroup.mul_mem _ c'.out.2 (Subgroup.inv_mem _ c.out.2), ?_⟩
    convert h using 1
    simp only [t, Subgroup.coe_mul, Subgroup.coe_inv, rationalInnerPoint]
    group
  have hsum : Summable (b ∘ κ) := hb.comp_injective hκinj
  rw [continuous_iff_continuousAt]
  intro e₀
  let M := W e₀ + 1
  have hneigh : {e | W e < M} ∈ nhds e₀ :=
    (isOpen_lt hW continuous_const).mem_nhds (lt_add_one (W e₀))
  have hon : ContinuousOn (coverStabilizerCosetSum p j w σ jV Φ) {e | W e < M} := by
    unfold coverStabilizerCosetSum
    refine continuousOn_tsum (fun c => (hΦ.comp (continuous_const.mul continuous_id)).continuousOn)
      (hsum.mul_right M) fun c e he => ?_
    rw [hκ c e]
    exact (hbound (κ c) e).trans (mul_le_mul_of_nonneg_left (le_of_lt he) (hb₀ _))
  exact hon.continuousAt hneigh

omit hjV

section Unfold

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left]
  {Q : GroupScheme (Spec (CommRingCat.of F))} (q : Q ⟶ G) (iV : V ⟶ Q)
  [IsClosedImmersion (iV ≫ q).hom.hom.left]

omit hΦP in
/-- Unfolding the covering constant term of the stabilizer coset sum gives the
covering stabilizer integral, with the same normalized Haar measure. -/
def CoverStabilizerCosetUnfoldingStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  ∀ (lift : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E),
    IsUnipotentLift π σ _ lift → Continuous Φ →
    (∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e) →
    ∀ e, Integrable (coverStabilizerIntegrand p (iV ≫ q) σ lift w Φ e)
      (stabilizerMeasure F p (iV ≫ q) wA) →
    coverStabilizerIntegral p q iV w (σ := σ) (jV := lift) Φ e =
      coverSubgroupConstantTerm (iV ≫ q) lift (coverStabilizerCosetSum p (iV ≫ q) w σ lift Φ) e

omit hΦP in
set_option maxHeartbeats 1300000 in
theorem coverStabilizerIntegral_eq_constantTerm_cosetSum :
    CoverStabilizerCosetUnfoldingStatement p w (π := π) (σ := σ) Φ q iV := by
  intro lift hlift hΦ hΦP e hint
  classical
  let j' := iV ≫ q
  let A := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j')
  let Γ' := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j')
  let Λ' := stabilizerRationalSubgroup F p j' wA
  have hc := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j'
  let : LocallyCompactSpace A := hc.locallyCompactSpace
  let : PolishSpace A := hc.polishSpace
  have hΓ := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range j')
  have : Countable Γ' := countable_rationalSubgroup _
  let measure := AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range j')
  have : measure.IsMulLeftInvariant := normalizedHaarMeasure_isMulLeftInvariant _
  let s := LeftCosetSpace.fundamentalDomain Γ' hΓ
  have hsm := LeftCosetSpace.measurableSet_fundamentalDomain Γ' hΓ
  have hs := LeftCosetSpace.fundamentalDomain_unique Γ' hΓ
  let r (c : AmbientCosets Γ' Λ') : A := (c.out : Γ')
  have hrΓ : ∀ c, r c ∈ Γ' := fun c => c.out.2
  have hr : ∀ δ ∈ Γ', ∃! c, δ * (r c)⁻¹ ∈ Λ' := fun δ hδ =>
    RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Λ' Γ' δ hδ
  let f (x : A) := Φ ((σ wR)⁻¹ * lift x * e)
  have hfm : Measurable f := by
    change Measurable (fun x : A => Φ ((σ wR)⁻¹ * lift x * e))
    exact (hΦ.comp (((continuous_const (y := (σ wR)⁻¹)).mul hlift.continuous).mul
      (continuous_const (y := e)))).measurable
  have hf : ∀ (a : Λ') (x : A), f (a.val * x) = f x := by
    intro a x
    exact coverStabilizerSlice_mul p j' w hlift Φ hΦP e a x
  have hΛΓ : Λ' ≤ Γ' := inf_le_left
  have hfd := isFundamentalDomain_iUnion_smul hΛΓ hsm hs r hrΓ hr measure
  have hstab : stabilizerMeasure F p j' wA =
      LeftCosetSpace.quotientMeasure Λ' measure (⋃ c, r c • s) :=
    LeftCosetSpace.discreteQuotientMeasure_eq _ _ measure hfd
  have hfin : (∫⁻ v in s, ∑' c, ‖f (r c * v)‖ₑ ∂measure) ≠ ∞ := by
    rw [← lintegral_unfold measure hsm hs r hrΓ hr hfm hf, ← hstab]
    exact hint.hasFiniteIntegral.ne
  obtain ⟨-, -, heq⟩ := integral_unfold measure hsm hs r hrΓ hr hfm hf hfin
  let S := coverStabilizerCosetSum p j' w σ lift Φ
  have hsum (x : A) : (∑' c, f (r c * x)) = S (lift x * e) := by
    change (∑' c : AmbientCosets Γ' Λ', f (r c * x)) =
      ∑' c : AmbientCosets Γ' Λ', Φ ((σ wR)⁻¹ * lift (c.out : A) * (lift x * e))
    simp only [f, r, map_mul, mul_assoc]
  have hSm : Measurable (fun x : A => S (lift x * e)) := by
    simp_rw [← hsum]
    exact Measurable.tsum fun c => hfm.comp (measurable_const_mul _)
  have hSinv (t : Γ') (x : A) : S (lift (t.val * x) * e) = S (lift x * e) := by
    simp only [map_mul, mul_assoc]
    exact coverStabilizerCosetSum_mul_left p j' w hlift Φ hΦP t t.2 _
  simp_rw [hsum] at heq
  unfold coverStabilizerIntegral coverSubgroupConstantTerm
  rw [normalizedRationalQuotientHaarMeasure_eq_quotientMeasure,
    RankinSelbergGlobal.Unfolding.integral_out_eq Γ' hSm hSinv]
  change ∫ x, f x.out ∂stabilizerMeasure F p j' wA = _
  rw [hstab, heq]

end Unfold

end Langlands.Covering.CentralCover
