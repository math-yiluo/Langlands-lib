import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleReduction

/-! # Factorization through the archimedean discrete series segment image -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

section CompactPicture

variable {F : Type} [RCLike F] {N : ℕ} {B C D T : BlockShape N}
  {π : Blocks F B} {ρ : Blocks F C} {J : Blocks F D} {τ : Blocks F T}
  {ι : Type} [Fintype ι]
  {θπ : (ι → ℂ) → Fin B.length → ℂ} {θρ : (ι → ℂ) → Fin C.length → ℂ}
  {θJ : (ι → ℂ) → Fin D.length → ℂ} {θτ : (ι → ℂ) → Fin T.length → ℂ}

private theorem differentiable_chartNumerator_comp_linear
    (P : MeromorphicFamily π ρ θπ θρ) (Q : MeromorphicFamily J τ θJ θτ)
    (hadm : ∀ i, IsAdmissibleGKModule (ρ i).gkRep)
    (L : CompactChart F C →ₗ[ℂ] CompactChart F D) {s : ι → ℂ}
    (f : inducedKFinite π (θπ s)) (k : unitaryCompact F N) (m : T.Levi F) :
    Differentiable ℂ fun t => Q.chartNumerator t (L (P.chartNumerator t (compactRestriction f)))
      k m := by
  obtain ⟨W, hW, hP⟩ := P.exists_finiteDimensional_chartNumerator_range B hadm (θπ s) f
  let _ : FiniteDimensional ℂ W := hW
  let U : CompactChart F C →ₗ[ℂ] ((unitaryCompact F N × C.Levi F) → ℂ) :=
    { toFun := Function.uncurry
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨I, _, p, b, _, hb⟩ := RealLeviProducts.exists_interp (W.map U)
  let g (t : ι → ℂ) := P.chartNumerator t (compactRestriction f)
  have hg (t : ι → ℂ) : g t = ∑ j, g t (p j).1 (p j).2 • Function.curry (b j) := by
    have h := hb (U (g t)) (Submodule.mem_map_of_mem (hP t))
    funext k' m'
    simpa only [Finset.sum_apply, Pi.smul_apply, U, LinearMap.coe_mk, AddHom.coe_mk,
      Function.uncurry, Function.curry] using congrFun h (k', m')
  have he (t : ι → ℂ) : Q.chartNumerator t (L (g t)) k m =
      ∑ j, g t (p j).1 (p j).2 * Q.chartNumerator t (L (Function.curry (b j))) k m := by
    conv_lhs => rw [hg t]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change Differentiable ℂ (fun t => Q.chartNumerator t (L (g t)) k m)
  rw [funext he]
  exact Differentiable.fun_sum fun j _ =>
    (P.chartNumerator_differentiable (compactRestriction f) (p j).1 (p j).2).mul
      (Q.chartNumerator_differentiable (L (Function.curry (b j))) k m)

private theorem den_smul_value_apply
    (P : MeromorphicFamily π ρ θπ θρ) {t : ι → ℂ} (ht : P.IsRegularAt t)
    (f : inducedKFinite π (θπ t)) : P.den t • (P.value t).1 f = (P.num t).1 f := by
  change P.den t • ((P.den t)⁻¹ • (P.num t).1 f) = _
  exact smul_inv_smul₀ ht _

set_option maxHeartbeats 4000000 in
/-- A cleared cocycle factors through an image realized by a fixed compact-chart map.
The composite through that image and the total arrow agree at their regular values. -/
private theorem value_factorization_of_cleared_comp
    (P : MeromorphicFamily π ρ θπ θρ) (R : MeromorphicFamily ρ τ θρ θτ)
    (A : MeromorphicFamily π τ θπ θτ) (Q : MeromorphicFamily J τ θJ θτ)
    (E : ∀ t, InducedMap J (θJ t) ρ (θρ t))
    (e : CompactChart F D →ₗ[ℂ] CompactChart F C)
    (he : ∀ t h, compactRestriction ((E t).1 h) = e (compactRestriction h))
    (hadm : ∀ i, IsAdmissibleGKModule (ρ i).gkRep)
    (hrange : ∀ t, P.IsRegularAt t → LinearMap.range (P.value t).1 ≤ LinearMap.range (E t).1)
    (hcoc : ∀ t, A.den t • (R.num t).1.comp (P.num t).1 = (P.den t * R.den t) • (A.num t).1)
    (hQ : ∀ t h, R.den t • (Q.num t).1 h = Q.den t • (R.num t).1 ((E t).1 h))
    (s : ι → ℂ) (hE : Function.Injective (E s).1)
    (hp : P.IsRegularAt s) (ha : A.IsRegularAt s) (hq : Q.IsRegularAt s)
    (f : inducedKFinite π (θπ s)) (h : inducedKFinite J (θJ s))
    (hfh : (E s).1 h = (P.value s).1 f) :
    (Q.value s).1 h = (A.value s).1 f := by
  let i : inducedKFinite J (θJ s) →ₗ[ℂ] CompactChart F C := compactRestriction.comp (E s).1
  have hi : Function.Injective i :=
    (compactRestriction_injective (π := ρ) (θρ s)).comp hE
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  let L : CompactChart F C →ₗ[ℂ] CompactChart F D := compactRestriction.comp M
  have hL (t : ι → ℂ) (v : inducedKFinite J (θJ t)) :
      L (compactRestriction ((E t).1 v)) = compactRestriction v := by
    let v₀ := changeExponents D J (θJ t) (θJ s) v
    have hv₀ : compactRestriction v₀ = compactRestriction v :=
      compactRestriction_changeExponents D J (θJ t) (θJ s) v
    have hv : i v₀ = compactRestriction ((E t).1 v) := by
      change compactRestriction ((E s).1 v₀) = _
      rw [he, he, hv₀]
    rw [← hv]
    change compactRestriction (M (i v₀)) = _
    rw [show M (i v₀) = v₀ from LinearMap.congr_fun hM v₀, hv₀]
  let g (t : ι → ℂ) := P.chartNumerator t (compactRestriction f)
  let U : Set (ι → ℂ) := {t | P.den t ≠ 0} ∩ {t | R.den t ≠ 0}
  have hU : Dense U := Dense.inter_of_isOpen_right
    (dense_ne_zero_of_differentiable P.den_differentiable P.den_ne_zero)
    (dense_ne_zero_of_differentiable R.den_differentiable R.den_ne_zero)
    (isOpen_ne_fun R.den_differentiable.continuous continuous_const)
  have hcleared (k : unitaryCompact F N) (m : T.Levi F) :
      A.den s * Q.chartNumerator s (L (g s)) k m =
        (Q.den s * P.den s) * A.chartNumerator s (compactRestriction f) k m := by
    let l (t : ι → ℂ) := A.den t * Q.chartNumerator t (L (g t)) k m
    let r (t : ι → ℂ) := (Q.den t * P.den t) * A.chartNumerator t (compactRestriction f) k m
    have hl : Continuous l := A.den_differentiable.continuous.mul
      (differentiable_chartNumerator_comp_linear P Q hadm L f k m).continuous
    have hr : Continuous r :=
      (Q.den_differentiable.continuous.mul P.den_differentiable.continuous).mul
        (A.chartNumerator_differentiable (compactRestriction f) k m).continuous
    have heq : U ⊆ {t | l t = r t} := by
      rintro t ⟨htP, htR⟩
      let fₜ := changeExponents B π (θπ s) (θπ t) f
      have hfₜ : compactRestriction fₜ = compactRestriction f :=
        compactRestriction_changeExponents B π (θπ s) (θπ t) f
      obtain ⟨v, hv⟩ := hrange t htP (LinearMap.mem_range_self (P.value t).1 fₜ)
      let hₜ := P.den t • v
      have hhₜ : (E t).1 hₜ = (P.num t).1 fₜ := by
        change (E t).1 (P.den t • v) = _
        rw [map_smul, hv, den_smul_value_apply P htP]
      have hgₜ : compactRestriction ((P.num t).1 fₜ) = g t := by
        rw [P.chart, hfₜ]
      have hLift : L (g t) = compactRestriction hₜ := by
        rw [← hgₜ, ← hhₜ, hL]
      have hc : A.den t • (R.num t).1 ((E t).1 hₜ) =
          (P.den t * R.den t) • (A.num t).1 fₜ := by
        rw [hhₜ]
        exact LinearMap.congr_fun (hcoc t) fₜ
      have hcomp : A.den t • (Q.num t).1 hₜ = (Q.den t * P.den t) • (A.num t).1 fₜ := by
        apply smul_right_injective _ htR
        change R.den t • (A.den t • (Q.num t).1 hₜ) =
          R.den t • ((Q.den t * P.den t) • (A.num t).1 fₜ)
        rw [smul_comm (R.den t) (A.den t), hQ, smul_comm (A.den t) (Q.den t), hc]
        simp only [smul_smul]
        ac_rfl
      have heval := congrArg (fun x => compactRestriction x k m) hcomp
      change l t = r t
      simpa only [l, r, hLift, map_smul, Q.chart, A.chart, hfₜ,
        Pi.smul_apply, smul_eq_mul] using heval
    exact closure_minimal heq (isClosed_eq hl hr) (hU s)
  have hgₛ : L (g s) = compactRestriction (P.den s • h) := by
    have hnum : (P.num s).1 f = (E s).1 (P.den s • h) := by
      rw [map_smul, hfh, den_smul_value_apply P hp]
    change L (P.chartNumerator s (compactRestriction f)) = _
    rw [← P.chart, hnum, hL]
  have hnum : A.den s • (Q.num s).1 (P.den s • h) = (Q.den s * P.den s) • (A.num s).1 f := by
    apply compactRestriction_injective (π := τ) (θτ s)
    funext k m
    simpa only [hgₛ, map_smul compactRestriction, Q.chart, A.chart, Pi.smul_apply, smul_eq_mul]
      using hcleared k m
  have hvalues : A.den s • (Q.num s).1 h = Q.den s • (A.num s).1 f := by
    apply smul_right_injective _ hp
    change P.den s • (A.den s • (Q.num s).1 h) = P.den s • (Q.den s • (A.num s).1 f)
    rw [smul_comm (P.den s) (A.den s), ← map_smul, hnum, smul_smul, mul_comm (P.den s)]
  rw [← den_smul_value_apply Q hq h, ← den_smul_value_apply A ha f,
    smul_comm (Q.den s) (A.den s)] at hvalues
  exact smul_right_injective _ hq (smul_right_injective _ ha hvalues)

end CompactPicture

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- The factorization in MW §I.8 (i) over one archimedean field, given the restricted cocycle
identity of MW §I.1 (1). -/
theorem discreteSeriesSegmentQuotientFactorizationFor_of_restrictedCocycle
    (hcoc : RestrictedCocycleFor F S) : DiscreteSeriesSegmentQuotientFactorizationFor F S := by
  intro c m n k π hπ x J hJ σ w' μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂ H₄ H₆
    E hchart hE hrange HN s _ _ _ A₂ A₄ Aσ h₂ h₄ hσ f h hfh
  obtain ⟨e, he⟩ := hchart
  obtain ⟨P₂, hP₂, hp, rfl⟩ := h₂
  obtain ⟨P₄, hP₄, ha, rfl⟩ := h₄
  obtain ⟨Q, hQ, hq, rfl⟩ := hσ
  obtain ⟨P₆, hP₆, hcomp⟩ := hQ
  have hρ : ∀ j, (ρ j).IsIrreducibleAdmissible := fun j => (hπ _).1
  have hρw : ∀ j, IsAdmissibleGKModule (wρ j).gkRep := fun j => (hρ _).2
  have hC := hcoc c _ S₂ ρ hρ w σ (Fin m) lam P₂ P₆ P₄ hP₂ hP₆ hP₄
  have hr t (ht : P₂.IsRegularAt t) :
      LinearMap.range (P₂.value t).1 ≤ LinearMap.range (E t).1 :=
    (hrange t (P₂.value t) ⟨P₂, hP₂, ht, rfl⟩).ge
  have hcomp' (t) (g) : P₆.den t • (Q.num t).1 g = Q.den t • (P₆.num t).1 ((E t).1 g) :=
    Subtype.ext (hcomp t g)
  exact congrArg Subtype.val <|
    value_factorization_of_cleared_comp P₂ P₆ P₄ Q E e he hρw hr hC hcomp' s (hE s)
      hp ha hq f h (Subtype.ext hfh)

/-- The factorization through the discrete series segment image for both archimedean fields
follows from the restricted normalized cocycle. -/
theorem discreteSeriesSegmentQuotientFactorization_of_restrictedCocycle
    (hcoc : RestrictedCocycleStatement) : DiscreteSeriesSegmentQuotientFactorizationStatement :=
  ⟨discreteSeriesSegmentQuotientFactorizationFor_of_restrictedCocycle hcoc.1,
    discreteSeriesSegmentQuotientFactorizationFor_of_restrictedCocycle hcoc.2⟩

/-- The square through the discrete series segment image in MW §I.8 (i) over ℝ and ℂ. -/
theorem discreteSeriesSegmentQuotientFactorization :
    DiscreteSeriesSegmentQuotientFactorizationStatement :=
  discreteSeriesSegmentQuotientFactorization_of_restrictedCocycle
    (restrictedCocycle_of_normalizedCocycle normalizedCocycle)

end Langlands.NormalizedIntertwining.Archimedean
