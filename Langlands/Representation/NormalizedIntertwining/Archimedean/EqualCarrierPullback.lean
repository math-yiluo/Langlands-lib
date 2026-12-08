import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviQuotientShift
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv

/-!
# Meromorphic families on equal induced function spaces

If finer and coarser inductions have the same K-finite scalar functions and their parameter
changes agree on diagonal entries, the corresponding identifications in compact coordinates
are fixed linear maps. They transport meromorphic families along the parameter restriction.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B C : BlockShape N}

/-- The submodule equality identifies induced functions by keeping every value unchanged. -/
def inducedCarrierEquiv {π : Blocks F B} {δ : Blocks F C}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}
    (h : inducedKFinite π s = inducedKFinite δ t) :
    inducedKFinite π s ≃ₗ[ℂ] inducedKFinite δ t :=
  LinearEquiv.ofEq _ _ h

@[simp]
theorem inducedCarrierEquiv_apply_coe {π : Blocks F B} {δ : Blocks F C}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}
    (h : inducedKFinite π s = inducedKFinite δ t) (f : inducedKFinite π s) :
    (inducedCarrierEquiv h f).val = f.val := rfl

/-- An equality of scalar function spaces preserves the compact and Lie algebra actions. -/
theorem inducedCarrierEquiv_mem_intertwiners {π : Blocks F B} {δ : Blocks F C}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}
    (h : inducedKFinite π s = inducedKFinite δ t) :
    (inducedCarrierEquiv h).toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
        (inducedRep δ t) (inducedLie δ t) := by
  refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k f => ?_, fun x f => ?_⟩
  · apply Subtype.ext
    rfl
  · induction x using TensorProduct.inductionOn with
    | tmul z X =>
      apply Subtype.ext
      simp only [LinearEquiv.coe_coe, inducedLie, kFiniteLie_tmul, LinearMap.smul_apply,
        SetLike.val_smul, map_smul, inducedCarrierEquiv_apply_coe, kFiniteDerivative_apply_coe]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem changeExponents_eq_borelFlat {π : Blocks F B} {s t : Fin B.length → ℂ}
    (f : inducedKFinite π s) : (changeExponents B π s t f).val =
      (borelFlatWeight (F := F) (N := N)).flat (singletonParameter B (t - s)) f.val := by
  rw [← blockFlatWeight_flat]
  funext g
  obtain ⟨q, k, rfl⟩ := exists_parabolic_mul_unitary (B := B) g
  have hw : (blockFlatWeight F B).toFun (t - s) (q.val * k.val) =
      FlatSection.leviPower B (t - s) (B.leviProjection F q) := by
    have hq : q.val = (B.unipotentPart F q).1.val * B.leviEmbedding F (B.leviProjection F q) :=
      congrArg Subtype.val ((B.decomposition F).symm_apply_apply q).symm
    have hu : (B.unipotentPart F q).1.val ∈ B.unipotentSubgroup F :=
      ⟨(B.unipotentPart F q).1, (B.unipotentPart F q).2, rfl⟩
    rw [hq]
    exact FlatWeight.toFun_iwasawa _ _ ⟨_, hu⟩ _ k
  have hχ := FlatSection.inducingCharacter_add (F := F) (B := B) s (t - s) (B.leviProjection F q)
  rw [show s + (t - s) = t by abel] at hχ
  simp only [FlatWeight.flat, apply_parabolic_mul_unitary, compactRestriction_changeExponents,
    hw, hχ]
  ring

/-- Equal induced function spaces with the same diagonal parameter changes have a fixed
linear comparison of their compact charts. -/
theorem exists_compactChartMap_of_equal_carriers {ι : Type} [Fintype ι]
    {π : Blocks F B} {δ : Blocks F C}
    (a : (ι → ℂ) → Fin B.length → ℂ) (b : (ι → ℂ) → Fin C.length → ℂ)
    (h : ∀ t, inducedKFinite π (a t) = inducedKFinite δ (b t))
    (hw : ∀ t, singletonParameter B (a t - a 0) = singletonParameter C (b t - b 0)) :
    ∃ L : CompactChart F B →ₗ[ℂ] CompactChart F C, ∀ t (f : inducedKFinite π (a t)),
      L (compactRestriction f) = compactRestriction (inducedCarrierEquiv (h t) f) := by
  let E := compactRestrictionEquivRange π (a 0)
  let L₀ := compactRestriction ∘ₗ (inducedCarrierEquiv (h 0)).toLinearMap ∘ₗ E.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend L₀
  refine ⟨L, fun t f => ?_⟩
  let f₀ := changeExponents B π (a t) (a 0) f
  have hf : changeExponents B π (a 0) (a t) f₀ = f :=
    compactRestriction_injective (a t) (by simp [f₀])
  have he : changeExponents C δ (b 0) (b t) (inducedCarrierEquiv (h 0) f₀) =
      inducedCarrierEquiv (h t) f := by
    apply Subtype.ext
    rw [changeExponents_eq_borelFlat, inducedCarrierEquiv_apply_coe, ← hw t,
      ← changeExponents_eq_borelFlat, hf, inducedCarrierEquiv_apply_coe]
  have hLf : L (compactRestriction f₀) = compactRestriction (inducedCarrierEquiv (h 0) f₀) := by
    have h := LinearMap.congr_fun hL (E f₀)
    simpa [L₀, E, compactRestrictionEquivRange] using h
  rw [← he, compactRestriction_changeExponents, ← hLf]
  simp [f₀]

/-- Transport a pointwise induced map to equal scalar function carriers. -/
def InducedMap.of_equal_carriers {B' C' : BlockShape N} {π : Blocks F B} {δ : Blocks F C}
    {π' : Blocks F B'} {δ' : Blocks F C'}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ} {s' : Fin B'.length → ℂ} {t' : Fin C'.length → ℂ}
    (h : inducedKFinite π s = inducedKFinite δ t) (h' : inducedKFinite δ' t' = inducedKFinite π' s')
    (A : InducedMap δ t δ' t') : InducedMap π s π' s' := by
  refine ⟨(inducedCarrierEquiv h').toLinearMap ∘ₗ A.val ∘ₗ (inducedCarrierEquiv h).toLinearMap, ?_⟩
  obtain ⟨h₁K, h₁L⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (inducedCarrierEquiv_mem_intertwiners h)
  obtain ⟨h₂K, h₂L⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (inducedCarrierEquiv_mem_intertwiners h')
  obtain ⟨hAK, hAL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp A.2
  exact HarishChandraPair.mem_coefficientIntertwiners.mpr
    ⟨fun k f => by rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁K, hAK, h₂K]; rfl,
     fun X f => by rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁L, hAL, h₂L]; rfl⟩

/-- A meromorphic family pulls back along an entire map of parameters when the induced function
spaces agree and their changes of exponents use the same diagonal parameters. -/
theorem MeromorphicFamily.exists_pullback_of_equal_carriers {ι η : Type} [Fintype ι] [Fintype η]
    {B' C' : BlockShape N} {π : Blocks F B} {δ : Blocks F C} {π' : Blocks F B'} {δ' : Blocks F C'}
    {a : (ι → ℂ) → Fin B.length → ℂ} {a' : (ι → ℂ) → Fin B'.length → ℂ}
    {b : (η → ℂ) → Fin C.length → ℂ} {b' : (η → ℂ) → Fin C'.length → ℂ}
    (P : MeromorphicFamily δ δ' b b') (u : (ι → ℂ) → η → ℂ) (hu : Differentiable ℂ u)
    (hadm : ∀ i, IsAdmissibleGKModule (δ' i).gkRep)
    (h : ∀ t, inducedKFinite π (a t) = inducedKFinite δ (b (u t)))
    (h' : ∀ t, inducedKFinite δ' (b' (u t)) = inducedKFinite π' (a' t))
    (hw : ∀ t, singletonParameter B (a t - a 0) = singletonParameter C (b (u t) - b (u 0)))
    (hw' : ∀ t, singletonParameter C' (b' (u t) - b' (u 0)) = singletonParameter B' (a' t - a' 0))
    (hden : ∃ t, P.den (u t) ≠ 0) :
    ∃ Q : MeromorphicFamily π π' a a', Q.den = P.den ∘ u ∧
      ∀ t, Q.num t = (P.num (u t)).of_equal_carriers (h t) (h' t) := by
  obtain ⟨S, hS⟩ := exists_compactChartMap_of_equal_carriers a (b ∘ u) h hw
  obtain ⟨T, hT⟩ := exists_compactChartMap_of_equal_carriers (b' ∘ u) a' h' hw'
  let e := compactRestrictionEquivRange π (a 0)
  obtain ⟨R, hR⟩ := LinearMap.exists_extend e.symm.toLinearMap
  have hR₀ (f : inducedKFinite π (a 0)) : R (compactRestriction f) = f := by
    have he := LinearMap.congr_fun hR (e f)
    simpa [e, compactRestrictionEquivRange] using he
  have hRs (t : ι → ℂ) (f : inducedKFinite π (a t)) :
      S (compactRestriction (R (compactRestriction f))) = S (compactRestriction f) := by
    have he := hR₀ (changeExponents B π (a t) (a 0) f)
    rw [compactRestriction_changeExponents] at he
    rw [he, compactRestriction_changeExponents]
  refine ⟨{ den := P.den ∘ u
            den_differentiable := P.den_differentiable.comp hu
            den_ne_zero := hden
            chartNumerator := fun t => T ∘ₗ P.chartNumerator (u t) ∘ₗ S ∘ₗ compactRestriction ∘ₗ R
            chartNumerator_differentiable := fun φ k m => ?_
            num := fun t => (P.num (u t)).of_equal_carriers (h t) (h' t)
            chart := fun t f => ?_ }, rfl, fun _ => rfl⟩
  · let f := inducedCarrierEquiv (h 0) (R φ)
    have he : S (compactRestriction (R φ)) = compactRestriction f := hS 0 _
    change Differentiable ℂ fun t => T (P.chartNumerator (u t) (S (compactRestriction (R φ)))) k m
    simp only [he]
    obtain ⟨α, _, K, M, V, -, hV⟩ := P.exists_chartNumerator_expansion hadm f
    have hcoef : (fun t => T (P.chartNumerator (u t) (compactRestriction f)) k m) =
        fun t => ∑ j : α, P.chartNumerator (u t) (compactRestriction f) (K j) (M j) * T (V j) k m := by
      funext t
      conv_lhs => rw [hV]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcoef]
    exact Differentiable.fun_sum fun j _ => ((P.chartNumerator_differentiable _ _ _).comp hu).mul_const _
  · change compactRestriction (inducedCarrierEquiv (h' t) ((P.num (u t)).val
        (inducedCarrierEquiv (h t) f))) =
      T (P.chartNumerator (u t) (S (compactRestriction (R (compactRestriction f)))))
    rw [hRs, hS t f]
    exact (hT t ((P.num (u t)).val (inducedCarrierEquiv (h t) f))).symm.trans
      (congrArg T (P.chart (u t) (inducedCarrierEquiv (h t) f)))

end Langlands.NormalizedIntertwining.Archimedean
