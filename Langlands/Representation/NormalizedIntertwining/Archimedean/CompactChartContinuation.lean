import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockFlatWeight
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformFlat
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer

/-! Lift entire scalar continuations to a new presentation, using an admissible family
with the same numerator up to scalar on an open set. -/

noncomputable section

open Matrix
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N}

private theorem changeExponents_eq_flat {π : Blocks F B} {s t : Fin B.length → ℂ}
    (f : inducedKFinite π s) : (changeExponents B π s t f).val =
      (blockFlatWeight F B).flat (t - s) f.val := by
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

private theorem changeExponents_comp {π : Blocks F B} {r s t : Fin B.length → ℂ}
    (f : inducedKFinite π r) :
    changeExponents B π s t (changeExponents B π r s f) = changeExponents B π r t f :=
  compactRestriction_injective t (by simp)

private theorem changeExponents_id {π : Blocks F B} {t : Fin B.length → ℂ}
    (f : inducedKFinite π t) : changeExponents B π t t f = f :=
  compactRestriction_injective t (by simp)

private theorem changeExponents_rep {π : Blocks F B} {s t : Fin B.length → ℂ}
    (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) :
    changeExponents B π s t (inducedRep π s k f) = inducedRep π t k (changeExponents B π s t f) := by
  apply Subtype.ext
  funext g
  change (changeExponents B π s t (inducedRep π s k f)).val g =
    (changeExponents B π s t f).val (g * Unitary.toUnits k)
  rw [changeExponents_eq_flat, changeExponents_eq_flat]
  unfold FlatWeight.flat
  rw [FlatWeight.apply_mul_compact _ _ _ (show Unitary.toUnits k ∈ unitaryCompact F N from k.2)]
  rfl

private theorem changeExponents_injective {π : Blocks F B} {s t : Fin B.length → ℂ} :
    Function.Injective (changeExponents B π s t) := by
  intro f w h
  apply compactRestriction_injective s
  simpa only [compactRestriction_changeExponents] using congrArg compactRestriction h

private def flatLie (π : Blocks F B) (t : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F) :
    Module.End ℂ (inducedKFinite π 0) :=
  changeExponents B π t 0 ∘ₗ inducedLie π t (1 ⊗ₜ X) ∘ₗ changeExponents B π 0 t

private theorem flatLie_apply (π : Blocks F B) (t : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F)
    (f : inducedKFinite π 0) (g : Langlands.GeneralLinear N F) :
    (flatLie π t X f).val g = rightDerivative (matrixModel F N) X f.val g +
      (∑ l, t l * rightDerivative (matrixModel F N) X
        (fun h => ((blockFlatWeight F B).L l h : ℂ)) g) * f.val g := by
  have hwt : (blockFlatWeight F B).toFun (-t) g * (blockFlatWeight F B).toFun t g = 1 := by
    rw [← FlatWeight.toFun_add, neg_add_cancel, FlatWeight.toFun_zero]
  simp only [flatLie, LinearMap.comp_apply, changeExponents_eq_flat, zero_sub, sub_zero, inducedLie,
    kFiniteLie_one_tmul_apply_coe]
  rw [FlatWeight.flat, FlatWeight.rightDerivative_flat _ _ f.2.1.1, ← mul_assoc, hwt, one_mul]

private def flatLieCorrection (π : Blocks F B) (X : Matrix (Fin N) (Fin N) F) (l : Fin B.length) :
    Module.End ℂ (inducedKFinite π 0) :=
  flatLie π (Pi.single l 1) X - flatLie π 0 X

private theorem flatLie_affine (π : Blocks F B) (t : Fin B.length → ℂ)
    (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π 0) :
    flatLie π t X f = flatLie π 0 X f + ∑ l, t l • flatLieCorrection π X l f := by
  apply Subtype.ext
  funext g
  have hc (l : Fin B.length) : (flatLieCorrection π X l f).val g =
      rightDerivative (matrixModel F N) X (fun h => ((blockFlatWeight F B).L l h : ℂ)) g * f.val g := by
    simp [flatLieCorrection, flatLie_apply, Pi.single_apply]
  simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, flatLie_apply π t, flatLie_apply π 0,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hc, Finset.sum_mul, mul_assoc]

variable {π : Blocks F B} {π' : Blocks F B'}

/-- For each fixed zero-exponent K-finite input, compact group point, and target Levi
point, the scalar-weighted numerator coefficient has an entire continuation from `C`. -/
def MeromorphicFamily.HasEntireCompactContinuationOn
    {θ' : (Fin B.length → ℂ) → Fin B'.length → ℂ}
    (U : MeromorphicFamily π π' id θ') (C : Set (Fin B.length → ℂ))
    (a : (Fin B.length → ℂ) → ℂ) : Prop :=
  ∀ (f : inducedKFinite π 0) (k : unitaryCompact F N) (m : B'.Levi F),
    ∃ G : (Fin B.length → ℂ) → ℂ, Differentiable ℂ G ∧
      ∀ t ∈ C, G t = a t * U.chartNumerator t (compactRestriction f) k m

set_option maxHeartbeats 1200000 in
/-- Entire continuation of the weighted compact chart from a nonempty open set gives
a new meromorphic family for admissible target blocks and a coordinatewise entire
target exponent map. The supplied entire denominator must be nonzero somewhere.
The new numerator agrees with the prescribed multiple on the open set. -/
theorem MeromorphicFamily.exists_of_compactChartContinuation
    {θ' : (Fin B.length → ℂ) → Fin B'.length → ℂ} (hθ' : ∀ j, Differentiable ℂ (fun t => θ' t j))
    (U : MeromorphicFamily π π' id θ') (hadm : ∀ j, IsAdmissibleGKModule (π' j).gkRep)
    {C : Set (Fin B.length → ℂ)} (hC : IsOpen C) (hCne : C.Nonempty)
    {den : (Fin B.length → ℂ) → ℂ} (hden : Differentiable ℂ den) (hden₀ : ∃ t, den t ≠ 0)
    (a : (Fin B.length → ℂ) → ℂ)
    (hcoef : U.HasEntireCompactContinuationOn C a) :
    ∃ P : MeromorphicFamily π π' id θ', P.den = den ∧ ∀ t ∈ C, P.num t = a t • U.num t := by
  classical
  let e := LinearEquiv.curry ℂ ℂ (unitaryCompact F N) (B'.Levi F)
  let A (t : Fin B.length → ℂ) :=
    e.symm.toLinearMap ∘ₗ (a t • U.chartNumerator t) ∘ₗ (compactRestriction (π := π) (s := 0))
  obtain ⟨Φ, hΦ, hΦC⟩ := exists_entire_extension A hC hCne fun f (km : unitaryCompact F N × B'.Levi F) =>
    hcoef f km.1 km.2
  let T (t : Fin B.length → ℂ) := e.toLinearMap ∘ₗ Φ t
  have hTd (f : inducedKFinite π 0) (k : unitaryCompact F N) (m : B'.Levi F) :
      Differentiable ℂ (fun t => T t f k m) := hΦ f (k, m)
  have hTC (t : Fin B.length → ℂ) (ht : t ∈ C) (f : inducedKFinite π 0) :
      T t f = a t • U.chartNumerator t (compactRestriction f) := by
    change e (Φ t f) = _
    rw [hΦC t ht]
    exact e.apply_symm_apply _
  let c' := compactRestriction (π := π') (s := 0)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range c')
  let pr' := LinearMap.linearProjOfIsCompl Q c' (compactRestriction_injective 0) hQ
  have hpr' (w : inducedKFinite π' 0) : pr' (c' w) = w :=
    LinearMap.linearProjOfIsCompl_apply_left Q c' (compactRestriction_injective 0) hQ w
  let T₀ (t : Fin B.length → ℂ) := pr' ∘ₗ T t
  have hexp (f : inducedKFinite π 0) :
      ∃ (κ : Type) (_ : Fintype κ) (k : κ → unitaryCompact F N) (m : κ → B'.Levi F)
        (E : κ → CompactChart F B'), (∀ j, E j ∈ LinearMap.range c') ∧
        ∀ t, T t f = ∑ j, T t f (k j) (m j) • E j := by
    obtain ⟨κ, hκ, k, m, E, hEs, hUexp⟩ := U.exists_chartNumerator_expansion hadm f
    have hle : Submodule.span ℂ (Set.range fun t => U.chartNumerator t (compactRestriction f)) ≤
        LinearMap.range c' := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      refine ⟨changeExponents B' π' (θ' t) 0 ((U.num t).1 (changeExponents B π 0 t f)), ?_⟩
      change compactRestriction (changeExponents B' π' (θ' t) 0 _) = _
      rw [compactRestriction_changeExponents, U.chart]
      exact congrArg (U.chartNumerator t) (compactRestriction_changeExponents B π 0 t f)
    refine ⟨κ, hκ, k, m, E, fun j => hle (hEs j), fun t => ?_⟩
    funext k' m'
    have he := Langlands.Analysis.eq_of_differentiable_eqOn_open (hTd f k' m')
      (Differentiable.fun_sum fun j _ => (hTd f (k j) (m j)).mul_const (E j k' m')) hC hCne
      (fun r hr => by
        simp only [hTC r hr, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrArg (fun φ : CompactChart F B' => a r * φ k' m') (hUexp r))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he t
  have hT₀ (t : Fin B.length → ℂ) (f : inducedKFinite π 0) : c' (T₀ t f) = T t f := by
    obtain ⟨κ, hκ, k, m, E, hE, h⟩ := hexp f
    have hmem : T t f ∈ LinearMap.range c' := by
      rw [h t]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hE j))
    obtain ⟨w, hw⟩ := hmem
    change c' (pr' (T t f)) = T t f
    rw [← hw, hpr']
  have hT₀d (Λ : inducedKFinite π' 0 →ₗ[ℂ] ℂ) (f : inducedKFinite π 0) :
      Differentiable ℂ (fun t => Λ (T₀ t f)) := by
    obtain ⟨κ, hκ, k, m, E, _, h⟩ := hexp f
    have he (t : Fin B.length → ℂ) : Λ (T₀ t f) =
        ∑ j, T t f (k j) (m j) * Λ (pr' (E j)) := by
      change Λ (pr' (T t f)) = _
      conv_lhs => rw [h t, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [funext he]
    exact Differentiable.fun_sum fun j _ => (hTd f (k j) (m j)).mul_const _
  let num (t : Fin B.length → ℂ) :=
    changeExponents B' π' 0 (θ' t) ∘ₗ T₀ t ∘ₗ changeExponents B π t 0
  have hnum_chart (t : Fin B.length → ℂ) (f : inducedKFinite π t) :
      compactRestriction (num t f) = T t (changeExponents B π t 0 f) := by
    simp only [num, LinearMap.comp_apply, compactRestriction_changeExponents]
    exact hT₀ _ _
  have hnumC (t : Fin B.length → ℂ) (ht : t ∈ C) : num t = a t • (U.num t).1 := by
    ext f : 1
    apply compactRestriction_injective (θ' t)
    simp only [hnum_chart, hTC t ht, LinearMap.smul_apply, compactRestriction_changeExponents, map_smul]
    exact congrArg (fun φ : CompactChart F B' => a t • φ) (U.chart t f).symm
  have htransport (t : Fin B.length → ℂ) (f : inducedKFinite π 0) :
      num t (changeExponents B π 0 t f) = changeExponents B' π' 0 (θ' t) (T₀ t f) := by
    simp [num, changeExponents_comp, changeExponents_id]
  have hT₀K (t : Fin B.length → ℂ) (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π 0) :
      T₀ t (inducedRep π 0 k f) = inducedRep π' 0 k (T₀ t f) := by
    apply Subtype.ext
    funext g
    let ev : inducedKFinite π' 0 →ₗ[ℂ] ℂ := LinearMap.proj g ∘ₗ (inducedKFinite π' 0).subtype
    have he := Langlands.Analysis.eq_of_differentiable_eqOn_open (hT₀d ev (inducedRep π 0 k f))
      (hT₀d (ev ∘ₗ inducedRep π' 0 k) f) hC hCne (fun r hr => by
        change ev (T₀ r (inducedRep π 0 k f)) = ev (inducedRep π' 0 k (T₀ r f))
        apply congrArg ev
        apply changeExponents_injective (t := θ' r)
        rw [changeExponents_rep k (T₀ r f), ← htransport r (inducedRep π 0 k f), ← htransport r f,
          hnumC r hr, changeExponents_rep]
        simp only [LinearMap.smul_apply, map_smul]
        exact congrArg (fun v : inducedKFinite π' (θ' r) => a r • v)
          ((HarishChandraPair.mem_coefficientIntertwiners.mp (U.num r).2).1 k
            (changeExponents B π 0 r f)))
    exact congrFun he t
  have hT₀L (t : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π 0) :
      T₀ t (flatLie π t X f) = flatLie π' (θ' t) X (T₀ t f) := by
    apply Subtype.ext
    funext g
    let ev : inducedKFinite π' 0 →ₗ[ℂ] ℂ := LinearMap.proj g ∘ₗ (inducedKFinite π' 0).subtype
    have hLf (r : Fin B.length → ℂ) : ev (T₀ r (flatLie π r X f)) =
        ev (T₀ r (flatLie π 0 X f)) + ∑ j, r j * ev (T₀ r (flatLieCorrection π X j f)) := by
      rw [flatLie_affine π r X f]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
    have hL : Differentiable ℂ (fun r => ev (T₀ r (flatLie π r X f))) := by
      simp only [hLf]
      exact (hT₀d ev _).add (Differentiable.fun_sum fun j _ => (differentiable_apply j).mul (hT₀d ev _))
    have hRf (r : Fin B.length → ℂ) : ev (flatLie π' (θ' r) X (T₀ r f)) =
        ev (flatLie π' 0 X (T₀ r f)) + ∑ j, θ' r j * ev (flatLieCorrection π' X j (T₀ r f)) := by
      rw [flatLie_affine π' (θ' r) X (T₀ r f)]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
    have hR : Differentiable ℂ (fun r => ev (flatLie π' (θ' r) X (T₀ r f))) := by
      simp only [hRf]
      exact (hT₀d (ev ∘ₗ flatLie π' 0 X) f).add
        (Differentiable.fun_sum fun j _ => (hθ' j).mul (hT₀d (ev ∘ₗ flatLieCorrection π' X j) f))
    have he := Langlands.Analysis.eq_of_differentiable_eqOn_open hL hR hC hCne (fun r hr => by
      apply congrArg ev
      apply changeExponents_injective (t := θ' r)
      rw [← htransport]
      simp only [flatLie, LinearMap.comp_apply, changeExponents_comp, changeExponents_id]
      rw [← htransport, hnumC r hr]
      simp only [LinearMap.smul_apply, map_smul]
      exact congrArg (fun v : inducedKFinite π' (θ' r) => a r • v)
        ((HarishChandraPair.mem_coefficientIntertwiners.mp (U.num r).2).2 (1 ⊗ₜ X)
          (changeExponents B π 0 r f)))
    exact congrFun he t
  have hnumK (t : Fin B.length → ℂ) (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π t) :
      num t (inducedRep π t k f) = inducedRep π' (θ' t) k (num t f) := by
    simp only [num, LinearMap.comp_apply, changeExponents_rep, hT₀K]
  have hnumL (t : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π t) :
      num t (inducedLie π t (1 ⊗ₜ X) f) = inducedLie π' (θ' t) (1 ⊗ₜ X) (num t f) := by
    let f₀ := changeExponents B π t 0 f
    have hf : changeExponents B π 0 t f₀ = f := by simp [f₀, changeExponents_comp, changeExponents_id]
    have h := congrArg (changeExponents B' π' 0 (θ' t)) (hT₀L t X f₀)
    simpa only [flatLie, LinearMap.comp_apply, hf, changeExponents_comp, changeExponents_id, num, f₀] using h
  obtain ⟨Q₀, hQ₀⟩ := Submodule.exists_isCompl (LinearMap.range (compactRestriction (π := π) (s := 0)))
  let pr := LinearMap.linearProjOfIsCompl Q₀ (compactRestriction (π := π) (s := 0))
    (compactRestriction_injective 0) hQ₀
  have hpr (f : inducedKFinite π 0) : pr (compactRestriction f) = f :=
    LinearMap.linearProjOfIsCompl_apply_left Q₀ _ (compactRestriction_injective 0) hQ₀ f
  refine ⟨{ den := den, den_differentiable := hden, den_ne_zero := hden₀
            chartNumerator := fun t => T t ∘ₗ pr
            chartNumerator_differentiable := fun φ k m => hTd (pr φ) k m
            num := fun t => ⟨num t, mem_coefficientIntertwiners_of_real _ (hnumK t) (hnumL t)⟩
            chart := fun t f => ?_ }, rfl, fun t ht => Subtype.ext (hnumC t ht)⟩
  change inducedKFinite π t at f
  change compactRestriction (num t f) = T t (pr (compactRestriction f))
  rw [hnum_chart, ← compactRestriction_changeExponents B π t 0 f, hpr]

/-- The normalized presentation from entire compact continuation recovers each
continued scalar coefficient in its numerator chart at every parameter. -/
theorem exists_normalizedPresentation_of_compactChartContinuation [MeasurableSpace F]
    {S : ParameterSystem F} {a : Fˣ} {σ : Equiv.Perm (Fin B.length)}
    {U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {ds : Fin B.length → List S.Param} (hds : IsBlockParameters S π ds)
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U)
    (hadm : ∀ j, IsAdmissibleGKModule ((permutedBlocks σ π) j).gkRep)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {C : Set (Fin B.length → ℂ)} (hC : IsOpen C) (hCne : C.Nonempty)
    {den : (Fin B.length → ℂ) → ℂ} (hden : Differentiable ℂ den)
    {s : Fin B.length → ℂ} (hs : den s ≠ 0) {b : (Fin B.length → ℂ) → ℂ}
    (hcoef : U.HasEntireCompactContinuationOn C b)
    (hb : ∀ t ∈ C, (normalizingNumerator S σ ds t * U.den t) * b t =
      den t * normalizingDenominator S σ ds a t) :
    ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π P ∧ P.den = den ∧
      ∀ (f : inducedKFinite π 0) k m (G : (Fin B.length → ℂ) → ℂ),
        Differentiable ℂ G →
        (∀ t ∈ C, G t = b t * U.chartNumerator t (compactRestriction f) k m) →
        ∀ t, P.chartNumerator t (compactRestriction f) k m = G t := by
  have hσ (j : Fin (permutedShape B σ).length) : Differentiable ℂ (fun t => permutedParameter σ t j) :=
    differentiable_apply (σ⁻¹ j)
  obtain ⟨P, hPden, hPC⟩ :=
    U.exists_of_compactChartContinuation (B' := permutedShape B σ) hσ hadm hC hCne hden ⟨s, hs⟩ b hcoef
  refine ⟨P, ⟨ds, U, hds, hU, ?_⟩, hPden, ?_⟩
  · apply P.weighted_num_eq_of_nonempty_open U
      ((normalizingNumerator_differentiable σ ds).mul U.den_differentiable)
      (P.den_differentiable.mul (normalizingDenominator_differentiable σ ds a hε)) hC hCne
    intro t ht
    rw [hPC t ht, smul_smul]
    simp only [Pi.mul_apply, hb t ht, hPden]
  · intro f k m G hG hGC
    have he := Langlands.Analysis.eq_of_differentiable_eqOn_open
      (P.chartNumerator_differentiable (compactRestriction f) k m) hG hC hCne
      (fun t ht => by
        let ft := changeExponents B π 0 t f
        have h := LinearMap.congr_fun (congrArg Subtype.val (hPC t ht)) ft
        have hc : compactRestriction ((P.num t).1 ft) k m =
            compactRestriction (b t • (U.num t).1 ft) k m :=
          congrArg (fun v => compactRestriction v k m) h
        rw [map_smul, P.chart, U.chart] at hc
        simpa only [Pi.smul_apply, smul_eq_mul, id_eq, ft, compactRestriction_changeExponents,
          hGC t ht] using hc)
    exact congrFun he

/-- With a self-dually measured unnormalized presentation, compatible block parameters,
admissible target blocks, and entire epsilon factors, entire compact continuation with
the cleared normalization identity on a nonempty open set gives holomorphy where the
prescribed entire denominator is nonzero. -/
theorem normalizedHolomorphicAt_of_compactChartContinuation [MeasurableSpace F]
    {S : ParameterSystem F} {a : Fˣ} {σ : Equiv.Perm (Fin B.length)}
    {U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {ds : Fin B.length → List S.Param} (hds : IsBlockParameters S π ds)
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U)
    (hadm : ∀ j, IsAdmissibleGKModule ((permutedBlocks σ π) j).gkRep)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {C : Set (Fin B.length → ℂ)} (hC : IsOpen C) (hCne : C.Nonempty)
    {den : (Fin B.length → ℂ) → ℂ} (hden : Differentiable ℂ den)
    {s : Fin B.length → ℂ} (hs : den s ≠ 0) {b : (Fin B.length → ℂ) → ℂ}
    (hcoef : U.HasEntireCompactContinuationOn C b)
    (hb : ∀ t ∈ C, (normalizingNumerator S σ ds t * U.den t) * b t =
      den t * normalizingDenominator S σ ds a t) :
    IsNormalizedHolomorphicAt S a σ π s := by
  obtain ⟨P, hP, hPden, _⟩ :=
    exists_normalizedPresentation_of_compactChartContinuation hds hU hadm hε hC hCne hden hs hcoef hb
  refine ⟨P, hP, ?_⟩
  rwa [MeromorphicFamily.IsRegularAt, hPden]

end Langlands.NormalizedIntertwining.Archimedean
