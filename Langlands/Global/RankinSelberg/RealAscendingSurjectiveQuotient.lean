import Langlands.Global.RankinSelberg.RealBlockSmoothSection
import Langlands.Global.RankinSelberg.RealPrincipalSeriesSmoothQuotient

/-! # Smooth surjectivity of the real ascending character presentation -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open DerivativeSmoothVectors RealPrincipalSeries

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

/-- A continuous full-group map onto the genuine smooth model, also onto on
its compact-finite part. -/
def SurjectiveSmoothStandardQuotient (r : ℕ) (ds es : List RealBlock) : Prop :=
  let J := matrixModel ℝ (r + 1)
  let R₁ := representation (n := r + 1) ds
  let R₂ := representation (n := r + 1) es
  ∃ T : DerivativeSmoothVectors J R₁ →L[ℂ] DerivativeSmoothVectors J R₂,
    Function.Surjective T ∧
    (∀ g v, T (DerivativeSmoothVectors.representation J R₁ g v) =
      DerivativeSmoothVectors.representation J R₂ g (T v)) ∧
    ∀ f : Automorphic.realStandardKFinite (r + 1) es,
      ∃ f' : Automorphic.realStandardKFinite (r + 1) ds,
        T (compactFiniteEquiv ds f').val = (compactFiniteEquiv es f).val

variable {r : ℕ}

local notation "I" => matrixModel ℝ (r + 1)
local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ
local notation:max "S" ds:max => realStandardModule (r + 1) ds
local notation:max "R" ds:max => representation (n := r + 1) ds
local notation:max "D" ds:max => DerivativeSmoothVectors I (R ds)
local notation:max "V" ds:max => Automorphic.realStandardKFinite (r + 1) ds
local notation:max "act" ds:max => DerivativeSmoothVectors.representation I (R ds)
local notation:max "coord" ds:max => derivativeCoordinates I (R ds)
local notation:max "dR" ds:max => operator I (R ds)

namespace SurjectiveSmoothStandardQuotient

protected theorem trans {ds es fs : List RealBlock}
    (h₁ : SurjectiveSmoothStandardQuotient r ds es)
    (h₂ : SurjectiveSmoothStandardQuotient r es fs) : SurjectiveSmoothStandardQuotient r ds fs := by
  obtain ⟨T, hTs, hT, hT₀⟩ := h₁
  obtain ⟨L, hLs, hL, hL₀⟩ := h₂
  refine ⟨L.comp T, hLs.comp hTs, fun g v => ?_, fun f => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, hT, hL]
  · obtain ⟨q, hq⟩ := hL₀ f
    obtain ⟨p, hp⟩ := hT₀ q
    exact ⟨p, by simp only [ContinuousLinearMap.comp_apply, hp, hq]⟩

protected theorem refl (r : ℕ) (ds : List RealBlock) : SurjectiveSmoothStandardQuotient r ds ds :=
  ⟨ContinuousLinearMap.id ℂ _, Function.surjective_id, fun _ _ => rfl, fun f => ⟨f, rfl⟩⟩

/-- Equal scalar standard spaces identify the entire genuine smooth carriers. -/
protected theorem of_eq {ds es : List RealBlock} (he : S ds = S es) :
    SurjectiveSmoothStandardQuotient r ds es := by
  let e := Submodule.inclusion he.le
  let T : D ds →ₗ[ℂ] D es := (derivativeEquiv es).toLinearMap.comp
    (e.comp (derivativeEquiv ds).symm.toLinearMap)
  have hT (f : S ds) : T (derivativeEquiv ds f) = derivativeEquiv es (e f) := by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hTd (X : M) (v : D ds) : T (dR ds X v) = dR es X (T v) := by
    obtain ⟨f, rfl⟩ := (derivativeEquiv ds).surjective v
    rw [← derivativeEquiv_differentiate, hT, hT, ← derivativeEquiv_differentiate]
    congr 1
  have hcoord (Xs : List M) (v : D ds) : (coord es (T v) Xs).val = (coord ds v Xs).val := by
    induction Xs using List.reverseRecOn generalizing v with
    | nil =>
      obtain ⟨f, rfl⟩ := (derivativeEquiv ds).surjective v
      simp only [hT, derivativeCoordinates_apply, iteratedLieDerivative_nil,
        toSmooth_derivativeEquiv, embed_val]
      ext k
      rfl
    | append_singleton Xs X ih =>
      rw [← derivativeCoordinates_operator, ← derivativeCoordinates_operator, ← hTd]
      exact ih (dR ds X v)
  have hc : Continuous T := by
    apply (isEmbedding_derivativeCoordinates I (R es)).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro Xs
    apply continuous_induced_rng.mpr
    change Continuous (fun v => (coord es (T v) Xs).val)
    simp_rw [hcoord]
    exact continuous_subtype_val.comp (derivativeCLM I (R ds) Xs).continuous
  refine ⟨⟨T, hc⟩, ?_, fun g v => ?_, fun f => ?_⟩
  · intro v
    obtain ⟨f, rfl⟩ := (derivativeEquiv es).surjective v
    exact ⟨derivativeEquiv ds ⟨f.val, he.ge f.property⟩, hT _⟩
  · obtain ⟨f, rfl⟩ := (derivativeEquiv ds).surjective v
    change T (act ds g (derivativeEquiv ds f)) = act es g (T (derivativeEquiv ds f))
    rw [← derivativeEquiv_translate, hT, hT, ← derivativeEquiv_translate]
    congr 1
  · let f₀ : V ds := ⟨f.val, he.ge f.property.1, f.property.2⟩
    refine ⟨f₀, ?_⟩
    simp only [compactFiniteEquiv_val]
    change T (derivativeEquiv ds _) = derivativeEquiv es _
    rw [hT]
    rfl

end SurjectiveSmoothStandardQuotient

private abbrev highParity (d : ComplexCharacterData) : Fin 2 :=
  RealGammaReflection.positionParity d.weight.natAbs

private abbrev low (d : ComplexCharacterData) : RealCharacterData := RealInducedCharacter.cb d 0
private abbrev high (d : ComplexCharacterData) : RealCharacterData := RealInducedCharacter.ca d (highParity d)

private theorem ascendingExpand_cons (b : RealBlock) (ds : List RealBlock) :
    ascendingExpand (b :: ds) = ascendingExpand [b] ++ ascendingExpand ds := by
  simp only [ascendingExpand, ascendingCharacters, List.flatMap_cons, List.flatMap_nil,
    List.map_append, List.append_nil]

private theorem quotient_ascendingSingleton (pre post : List RealBlock)
    (b : RealBlock) (hr : realRank (pre ++ [b] ++ post) = r + 1) :
    SurjectiveSmoothStandardQuotient r (pre ++ ascendingExpand [b] ++ post) (pre ++ [b] ++ post) := by
  cases b with
  | character c => exact SurjectiveSmoothStandardQuotient.refl r _
  | induced d =>
    have hshape : ascendingExpand [RealBlock.induced d] =
        (if d.weight = 0 then [RealBlock.character (high d), RealBlock.character (low d)]
          else [RealBlock.character (low d), RealBlock.character (high d)]) := by
      simp only [ascendingExpand, ascendingCharacters, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change ((if d.weight = 0 then [high d, low d] else [low d, high d]).map RealBlock.character) = _
      split_ifs <;> rfl
    by_cases hw : d.weight = 0
    · have he : ascendingExpand [RealBlock.induced d] = realBlockExpand (.induced d) := by
        have hp : highParity d = (1 : Fin 2) := by
          change RealGammaReflection.positionParity d.weight.natAbs = _
          rw [hw, Int.natAbs_zero]
          rfl
        rw [hshape]
        simp only [hw, hp, ite_true, realBlockExpand, RealInducedCharacter.ca, RealInducedCharacter.cb,
          RealInducedCharacter.aExp, RealInducedCharacter.bExp, Int.natAbs_zero,
          Nat.cast_zero, zero_div, add_zero, sub_zero]
      rw [he]
      apply SurjectiveSmoothStandardQuotient.of_eq
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (realStandardModule_append_expand (r + 1) pre post (.induced d)).symm
    · rw [hshape, ite_eq_right hw]
      have hp : ((highParity d).val + (0 : Fin 2).val) % 2 = (d.weight.natAbs + 1) % 2 := by
        change ((RealGammaReflection.positionParity d.weight.natAbs).val + (0 : Fin 2).val) % 2 = _
        rw [RealGammaReflection.positionParity, Fin.val_add]
        change ((d.weight.natAbs % 2 + 1) % 2 + 0) % 2 = (d.weight.natAbs + 1) % 2
        omega
      have hw' := Int.natAbs_pos.mpr hw
      obtain ⟨Q, sectionMap, hS, hQ, _, hS₀⟩ :=
        realBlockSmoothTailSection r pre post d (highParity d) 0 hr hw' hp
      refine ⟨Q, fun v => ⟨sectionMap v, hS v⟩, hQ, fun f => ?_⟩
      refine ⟨RealBlockFrobeniusMap.blockFrobMap (RealInducedCharacter.data_tailInv hr hw' hp) f, ?_⟩
      rw [← hS₀ f]
      exact hS _

private theorem quotient_ascendingAux (r : ℕ) :
    ∀ (ds pre post : List RealBlock), realRank (pre ++ ds ++ post) = r + 1 →
      SurjectiveSmoothStandardQuotient r (pre ++ ascendingExpand ds ++ post) (pre ++ ds ++ post)
  | [], pre, post, _ => SurjectiveSmoothStandardQuotient.refl r _
  | b :: ds, pre, post, hr => by
    let pre' := pre ++ ascendingExpand [b]
    have hr' : realRank (pre' ++ ds ++ post) = r + 1 := by
      simpa only [pre', realRank_append, realRank_ascendingExpand, realRank_cons, realRank_nil,
        add_zero, add_assoc] using hr
    have hs := quotient_ascendingAux r ds pre' post hr'
    have hb := quotient_ascendingSingleton (r := r) pre (ds ++ post) b
      (by simpa only [List.cons_append, List.append_assoc, List.nil_append] using hr)
    have h := hs.trans (by simpa only [pre', List.append_assoc] using hb)
    rw [ascendingExpand_cons b ds]
    simpa only [pre', List.append_assoc, List.cons_append, List.nil_append] using h

/-- The ascending character presentation surjects onto the whole genuine smooth
standard module, including a compact-finite lift for each compact-finite vector. -/
def RealAscendingSurjectiveQuotientStatement : Prop :=
  ∀ (r : ℕ) (ds : List RealBlock), realRank ds = r + 1 →
    SurjectiveSmoothStandardQuotient r (ascendingExpand ds) ds

theorem realAscendingSurjectiveQuotient : RealAscendingSurjectiveQuotientStatement := by
  intro r ds hr
  simpa using quotient_ascendingAux r ds [] [] (by simpa using hr)

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
