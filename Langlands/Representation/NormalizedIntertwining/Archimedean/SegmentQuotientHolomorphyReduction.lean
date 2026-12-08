import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactImageComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactQuotientCancellation
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramPointInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentInversionFactors

/-! # The pointwise segment quotient and holomorphy -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Analysis.SeveralComplex

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F} {a : Fˣ}
  {N : ℕ} {B : BlockShape N} {π : Blocks F B}

private theorem restrict_id {σ : Equiv.Perm (Fin B.length)}
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P) :
    IsRestrictedPresentation (IsNormalizedPresentation S a σ π) id P :=
  ⟨P, hP, continuous_id, dense_ne_zero_of_differentiable P.den_differentiable P.den_ne_zero,
    fun _ => rfl⟩

private theorem restrict_pullback {σ : Equiv.Perm (Fin B.length)}
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P)
    {κ : Type} [Fintype κ] {θ₀ : (κ → ℂ) → Fin B.length → ℂ}
    (hθ₀ : Differentiable ℂ θ₀) (hne : ∃ t, P.den (θ₀ t) ≠ 0) :
    IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ₀
      (P.pullback θ₀ hθ₀ hne) :=
  ⟨P, hP, hθ₀.continuous,
    dense_ne_zero_of_differentiable (P.den_differentiable.comp hθ₀) hne, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The product of two full presentations can be restricted when both factors can. -/
private theorem exists_restrictable_mul
    (hcoc : RestrictedCocycleFor F S) (hden : InversionDenominatorFor F S)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {σ τ : Equiv.Perm (Fin B.length)}
    {κ : Type} [Fintype κ] {θ₀ : (κ → ℂ) → Fin B.length → ℂ}
    (hθ₀ : Differentiable ℂ θ₀)
    {P₁ : MeromorphicFamily π (permutedBlocks σ π) θ₀ (permutedParameter σ ∘ θ₀)}
    {P₂ : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter σ ∘ θ₀)
      (permutedParameter (B := permutedShape B σ) τ ∘ permutedParameter σ ∘ θ₀)}
    (h₁ : IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ₀ P₁)
    (h₂ : IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter σ ∘ θ₀) P₂) :
    ∃ W₀ : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ)),
      IsNormalizedPresentation S a (τ * σ) π W₀ ∧ ∃ t, W₀.den (θ₀ t) ≠ 0 := by
  obtain ⟨P₁₀, h₁₀, -, hd₁, -⟩ := h₁
  obtain ⟨P₂₀, h₂₀, -, hd₂, -⟩ := h₂
  have ho₁ : IsOpen {t | P₁₀.den (θ₀ t) ≠ 0} :=
    isOpen_ne_fun (P₁₀.den_differentiable.comp hθ₀).continuous continuous_const
  obtain ⟨t, ht₁, ht₂⟩ := (hd₁.inter_of_isOpen_left hd₂ ho₁).nonempty
  let W₀ := P₁₀.compPermuted P₂₀ (fun i => (hπ (σ⁻¹ i)).2) ht₁ ht₂
  obtain ⟨R, _, hR, _, _⟩ := hden a N B π hπ (τ * σ)
  have hσ : Differentiable ℂ (permutedParameter (B := B) σ) :=
    differentiable_pi.2 fun i => differentiable_apply (σ.symm i)
  have h₂₀ne : ∃ z, P₂₀.den (permutedParameter σ z) ≠ 0 := ⟨θ₀ t, ht₂⟩
  let R₂ := P₂₀.pullback (permutedParameter σ) hσ h₂₀ne
  have hW₀ : IsNormalizedPresentation S a (τ * σ) π W₀ := by
    apply isNormalizedPresentation_of_cleared_eq hε hR
    intro z
    exact Subtype.ext (hcoc a N B π hπ σ τ (Fin B.length) id P₁₀ R₂ R
      (restrict_id h₁₀) (restrict_pullback h₂₀ hσ h₂₀ne) (restrict_id hR) z)
  exact ⟨W₀, hW₀, t, mul_ne_zero ht₁ ht₂⟩

omit [MeasurableSpace F] in
private theorem range_value_eq {B' : BlockShape N} {π' : Blocks F B'}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {θ' : (κ → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') {t : κ → ℂ} (ht : P.IsRegularAt t) :
    LinearMap.range (P.value t).1 = LinearMap.range (P.num t).1 :=
  LinearMap.range_smul _ _ (inv_ne_zero ht)

omit [MeasurableSpace F] in
private theorem cleared_comp_eq {B' B'' : BlockShape N} {π' : Blocks F B'} {π'' : Blocks F B''}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {θ' : (κ → ℂ) → Fin B'.length → ℂ} {θ'' : (κ → ℂ) → Fin B''.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (R : MeromorphicFamily π' π'' θ' θ'')
    (W U : MeromorphicFamily π π'' θ θ'') {d : (κ → ℂ) → ℂ}
    (hU : U.den = fun t => P.den t * d t)
    (hUcomp : ∀ t f, R.den t • (U.num t).1 f = d t • (R.num t).1 ((P.num t).1 f))
    (hWcomp : ∀ t, W.den t • (R.num t).1.comp (P.num t).1 =
      (P.den t * R.den t) • (W.num t).1) :
    ∀ t, W.den t • U.num t = U.den t • W.num t := by
  refine U.weighted_num_eq_of_nonempty_open W W.den_differentiable U.den_differentiable
    (V := {t | R.den t ≠ 0}) (isOpen_ne_fun R.den_differentiable.continuous continuous_const)
    R.den_ne_zero ?_
  intro t ht
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change W.den t • (U.num t).1 f = U.den t • (W.num t).1 f
  apply smul_right_injective _ ht
  have hWcompf : W.den t • (R.num t).1 ((P.num t).1 f) =
      (P.den t * R.den t) • (W.num t).1 f :=
    LinearMap.congr_fun (hWcomp t) f
  calc
    R.den t • (W.den t • (U.num t).1 f) =
        W.den t • (d t • (R.num t).1 ((P.num t).1 f)) := by
      rw [smul_comm (R.den t), hUcomp]
    _ = d t • ((P.den t * R.den t) • (W.num t).1 f) := by
      rw [smul_comm (W.den t), hWcompf]
    _ = R.den t • (U.den t • (W.num t).1 f) := by
      rw [hU]
      simp only [smul_smul]
      congr 1
      ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The pointwise holomorphy in the segment diagram follows from the restricted
cocycle, the inversion denominator, induced admissibility and segment realization. -/
theorem segmentQuotientHolomorphyFor_of_inputs
    (hcoc : RestrictedCocycleFor F S) (hden : InversionDenominatorFor F S)
    (hadm : InducedAdmissibilityFor F) (hrealize : SegmentRealizationFor F S)
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ))) :
    SegmentQuotientHolomorphyFor F S := by
  intro c m n k π hπ J hJ σ w' s S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₁ H₂ H₃ H₄ H₅ H₆
    hσ hhol₂ hhol₁ hhol₃ hhol₅ himage
  obtain ⟨P₁, h₁, _⟩ := hhol₁
  obtain ⟨P₂, h₂, h₂s⟩ := hhol₂ s
  obtain ⟨P₃, h₃, h₃s⟩ := hhol₃
  obtain ⟨P₅, h₅, h₅s⟩ := hhol₅
  have hπ' : ∀ i, (π' i).IsIrreducibleAdmissible :=
    fun i => hπ ((segmentPosition k).symm (w' i)).1
  have hρ : ∀ i, (ρ i).IsIrreducibleAdmissible := fun i => hπ' (w'.symm i)
  have hwρ : ∀ i, (wρ i).IsIrreducibleAdmissible := fun i => hρ (w.symm i)
  have hwa : ∀ i, IsAdmissibleGKModule (wρ i).gkRep := fun i => (hwρ i).2
  have hva : ∀ i, IsAdmissibleGKModule ((permutedBlocks (B := S₃) σ wρ) i).gkRep :=
    fun i => hwa (σ.symm i)
  have hlam_eq (t : Fin m → ℂ) : lam t = segmentParameter k t := by
    funext j
    change segmentParameter k t (w' (w'.symm j)) = _
    rw [w'.apply_symm_apply]
  have hwlam_eq (t : Fin m → ℂ) : wlam t = reversedSegmentParameter k t := by
    change permutedParameter (B := S₂) w (lam t) = _
    rw [hlam_eq]
    rfl
  have hlam : Differentiable ℂ lam := by
    rw [funext hlam_eq]
    exact differentiable_segmentParameter_reindex k id
  have hwlam : Differentiable ℂ wlam := by
    rw [funext hwlam_eq]
    exact differentiable_segmentParameter_reindex k w.symm
  have hσparam : Differentiable ℂ (permutedParameter (B := S₃) σ) :=
    differentiable_pi.2 fun i => differentiable_apply (σ.symm i)
  have hfinal : Continuous (fun t => permutedParameter (B := S₃) σ (wlam t)) :=
    hσparam.continuous.comp hwlam.continuous
  obtain ⟨P₆₀, d, h₆₀, hd, hden₆⟩ := hden c _ S₃ wρ hwρ σ
  obtain ⟨hne, L, q, hL, hq, hqs, hfactor⟩ :=
    exists_hyperplaneProduct_factor_of_segment_inversions k σ hσ d hd s
  have h₆ne : ∃ t, P₆₀.den (wlam t) ≠ 0 := by
    obtain ⟨t, ht⟩ := hne
    refine ⟨t, ?_⟩
    rw [hden₆, hwlam_eq]
    exact ht
  let P₆ := P₆₀.pullback wlam hwlam h₆ne
  have h₆ : H₆ P₆ := restrict_pullback h₆₀ hwlam h₆ne
  have h₆factor (t : Fin m → ℂ) : P₆.den t = hyperplaneProduct L s t * q t := by
    change P₆₀.den (wlam t) = _
    rw [hden₆, hwlam_eq]
    exact hfactor t
  have h35 := hcoc c _ _ π' hπ' (w * w') σ (Fin m) lam' P₃ P₆ P₅ h₃ h₆ h₅
  have h₂range (E : ∀ t, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t))
      (hE : ∀ t A, IsValueAt H₂ t A → LinearMap.range (E t).1 = LinearMap.range A.1)
      (t : Fin m → ℂ) (P) (hP : H₂ P) (ht : P.IsRegularAt t) :
      LinearMap.range (P.num t).1 = LinearMap.range (E t).1 :=
    (range_value_eq P ht).symm.trans (hE t _ ⟨P, hP, ht, rfl⟩).symm
  have regularQuotient (E : ∀ t, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t))
      (e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃)
      (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
      (hinj : ∀ t, Function.Injective (E t).1)
      (hE : ∀ t A, IsValueAt H₂ t A → LinearMap.range (E t).1 = LinearMap.range A.1) :
      ∃ Q : MeromorphicFamily (B := SJ) J (permutedBlocks (B := S₃) σ wρ) id
        (fun t => permutedParameter (B := S₃) σ (wlam t)), Q.den = q ∧
        ∀ t f, P₆.den t • (Q.num t).1 f = Q.den t • (P₆.num t).1 ((E t).1 f) := by
    have hrange : ∀ t, LinearMap.range (P₃.num t).1 ≤ LinearMap.range (E t).1 := by
      apply P₃.range_le_of_dense hwa E e he
        (dense_ne_zero_of_differentiable P₁.den_differentiable P₁.den_ne_zero)
      intro t ht
      obtain ⟨T, hT, hTs⟩ := hhol₂ t
      have h31 := hcoc c _ _ π' hπ' w' w (Fin m) lam' P₁ T P₃ h₁ hT h₃ t
      rw [← h₂range E hE t T hT hTs]
      rintro _ ⟨f, rfl⟩
      apply ((LinearMap.range (T.num t).1).smul_mem_iff (mul_ne_zero ht hTs)).mp
      have h31f : P₃.den t • (T.num t).1 ((P₁.num t).1 f) =
          (P₁.den t * T.den t) • (P₃.num t).1 f :=
        LinearMap.congr_fun h31 f
      exact h31f ▸ Submodule.smul_mem _ _ ⟨_, rfl⟩
    have hsurj : LinearMap.range (E s).1 ≤ LinearMap.range (P₃.num s).1 := by
      rw [hE s _ ⟨P₂, h₂, h₂s, rfl⟩, ← range_value_eq P₃ h₃s]
      rintro _ ⟨g, rfl⟩
      obtain ⟨f, hf⟩ := himage _ _ ⟨P₂, h₂, h₂s, rfl⟩ ⟨P₃, h₃, h₃s, rfl⟩ g
      exact ⟨f, Subtype.ext hf.symm⟩
    let A : (inducedRep J 0).IntertwiningMap (inducedRep wρ (wlam 0)) :=
      (E 0).1.intertwiningMap_of_isIntertwiningMap _ _
        (HarishChandraPair.mem_coefficientIntertwiners.mp (E 0).2).1
    have hJa : IsAdmissibleGKModule (inducedRep J 0) :=
      (hadm _ S₃ wρ hwa (wlam 0)).of_injective A (hinj 0)
    exact exists_regularQuotient_of_hyperplaneProduct P₃ P₅ P₆ E e he hinj hrange hsurj
      (fun t f => (LinearMap.congr_fun (h35 t) f).symm) h₅s L hL q hq hqs h₆factor
      continuous_id hfinal hJa hwa hva
  constructor
  · obtain ⟨_, E, ⟨e, he⟩, hinj, hE⟩ := hrealize c m n k π hπ J hJ w'
    obtain ⟨Q, hQden, hQ⟩ := regularQuotient E e he hinj hE
    have hQs : Q.den s ≠ 0 := hQden.symm ▸ hqs
    have hrange : ∀ t, LinearMap.range (P₂.num t).1 ≤ LinearMap.range (E t).1 :=
      P₂.range_le_of_dense hwa E e he
        (dense_ne_zero_of_differentiable P₂.den_differentiable P₂.den_ne_zero)
        (fun t ht => (h₂range E hE t P₂ h₂ ht).le)
    obtain ⟨U, hU, A, hA⟩ := P₂.exists_compThroughImage Q E e he hinj hrange hlam.continuous
      hfinal hwa hva s h₂s hQs
    obtain ⟨W₀, hW₀, hWne⟩ := exists_restrictable_mul hcoc hden (hε c) hρ hlam h₂ h₆
    let W := W₀.pullback lam hlam hWne
    have hW : H₄ W := restrict_pullback hW₀ hlam hWne
    have h24 := hcoc c _ S₂ ρ hρ w σ (Fin m) lam P₂ P₆ W h₂ h₆ hW
    have hUcomp (t : Fin m → ℂ) (f : inducedKFinite ρ (lam t)) :
        P₆.den t • (U.num t).1 f = Q.den t • (P₆.num t).1 ((P₂.num t).1 f) := by
      calc
        _ = P₆.den t • (Q.num t).1 ((A t).1 f) :=
          congrArg (P₆.den t • ·) (hA t f).2
        _ = Q.den t • (P₆.num t).1 ((E t).1 ((A t).1 f)) := hQ t ((A t).1 f)
        _ = _ := congrArg (fun v => Q.den t • (P₆.num t).1 v) (hA t f).1
    have hUW := cleared_comp_eq P₂ P₆ W U hU hUcomp h24
    refine ⟨U, ⟨W₀, hW₀, hlam.continuous, ?_, hUW⟩, ?_⟩
    · exact dense_ne_zero_of_differentiable W.den_differentiable W.den_ne_zero
    · change U.den s ≠ 0
      rw [hU]
      exact mul_ne_zero h₂s hQs
  · rintro E ⟨e, he⟩ hinj hE
    obtain ⟨Q, hQden, hQ⟩ := regularQuotient E e he hinj hE
    have hQs : Q.den s ≠ 0 := hQden.symm ▸ hqs
    exact ⟨Q, ⟨P₆, h₆, fun t f => congrArg Subtype.val (hQ t f)⟩, hQs⟩

/-- The reduction of pointwise segment quotient holomorphy over the real and
complex fields to the four archimedean inputs. -/
def SegmentQuotientHolomorphyReductionStatement : Prop :=
  RestrictedCocycleStatement → InversionDenominatorStatement → InducedAdmissibility →
    SegmentRealizationStatement → SegmentQuotientHolomorphyStatement

theorem segmentQuotientHolomorphy_of_inputs : SegmentQuotientHolomorphyReductionStatement := by
  intro hcoc hden hadm hrealize
  exact ⟨segmentQuotientHolomorphyFor_of_inputs hcoc.1 hden.1 hadm.1 hrealize.1
      realPairEpsilon_differentiable,
    segmentQuotientHolomorphyFor_of_inputs hcoc.2 hden.2 hadm.2 hrealize.2
      complexPairEpsilon_differentiable⟩

end Langlands.NormalizedIntertwining.Archimedean
