import Langlands.Correspondence.Laumon.LocalFourierReflectionTateInvariance
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftProperties
import Langlands.Correspondence.Laumon.EndLisseSlopes

/-!
# Reduction of the slope bound for `F^(0,∞')`

The two composition isomorphisms of Laumon (2.5.6), the rank and Swan conductor of
`F^(0,∞')` of (2.5.5) and the invariance of the local invariants under `W ↦ a^* W(1)` imply that
every slope of `F^(0,∞')(V)` is `< 1` (Laumon 1987, Théorème (2.4.3)(i) b), p. 163).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

/-- The reduction of the slope bound for `F^(0,∞')` to the two composition isomorphisms, the
rank and Swan conductor of `F^(0,∞')` and the invariance of the local invariants under the
reflected Tate twist. -/
def LocalFourierSlopeLessThanOneReductionStatement : Prop :=
  LocalFourierLeftCompositionStatement.{u} → LocalFourierExchangedCompositionStatement.{u} →
    LocalFourierZeroInfinityRankSwanStatement.{u} →
      LocalFourierReflectionTateInvarianceStatement.{u} →
        LocalFourierSlopeLessThanOneStatement.{u}

section Numerics

/-- The numerical step: if a finitely supported family of dimensions `d_μ` has total `r + s`
and weighted total `s`, and its part below `1` has total `r' + s'` and weighted total `s'`, then
`r ≤ r'`, because `μ d_μ ≥ d_μ` for `μ ≥ 1`. -/
theorem le_of_slope_sums (T : Finset ℝ) (d : ℝ → ℕ) {r s r' s' : ℝ}
    (hR : ∑ μ ∈ T, (d μ : ℝ) = r + s) (hS : ∑ μ ∈ T, μ * (d μ : ℝ) = s)
    (hR' : ∑ μ ∈ T, ((if μ < 1 then d μ else 0 : ℕ) : ℝ) = r' + s')
    (hS' : ∑ μ ∈ T, μ * ((if μ < 1 then d μ else 0 : ℕ) : ℝ) = s') : r ≤ r' := by
  have key : ∑ μ ∈ T, ((d μ : ℝ) - ((if μ < 1 then d μ else 0 : ℕ) : ℝ)) ≤
      ∑ μ ∈ T, (μ * (d μ : ℝ) - μ * ((if μ < 1 then d μ else 0 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun μ _ => ?_
    split_ifs with hμ
    · simp
    · have h1 : (1 : ℝ) ≤ μ := not_lt.mp hμ
      have h0 : (0 : ℝ) ≤ d μ := Nat.cast_nonneg _
      push_cast
      nlinarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hR, hS, hR', hS'] at key
  linarith

/-- If the part below `1` of a family of dimensions has the same total, the dimensions vanish
from `1` on. -/
theorem eq_zero_of_slope_sums_eq (T : Finset ℝ) (d : ℝ → ℕ)
    (h : ∑ μ ∈ T, ((if μ < 1 then d μ else 0 : ℕ) : ℝ) = ∑ μ ∈ T, (d μ : ℝ)) :
    ∀ μ ∈ T, 1 ≤ μ → d μ = 0 := by
  have h0 : ∑ μ ∈ T, ((d μ : ℝ) - ((if μ < 1 then d μ else 0 : ℕ) : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  have hnn : ∀ μ ∈ T, 0 ≤ (d μ : ℝ) - ((if μ < 1 then d μ else 0 : ℕ) : ℝ) := fun μ _ => by
    split_ifs <;> simp
  intro μ hμ h1
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 μ hμ
  simp only [show ¬ μ < 1 from not_lt.mpr h1, ↓reduceIte] at this
  exact_mod_cast (by simpa using this : (d μ : ℝ) = 0)

end Numerics

section Core

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Γc" => Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)

/-- The reflected Tate twist keeps the rank, the slope dimensions and the Swan conductor. -/
theorem reflectionTate_invariants (hT : LocalFourierReflectionTateInvarianceStatement.{u})
    (e : FourierEnd) (X : LocalFourierEndLisse k ℓ e) :
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ((localFourierReflectionTateFunctor ℓ e).obj X)).rank =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X).rank ∧
      ∀ μ, endSlopeDim ((localFourierReflectionTateFunctor ℓ e).obj X) μ = endSlopeDim X μ :=
  (hT k ℓ e).2.2 X

/-- Rank and Swan conductor of the value of a lift of `F^(0,∞')`, from Laumon (2.5.5). -/
theorem rank_swan_of_zeroInfinityLift (hR : LocalFourierZeroInfinityRankSwanStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) {S : LocalFourierSystem k}
    {F : LocalFourierEndLisse k ℓ .zero ⥤ LocalFourierEndLisse k ℓ .dualInfinity}
    (hF : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _) F) (V : LocalFourierEndLisse k ℓ .zero) :
    ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (F.obj V)).rank : ℝ) =
        (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).rank +
          ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy V) ∧
      ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy (F.obj V)) =
        ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy V) := by
  have h := hR k ℓ ψ hψ S V
  dsimp only at h
  obtain ⟨Wr, θr, hθr, -, -, hrank, hswan⟩ := h
  obtain ⟨θ, hθ, -⟩ := hF
  let e : FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (F.obj V)) Wr :=
    (hθ V).equiv hθr
  refine ⟨?_, ?_⟩
  · rw [FiniteRepresentation.rank_eq_of_equiv e]
    exact hrank
  · exact (ladicSwan_of_equiv _ (FiniteRepresentation.restrictEquiv _ e)).trans hswan

/-- **The slope bound.** Under the composition isomorphisms of Laumon (2.5.6), the rank and Swan
conductor of (2.5.5) and the invariance of the local invariants under `W ↦ a^* W(1)`, the value
at every input of a lift of `F^(0,∞')` has all slopes `< 1`. -/
theorem endLisseSlopesLessThanOne_of_compositions
    (hR : LocalFourierZeroInfinityRankSwanStatement.{u})
    (hT : LocalFourierReflectionTateInvarianceStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) {S : LocalFourierSystem k}
    {F₁ : LocalFourierEndLisse k ℓ .zero ⥤ LocalFourierEndLisse k ℓ .dualInfinity}
    {G₁ : LocalFourierEndLisse k ℓ .dualInfinity ⥤ LocalFourierEndLisse k ℓ .zero}
    (hF₁ : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _) F₁)
    (hG₁ : IsLocalFourierLisseLift ℓ ψ .infinityZero S (𝟭 _) G₁)
    (η : F₁ ⋙ G₁ ⋙ localFourierReflectionTateFunctor ℓ .zero ≅ 𝟭 _)
    {F₂ : LocalFourierEndLisse k ℓ .zero ⥤ LocalFourierEndLisse k ℓ .dualInfinity}
    {G₂ : LocalFourierSlopeLisse k ℓ ⥤ LocalFourierEndLisse k ℓ .zero}
    (hF₂ : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _) F₂)
    (hG₂ : IsLocalFourierLisseLift ℓ ψ .infinityZero S
      (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) G₂)
    (ε : G₂ ⋙ F₂ ⋙ localFourierReflectionTateFunctor ℓ .dualInfinity ≅
      ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ))
    (V : LocalFourierEndLisse k ℓ .zero) :
    endLisseSlopesLessThanOne k ℓ (F₁.obj V) := by
  -- `W = F(V)` has rank `r + s` and Swan conductor `s`
  obtain ⟨hrkW, hswW⟩ := rank_swan_of_zeroInfinityLift hR hψ hF₁ V
  -- `X = G(W)` has the rank and slopes of `V`, since `a^* X(1) ≅ V`
  let X := G₁.obj (F₁.obj V)
  let eX := fieldMonodromyEquivOfIso ℓ (Ω := endGenericClosure k) (η.app V)
  obtain ⟨hTX₁, hTX₂⟩ := reflectionTate_invariants hT .zero X
  have hrkX : (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X).rank =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).rank :=
    hTX₁.symm.trans (FiniteRepresentation.rank_eq_of_equiv eX)
  have hswX : ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy X) =
      ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy V) :=
    ladicSwan_eq_of_endSlopeDim_eq fun μ => (hTX₂ μ).symm.trans (endSlopeDim_of_equiv eX μ)
  -- the retract `W'` of the slopes `< 1` of `W`
  obtain ⟨W', i, p, hip, hdim⟩ := exists_endLisseSlopeRetract (F₁.obj V) 1
  have hW' : endLisseSlopesLessThanOne k ℓ W' := (endLisseSlopesLessThanOne_iff W').2
    fun μ hμ => by simp only [hdim, show ¬ μ < 1 from not_lt.mpr hμ, ↓reduceIte]
  -- `Y = G(W')` is a retract of `X`
  let Y := G₁.obj W'
  have hYX : Function.Injective
      (lisseStalkMap ℓ (endField k) (endGenericClosure k) (G₁.map i)) := by
    have hc : G₁.map i ≫ G₁.map p = 𝟙 _ := by rw [← G₁.map_comp, hip, G₁.map_id]
    intro x y hxy
    have h := congrArg (lisseStalkMap ℓ (endField k) (endGenericClosure k) (G₁.map p)) hxy
    have hc' := congrArg (lisseStalkMap ℓ (endField k) (endGenericClosure k)) hc
    rw [fieldLisseStalkMap_comp, fieldLisseStalkMap_id] at hc'
    simpa only [← LinearMap.comp_apply, hc', LinearMap.id_apply] using h
  have hrkYX : (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) Y).rank ≤
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X).rank :=
    LinearMap.finrank_le_finrank_of_injective hYX
  -- the exchanged composition: `W' ≅ a'^* F(Y₂)(1)` with `Y₂ = G'(W') ≃ Y`
  obtain ⟨θ₁, hθ₁, -⟩ := hG₁
  obtain ⟨θ₂, hθ₂, -⟩ := hG₂
  let Y₂ := G₂.obj ⟨W', hW'⟩
  let eY : FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) Y₂)
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) Y) :=
    (hθ₂ ⟨W', hW'⟩).equiv (hθ₁ W')
  obtain ⟨hrkZ, hswZ⟩ := rank_swan_of_zeroInfinityLift hR hψ hF₂ Y₂
  let eW' : FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ((localFourierReflectionTateFunctor ℓ .dualInfinity).obj (F₂.obj Y₂)))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W') :=
    fieldMonodromyEquivOfIso ℓ (Ω := endGenericClosure k) (ε.app ⟨W', hW'⟩)
  obtain ⟨hTZ₁, hTZ₂⟩ := reflectionTate_invariants hT .dualInfinity (F₂.obj Y₂)
  have hrkW' : ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W').rank : ℝ) =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) Y).rank +
        ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy Y) := by
    rw [← FiniteRepresentation.rank_eq_of_equiv eW', hTZ₁, hrkZ,
      FiniteRepresentation.rank_eq_of_equiv eY,
      ladicSwan_eq_of_endSlopeDim_eq (endSlopeDim_of_equiv eY)]
  have hswW' : ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy W') =
      ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy Y) := by
    rw [← ladicSwan_eq_of_endSlopeDim_eq (endSlopeDim_of_equiv eW'),
      ladicSwan_eq_of_endSlopeDim_eq hTZ₂, hswZ,
      ladicSwan_eq_of_endSlopeDim_eq (endSlopeDim_of_equiv eY)]
  -- the numerical comparison
  let T := (endSlopeDim_support_finite (F₁.obj V)).toFinset
  have hT₀ : Function.support (endSlopeDim (F₁.obj V)) ⊆ T := fun μ hμ =>
    (Set.Finite.mem_toFinset _).2 hμ
  have hT' : Function.support (endSlopeDim W') ⊆ T := fun μ hμ => hT₀ fun h => hμ (by
    rw [hdim]; split_ifs <;> simp [h])
  have hW'R := rank_eq_sum_endSlopeDim W' hT'
  have hW'S := ladicSwan_eq_sum_endSlopeDim W' hT'
  simp only [hdim] at hW'R hW'S
  have hle : ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).rank : ℝ) ≤
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) Y).rank :=
    le_of_slope_sums T (endSlopeDim (F₁.obj V))
      ((rank_eq_sum_endSlopeDim (F₁.obj V) hT₀).symm.trans hrkW)
      ((ladicSwan_eq_sum_endSlopeDim (F₁.obj V) hT₀).symm.trans hswW)
      (hW'R.symm.trans hrkW') (hW'S.symm.trans hswW')
  -- hence `G(W') → G(W)` is bijective on stalks, and `Y` has the Swan conductor of `V`
  have hrkeq : (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) Y).rank =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X).rank := by
    have : (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).rank ≤
        (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) Y).rank := by
      exact_mod_cast hle
    omega
  have hbij : Function.Bijective
      (lisseStalkMap ℓ (endField k) (endGenericClosure k) (G₁.map i)) :=
    ⟨hYX, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrkeq).1 hYX⟩
  have hswY : ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy Y) =
      ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy V) :=
    (ladicSwan_eq_of_endSlopeDim_eq
      (endSlopeDim_of_equiv (fieldMonodromyEquivOfBijective ℓ (G₁.map i) hbij))).trans hswX
  -- so `W'` has the rank of `W`, and `W` has no slope `≥ 1`
  have hsum : ∑ μ ∈ T, ((if μ < 1 then endSlopeDim (F₁.obj V) μ else 0 : ℕ) : ℝ) =
      ∑ μ ∈ T, (endSlopeDim (F₁.obj V) μ : ℝ) := by
    rw [← hW'R, hrkW', ← rank_eq_sum_endSlopeDim (F₁.obj V) hT₀, hrkW, hswY]
    rw [hrkeq, hrkX]
  refine (endLisseSlopesLessThanOne_iff _).2 fun μ hμ => ?_
  by_cases hμT : μ ∈ T
  · exact eq_zero_of_slope_sums_eq T _ hsum μ hμT hμ
  · by_contra hne
    exact hμT (hT₀ hne)

end Core

/-- **Reduction of the slope bound.** -/
theorem localFourierSlopeLessThanOneReduction :
    LocalFourierSlopeLessThanOneReductionStatement.{u} := by
  intro hL hE hR hT k _ _ ℓ _ _ ψ hψ S V
  obtain ⟨F₁, G₁, hF₁, hG₁, ⟨η⟩⟩ := hL k ℓ ψ hψ S
  obtain ⟨F₂, G₂, hF₂, hG₂, ⟨ε⟩⟩ := hE k ℓ ψ hψ S
  have hslope := endLisseSlopesLessThanOne_of_compositions hR hT hψ hF₁ hG₁ η hF₂ hG₂ ε V
  obtain ⟨θ, hθ, -⟩ := hF₁
  exact ⟨F₁.obj V, θ V, hθ V, hslope⟩

end Langlands.Henniart.Laumon
