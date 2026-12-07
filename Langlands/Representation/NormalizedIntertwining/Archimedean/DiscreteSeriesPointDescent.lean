import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer

/-!
# Composition through the segment embedding

If the numerator of the reversal lands in the segment embedding, it can be
lifted along the embedding before applying the operator on the coarse source.
In the compact picture a fixed linear map performs the lift. The product
denominator is nonzero wherever the two factors are regular.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B C D A : BlockShape N}
  {π : Blocks F B} {ρ : Blocks F C} {δ : Blocks F D} {J : Blocks F A}
  {ι : Type} [Fintype ι]
  {θ : (ι → ℂ) → Fin B.length → ℂ} {ψ : (ι → ℂ) → Fin C.length → ℂ}
  {η : (ι → ℂ) → Fin D.length → ℂ} {ζ : (ι → ℂ) → Fin A.length → ℂ}

/-- Precompose a meromorphic presentation by a family with a fixed map of compact charts. -/
def MeromorphicFamily.precompFixedChart (P : MeromorphicFamily ρ δ ψ η)
    (E : ∀ t, InducedMap J (ζ t) ρ (ψ t))
    (e : CompactChart F A →ₗ[ℂ] CompactChart F C)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) :
    MeromorphicFamily J δ ζ η where
  den := P.den
  den_differentiable := P.den_differentiable
  den_ne_zero := P.den_ne_zero
  chartNumerator t := (P.chartNumerator t).comp e
  chartNumerator_differentiable φ := P.chartNumerator_differentiable (e φ)
  num t := HarishChandraPair.coefficientIntertwinersComp (E t) (P.num t)
  chart t f := by
    change compactRestriction ((P.num t).1 ((E t).1 f)) = P.chartNumerator t (e (compactRestriction f))
    rw [P.chart, he]

private theorem differentiable_chartComposition
    (P : MeromorphicFamily π ρ θ ψ) (Q : MeromorphicFamily J δ ζ η)
    (hadm : ∀ i, IsAdmissibleGKModule (ρ i).gkRep)
    (L : CompactChart F C →ₗ[ℂ] CompactChart F A)
    {u : Fin B.length → ℂ} (f : inducedKFinite π u)
    (k : unitaryCompact F N) (m : D.Levi F) :
    Differentiable ℂ fun t =>
      Q.chartNumerator t (L (P.chartNumerator t (compactRestriction f))) k m := by
  obtain ⟨V, hV, hP⟩ := P.exists_finiteDimensional_chartNumerator_range B hadm u f
  let g (t : ι → ℂ) := P.chartNumerator t (compactRestriction f)
  let U : CompactChart F C →ₗ[ℂ] ((unitaryCompact F N × C.Levi F) → ℂ) :=
    { toFun := Function.uncurry
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨I, _, p, b, _, hb⟩ := RealLeviProducts.exists_interp (V.map U)
  have hg (t : ι → ℂ) : g t = ∑ j, g t (p j).1 (p j).2 • Function.curry (b j) := by
    have h := hb (U (g t)) (Submodule.mem_map_of_mem (hP t))
    funext k' m'
    have h' := congrFun h (k', m')
    simp only [Finset.sum_apply, Pi.smul_apply] at h' ⊢
    exact h'
  have he (t : ι → ℂ) :
      Q.chartNumerator t (L (g t)) k m =
        ∑ j, g t (p j).1 (p j).2 * Q.chartNumerator t (L (Function.curry (b j))) k m := by
    conv_lhs => rw [hg t]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change Differentiable ℂ (fun t => Q.chartNumerator t (L (g t)) k m)
  rw [funext he]
  exact Differentiable.fun_sum fun j _ =>
    (P.chartNumerator_differentiable (compactRestriction f) (p j).1 (p j).2).mul
      (Q.chartNumerator_differentiable (L (Function.curry (b j))) k m)

private def liftInducedMap {u : Fin B.length → ℂ} {v : Fin C.length → ℂ}
    {z : Fin A.length → ℂ} (P : InducedMap π u ρ v) (E : InducedMap J z ρ v)
    (hE : Function.Injective E.1)
    (L : inducedKFinite ρ v →ₗ[ℂ] inducedKFinite J z)
    (hL : ∀ f, E.1 (L (P.1 f)) = P.1 f) : InducedMap π u J z :=
  ⟨L.comp P.1, by
    obtain ⟨hPK, hPL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp P.2
    obtain ⟨hEK, hEL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp E.2
    refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩
    · intro k f
      apply hE
      simp only [LinearMap.comp_apply, hEK, hL]
      exact hPK k f
    · intro x f
      apply hE
      simp only [LinearMap.comp_apply, hEL, hL]
      exact hPL x f⟩

set_option maxHeartbeats 2400000 in
/-- Compose two presentations through an injective family with a fixed compact chart, when
the first numerator takes values in that family. The lift is unique on its image. -/
theorem exists_regular_composition_through_embedding
    (P : MeromorphicFamily π ρ θ ψ) (Q : MeromorphicFamily J δ ζ η)
    (hadm : ∀ i, IsAdmissibleGKModule (ρ i).gkRep)
    (E : ∀ t, InducedMap J (ζ t) ρ (ψ t))
    (e : CompactChart F A →ₗ[ℂ] CompactChart F C)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hE : ∀ t, Function.Injective (E t).1)
    (hRange : ∀ t, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1)
    {s : ι → ℂ} (hPs : P.IsRegularAt s) (hQs : Q.IsRegularAt s) :
    ∃ (W : MeromorphicFamily π δ θ η)
      (T : ∀ t, InducedMap π (θ t) J (ζ t)),
      W.IsRegularAt s ∧ W.den = (fun t => P.den t * Q.den t) ∧
      (∀ t, (W.num t).1 = (Q.num t).1.comp (T t).1) ∧
      ∀ t, (E t).1.comp (T t).1 = (P.num t).1 := by
  let R : inducedKFinite π (θ s) →ₗ[ℂ] CompactChart F B := compactRestriction
  let U : inducedKFinite J (ζ s) →ₗ[ℂ] CompactChart F A := compactRestriction
  let U' : inducedKFinite ρ (ψ s) →ₗ[ℂ] CompactChart F C := compactRestriction
  obtain ⟨R', hR'⟩ := R.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective (θ s)))
  obtain ⟨L, hL⟩ := (U'.comp (E s).1).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((compactRestriction_injective (ψ s)).comp (hE s)))
  let lift (t : ι → ℂ) : inducedKFinite ρ (ψ t) →ₗ[ℂ] inducedKFinite J (ζ t) :=
    (changeExponents A J (ζ s) (ζ t)).comp (L.comp compactRestriction)
  have hlift (t : ι → ℂ) (f : inducedKFinite J (ζ t)) : lift t ((E t).1 f) = f := by
    have hchart : compactRestriction ((E t).1 f) =
        U' ((E s).1 (changeExponents A J (ζ t) (ζ s) f)) := by
      change compactRestriction ((E t).1 f) = compactRestriction
        ((E s).1 (changeExponents A J (ζ t) (ζ s) f))
      rw [he, he, compactRestriction_changeExponents]
    apply compactRestriction_injective (ζ t)
    change compactRestriction (changeExponents A J (ζ s) (ζ t)
      (L (compactRestriction ((E t).1 f)))) = compactRestriction f
    rw [compactRestriction_changeExponents, hchart]
    have h := LinearMap.congr_fun hL (changeExponents A J (ζ t) (ζ s) f)
    change L (U' ((E s).1 (changeExponents A J (ζ t) (ζ s) f))) =
      changeExponents A J (ζ t) (ζ s) f at h
    rw [h, compactRestriction_changeExponents]
  have hnum (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      (E t).1 (lift t ((P.num t).1 f)) = (P.num t).1 f := by
    obtain ⟨g, hg⟩ := hRange t ⟨f, rfl⟩
    rw [← hg, hlift]
  let T (t : ι → ℂ) := liftInducedMap (P.num t) (E t) (hE t) (lift t) (hnum t)
  let W : MeromorphicFamily π δ θ η := by
    refine {
      den := fun t => P.den t * Q.den t
      den_differentiable := P.den_differentiable.mul Q.den_differentiable
      den_ne_zero := ⟨s, mul_ne_zero hPs hQs⟩
      num := fun t => HarishChandraPair.coefficientIntertwinersComp (T t) (Q.num t)
      chartNumerator := fun t =>
        (Q.chartNumerator t).comp ((U.comp L).comp ((P.chartNumerator t).comp (R.comp R')))
      chartNumerator_differentiable := ?_
      chart := ?_ }
    · intro φ k m
      exact differentiable_chartComposition P Q hadm (U.comp L) (R' φ) k m
    · intro t f
      have hR : R (R' (compactRestriction f)) = compactRestriction f := by
        have h := compactRestriction_changeExponents B π (θ t) (θ s) f
        change R (changeExponents B π (θ t) (θ s) f) = compactRestriction f at h
        rw [← h]
        exact congrArg R (LinearMap.congr_fun hR' _)
      change compactRestriction ((Q.num t).1 (lift t ((P.num t).1 f))) =
        Q.chartNumerator t (U (L (P.chartNumerator t (R (R' (compactRestriction f))))))
      rw [Q.chart, hR, ← P.chart]
      exact congrArg (Q.chartNumerator t) (compactRestriction_changeExponents A J _ _ _)
  refine ⟨W, T, mul_ne_zero hPs hQs, rfl, fun _ => rfl, ?_⟩
  intro t
  exact LinearMap.ext (hnum t)

/-- Replacing a restricted numerator and denominator by a presentation with the same
cleared family preserves the witness for restriction. -/
private theorem isRestrictedPresentation_of_cleared
    {κ : Type} [Fintype κ]
    {x : (κ → ℂ) → Fin B.length → ℂ} {y : (κ → ℂ) → Fin D.length → ℂ}
    {IsP : MeromorphicFamily π δ x y → Prop} {u : (ι → ℂ) → κ → ℂ}
    (hu : Differentiable ℂ u)
    {P R : MeromorphicFamily π δ (fun t => x (u t)) (fun t => y (u t))}
    (hR : IsRestrictedPresentation IsP u R)
    (h : ∀ t, R.den t • P.num t = P.den t • R.num t) :
    IsRestrictedPresentation IsP u P := by
  obtain ⟨U, hU, hcont, hdense, hRU⟩ := hR
  let V := U.pullback u hu hdense.nonempty
  refine ⟨U, hU, hcont, hdense, ?_⟩
  change ∀ t, V.den t • P.num t = P.den t • V.num t
  apply P.weighted_num_eq_of_den_smul_eq V R V.den_differentiable P.den_differentiable
  intro t
  have hr : V.den t • R.num t = R.den t • V.num t := hRU t
  calc
    R.den t • (V.den t • P.num t) = V.den t • (R.den t • P.num t) := smul_comm _ _ _
    _ = V.den t • (P.den t • R.num t) := by rw [h t]
    _ = P.den t • (V.den t • R.num t) := smul_comm _ _ _
    _ = P.den t • (R.den t • V.num t) := by rw [hr]
    _ = R.den t • (P.den t • V.num t) := smul_comm _ _ _

private theorem composition_through_embedding_cleared
    {P : MeromorphicFamily π ρ θ ψ} {Q : MeromorphicFamily J δ ζ η}
    {R W : MeromorphicFamily π δ θ η} {U : MeromorphicFamily ρ δ ψ η}
    {E : ∀ t, InducedMap J (ζ t) ρ (ψ t)}
    {T : ∀ t, InducedMap π (θ t) J (ζ t)}
    (hW : W.den = (fun t => P.den t * Q.den t))
    (hWnum : ∀ t, (W.num t).1 = (Q.num t).1.comp (T t).1)
    (hT : ∀ t, (E t).1.comp (T t).1 = (P.num t).1)
    (hQ : ∀ t f, U.den t • (Q.num t).1 f = Q.den t • (U.num t).1 ((E t).1 f))
    (hC : ∀ t, R.den t • (U.num t).1.comp (P.num t).1 = (P.den t * U.den t) • (R.num t).1) :
    ∀ t, R.den t • W.num t = W.den t • R.num t := by
  refine W.weighted_num_eq_of_nonempty_open R R.den_differentiable W.den_differentiable
    (V := {t | U.den t ≠ 0}) (isOpen_ne_fun U.den_differentiable.continuous continuous_const)
    U.den_ne_zero ?_
  intro t ht
  apply smul_right_injective _ ht
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change U.den t • (R.den t • (W.num t).1 f) =
    U.den t • (W.den t • (R.num t).1 f)
  have hTf : (E t).1 ((T t).1 f) = (P.num t).1 f := LinearMap.congr_fun (hT t) f
  have hCf : R.den t • (U.num t).1 ((P.num t).1 f) =
      (P.den t * U.den t) • (R.num t).1 f := LinearMap.congr_fun (hC t) f
  rw [hWnum, LinearMap.comp_apply, smul_comm (U.den t) (R.den t), hQ, hTf,
    smul_comm (R.den t) (Q.den t), hCf, hW]
  simp only [smul_smul]
  congr 1
  ring

variable [MeasurableSpace F] {S : ParameterSystem F} {c : Fˣ}

set_option maxHeartbeats 2400000 in
private theorem restrictedNormalized_cleared_eq
    (hC : RestrictedCocycleFor F S) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (w : Equiv.Perm (Fin B.length)) (hθ : Differentiable ℂ θ)
    {P R : MeromorphicFamily π (permutedBlocks w π) θ (fun t => permutedParameter w (θ t))}
    (hP : IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ P)
    (hR : IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ R) :
    ∀ t, R.den t • P.num t = P.den t • R.num t := by
  have hparams : ∃ ds, IsBlockParameters S π ds := by
    obtain ⟨_, ⟨ds, _, hds, _, _⟩, _⟩ := hP
    exact ⟨ds, hds⟩
  obtain ⟨ds, hds⟩ := hparams
  let I := (identityPresentation π).pullback θ hθ ⟨0, one_ne_zero⟩
  have hI : IsRestrictedPresentation (IsNormalizedPresentation S c 1 π) θ I :=
    ⟨identityPresentation π, identityPresentation_isNormalized S c π hds, hθ.continuous,
      dense_ne_zero_of_differentiable I.den_differentiable I.den_ne_zero, fun _ => rfl⟩
  intro t
  have hc := hC c N B π hπ 1 w ι θ I P R hI hP hR t
  apply Subtype.ext
  change R.den t • (P.num t).1 = (1 * P.den t) • (R.num t).1 at hc
  change R.den t • (P.num t).1 = P.den t • (R.num t).1
  simpa only [one_mul] using hc

private theorem reversalNumerator_range_le
    (hC : RestrictedCocycleFor F S) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (w : Equiv.Perm (Fin B.length)) (hθ : Differentiable ℂ θ)
    {P : MeromorphicFamily π (permutedBlocks w π) θ (fun t => permutedParameter w (θ t))}
    (hP : IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ P)
    (hreg : ∀ t, IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t)
    (E : ∀ t, InducedMap J (ζ t) (permutedBlocks w π) (permutedParameter w (θ t)))
    (hImage : ∀ t A, IsValueAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t A →
      LinearMap.range (E t).1 = LinearMap.range A.1) :
    ∀ t, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1 := by
  intro t
  obtain ⟨R, hR, hRt⟩ := hreg t
  rw [hImage t (R.value t) ⟨R, hR, hRt, rfl⟩]
  rintro _ ⟨f, rfl⟩
  have h := restrictedNormalized_cleared_eq hC hπ w hθ hP hR t
  have hf : R.den t • (P.num t).1 f = P.den t • (R.num t).1 f :=
    LinearMap.congr_fun (congrArg Subtype.val h) f
  refine ⟨P.den t • f, ?_⟩
  change (R.den t)⁻¹ • (R.num t).1 (P.den t • f) = (P.num t).1 f
  rw [map_smul, ← hf, inv_smul_smul₀ hRt]

set_option maxHeartbeats 2400000 in
/-- With an everywhere regular first arrow, regularity after restricting the second
arrow to the image of the first gives regularity of the product arrow. -/
theorem restrictedHolomorphicAt_of_composition_through_embedding
    (hC : RestrictedCocycleFor F S) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (w σ : Equiv.Perm (Fin B.length)) (hθ : Differentiable ℂ θ)
    (hreg : ∀ t, IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t)
    (E : ∀ t, InducedMap J (ζ t) (permutedBlocks w π) (permutedParameter w (θ t)))
    (e : CompactChart F A →ₗ[ℂ] CompactChart F (permutedShape B w))
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hE : ∀ t, Function.Injective (E t).1)
    (hImage : ∀ t A, IsValueAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t A →
      LinearMap.range (E t).1 = LinearMap.range A.1)
    {R : MeromorphicFamily π (permutedBlocks (σ * w) π) θ
      (fun t => permutedParameter (σ * w) (θ t))}
    (hR : IsRestrictedPresentation (IsNormalizedPresentation S c (σ * w) π) θ R)
    {U : MeromorphicFamily (permutedBlocks w π) (permutedBlocks (σ * w) π)
      (fun t => permutedParameter w (θ t)) (fun t => permutedParameter (σ * w) (θ t))}
    (hU : IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape B w) σ (permutedBlocks w π))
      (fun t => permutedParameter w (θ t)) U)
    {Q : MeromorphicFamily J (permutedBlocks (σ * w) π) ζ
      (fun t => permutedParameter (σ * w) (θ t))}
    (hQ : ∀ t f, U.den t • (Q.num t).1 f = Q.den t • (U.num t).1 ((E t).1 f))
    {s : ι → ℂ} (hQs : Q.IsRegularAt s) :
    IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c (σ * w) π) θ) s := by
  obtain ⟨P, hP, hPs⟩ := hreg s
  have hRange := reversalNumerator_range_le hC hπ w hθ hP hreg E hImage
  obtain ⟨W, T, hWs, hW, hWnum, hT⟩ := exists_regular_composition_through_embedding
    P Q (fun i => (hπ (w⁻¹ i)).2) E e he hE hRange hPs hQs
  have hcomp := hC c N B π hπ w σ ι θ P U R hP hU hR
  have hcleared := composition_through_embedding_cleared hW hWnum hT hQ hcomp
  exact ⟨W, isRestrictedPresentation_of_cleared hθ hR hcleared, hWs⟩

end Langlands.NormalizedIntertwining.Archimedean
