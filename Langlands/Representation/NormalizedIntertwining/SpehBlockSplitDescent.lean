import Langlands.Representation.NormalizedIntertwining.PresentationChamberDescent
import Langlands.Representation.NormalizedIntertwining.AffineParameterPullback
import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.CocycleReduction
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof

/-!
# Holomorphy by descent from a refined normalized operator

Mœglin–Waldspurger (1989), §I.6.3, printed p. 623, deduce the holomorphy of a normalized
operator `N(σ, π, ·)` from that of an operator `N(τ, ρ, ·)` on a refinement `ρ` of `π`: the
induced representations of `π` embed into those of `ρ`, the two operators agree on the
embedded subspace up to their normalizing factors, and these factors agree. This module
proves the holomorphy part of that descent, and the composition of normalized operators
of length-additive pairs of permutations.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis _root_.Polynomial

universe uF uV

set_option maxHeartbeats 1000000 in
/-- A chamber comparison with the unnormalized integral gives holomorphy of the descended
normalized operator at every regular point of the comparison family. This is the holomorphy
part of `normalizedHolomorphicAt_of_chamberComparison`, without its nonvanishing
hypothesis. -/
theorem normalizedHolomorphicAt_of_chamberComparison_of_isRegularAt
    {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}
    {η : (Fin B.length → ℂ) → Fin C.length → ℂ}
    {P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hL : IsInversionPairFactors F ψ ν σ π L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀)
    (Q : RationalFamily π ρ id η)
    (E : ∀ t, InducedMap F.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) (permutedParameter σ t) ρ (η t))
    (Echart : CompactChart F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
      →ₗ[ℂ] CompactChart F.canonicalTopologicalData C ρ)
    (hE : ∀ t, Function.Injective (E t))
    (hEchart : ∀ t (v : induced F.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) (permutedParameter σ t)),
      compactRestriction (E t v) = Echart (compactRestriction v))
    {U : Set (Fin B.length → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hU₀ : ∀ t ∈ U, P₀.IsRegularAt t ∧
      normalizingNumerator F.canonicalTopologicalData σ L t ≠ 0)
    (hcomp : ∀ t ∈ U, Q.IsRegularAt t →
      normalizingNumerator F.canonicalTopologicalData σ L t • Q.value t =
        normalizingDenominator F.canonicalTopologicalData σ L e t • (E t).comp (P₀.value t))
    {s : Fin B.length → ℂ} (hs : Q.IsRegularAt s) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  let a := normalizingNumerator F.canonicalTopologicalData σ L
  let b := normalizingDenominator F.canonicalTopologicalData σ L e
  let V := U ∩ {t | Q.IsRegularAt t}
  have hQanalytic : AnalyticOnNhd ℂ Q.denAt Set.univ := analyticOnNhd_regularEval _ _
  have hV : IsOpen V := hU.inter
    (isOpen_ne_fun hQanalytic.continuous continuous_const)
  have hVne : V.Nonempty := by
    by_contra hn
    obtain ⟨t₀, ht₀⟩ := hne
    have hzero : Q.denAt = fun _ => 0 :=
      hQanalytic.eq_of_eventuallyEq analyticOnNhd_const
        (Filter.eventually_of_mem (hU.mem_nhds ht₀) (fun u hu => by
          by_contra hQu
          exact hn ⟨u, hu, hQu⟩))
    exact hs (congrFun hzero s)
  have hcomp_num (t : Fin B.length → ℂ) (ht : t ∈ V) :
      (a t * P₀.denAt t) • Q.num t =
        (Q.denAt t * b t) • (E t).comp (P₀.num t) := by
    have hQt : Q.denAt t ≠ 0 := ht.2
    have hP₀t : P₀.denAt t ≠ 0 := (hU₀ t ht.1).1
    have h := congrArg (fun A => (Q.denAt t * P₀.denAt t) • A) (hcomp t ht.1 ht.2)
    have hleft : Q.denAt t * P₀.denAt t * (a t * (Q.denAt t)⁻¹) = a t * P₀.denAt t := by
      calc
        _ = a t * P₀.denAt t * (Q.denAt t * (Q.denAt t)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hQt, mul_one]
    have hright : Q.denAt t * P₀.denAt t * (b t * (P₀.denAt t)⁻¹) = Q.denAt t * b t := by
      calc
        _ = Q.denAt t * b t * (P₀.denAt t * (P₀.denAt t)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hP₀t, mul_one]
    change (Q.denAt t * P₀.denAt t) • (a t • Q.value t) =
      (Q.denAt t * P₀.denAt t) • (b t • (E t).comp (P₀.value t)) at h
    simpa only [RationalFamily.value, Representation.IntertwiningMap.comp_smul,
      smul_smul, hleft, hright] using h
  have hrange := Q.range_num_le_of_isOpen E Echart hEchart hV hVne (fun t ht => by
    intro v hv
    obtain ⟨f, rfl⟩ := hv
    let c := a t * P₀.denAt t
    let d := Q.denAt t * b t
    have hc : c ≠ 0 := mul_ne_zero (hU₀ t ht.1).2 (hU₀ t ht.1).1
    have h := congrArg (fun A => A f) (hcomp_num t ht)
    change c • Q.num t f = d • E t (P₀.num t f) at h
    refine ⟨c⁻¹ • (d • P₀.num t f), ?_⟩
    change E t (c⁻¹ • (d • P₀.num t f)) = Q.num t f
    rw [map_smul, map_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul])
  obtain ⟨R, hden, hnum, _⟩ := Q.exists_imageDescent E Echart hE hEchart hrange
  have hd (t : Fin B.length → ℂ) : R.denAt t = Q.denAt t := by
    rw [RationalFamily.denAt, hden]; rfl
  have hR : IsNormalizedPresentation F ψ ν σ π R := by
    refine ⟨L, e, P₀, hL, hP₀, ?_⟩
    apply R.smul_num_eq_of_isOpen P₀ (fun t => a t * P₀.denAt t) (fun t => R.denAt t * b t)
      ((analyticOnNhd_normalizingNumerator σ L).mul (analyticOnNhd_regularEval _ _))
      ((analyticOnNhd_regularEval _ _).mul (analyticOnNhd_normalizingDenominator σ L e))
      hV hVne
    intro t ht
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply hE t
    have h := congrArg (fun A => A f) (hcomp_num t ht)
    have hnum_f : E t (R.num t f) = Q.num t f := congrArg (fun A => A f) (hnum t)
    change E t ((a t * P₀.denAt t) • R.num t f) =
      E t ((R.denAt t * b t) • P₀.num t f)
    rw [map_smul, map_smul, hnum_f, hd]
    exact h
  refine ⟨R, hR, ?_⟩
  change R.denAt s ≠ 0
  rw [hd]
  exact hs

section Pullback

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {τ : Equiv.Perm (Fin C.length)}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}

local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 2000000 in
/-- Holomorphy descends from a refined normalized operator. Let `u(t)_j = t_{f j} + v_j` be
an affine map from the parameters of `π` to those of `ρ`, let `E t : I(π, t) → I(ρ, u t)`
and the injective `D t : I(σπ, σt) → I(τρ, τ u(t))` be given by fixed maps on the compact
charts, and suppose that on a nonempty open set the unnormalized integrals satisfy
`D t ∘ M(σ, π, t) = M(τ, ρ, u t) ∘ E t` and the normalizing factors of `(σ, π, t)` and
`(τ, ρ, u t)` have the same numerator and denominator. If `N(τ, ρ, ·)` has a normalized
presentation regular at `u s`, then `N(σ, π, ·)` is holomorphic at `s`. -/
theorem normalizedHolomorphicAt_of_pullbackComparison
    (f : Fin C.length → Fin B.length) (v : Fin C.length → ℂ)
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hL : IsInversionPairFactors F ψ ν σ π L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀)
    {R R₀ : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ)}
    {Lf : Fin C.length → Fin C.length → ℂ[X]} {ef : Fin C.length → Fin C.length → ℂˣ × ℤ}
    (hR : ∀ w, (normalizingNumerator T τ Lf w * R₀.denAt w) • R.num w =
      (R.denAt w * normalizingDenominator T τ Lf ef w) • R₀.num w)
    (E : ∀ t, InducedMap T B π t ρ (affineExponents f v t))
    (Echart : CompactChart T B π →ₗ[ℂ] CompactChart T C ρ)
    (hEchart : ∀ t (x : induced T B π t),
      compactRestriction (E t x) = Echart (compactRestriction x))
    (D : ∀ t, InducedMap T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ t)
      (permutedBlocks τ ρ) (permutedParameter τ (affineExponents f v t)))
    (Dchart : CompactChart T (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ]
      CompactChart T (permutedShape C τ) (permutedBlocks τ ρ))
    (hD : ∀ t, Function.Injective (D t))
    (hDchart : ∀ t (x : induced T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ t)), compactRestriction (D t x) = Dchart (compactRestriction x))
    {W : Set (Fin B.length → ℂ)} (hW : IsOpen W) (hWne : W.Nonempty)
    (hWcomp : ∀ t ∈ W, P₀.IsRegularAt t ∧ R₀.IsRegularAt (affineExponents f v t) ∧
      normalizingNumerator T σ L t ≠ 0 ∧
      normalizingNumerator T τ Lf (affineExponents f v t) = normalizingNumerator T σ L t ∧
      normalizingDenominator T τ Lf ef (affineExponents f v t) =
        normalizingDenominator T σ L e t ∧
      (D t).comp (P₀.value t) = (R₀.value (affineExponents f v t)).comp (E t))
    {s : Fin B.length → ℂ} (hs : R.IsRegularAt (affineExponents f v s)) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  let u := affineExponents f v
  let Q := RationalFamily.affinePullback f R v (θ' := permutedParameter τ)
    (η := id) (η' := fun t => permutedParameter τ (u t)) E
    (fun t => Representation.IntertwiningMap.id _) Echart LinearMap.id hEchart
    (fun _ _ => rfl) ⟨s, hs⟩
  have hQden (t : Fin B.length → ℂ) : Q.denAt t = R.denAt (u t) :=
    RationalFamily.affinePullback_denAt f R v _ _ _ _ _ _ _ t
  have hQvalue (t : Fin B.length → ℂ) : Q.value t = (R.value (u t)).comp (E t) :=
    RationalFamily.affinePullback_value f R v _ _ _ _ _ _ _ t
  refine normalizedHolomorphicAt_of_chamberComparison_of_isRegularAt hL hP₀ Q D Dchart hD
    hDchart hW hWne (fun t ht => ⟨(hWcomp t ht).1, (hWcomp t ht).2.2.1⟩) ?_ ?_
  · intro t ht hQt
    obtain ⟨_, hR₀t, _, ha, hb, hM⟩ := hWcomp t ht
    have hRt : R.denAt (u t) ≠ 0 := by rw [← hQden]; exact hQt
    have hR₀t' : R₀.denAt (u t) ≠ 0 := hR₀t
    have hRv : normalizingNumerator T τ Lf (u t) • R.value (u t) =
        normalizingDenominator T τ Lf ef (u t) • R₀.value (u t) := by
      apply smul_right_injective _ (mul_ne_zero hRt hR₀t')
      have hleft : R.denAt (u t) * R₀.denAt (u t) *
          (normalizingNumerator T τ Lf (u t) * (R.denAt (u t))⁻¹) =
          normalizingNumerator T τ Lf (u t) * R₀.denAt (u t) := by
        calc
          _ = (R.denAt (u t) * (R.denAt (u t))⁻¹) *
              (normalizingNumerator T τ Lf (u t) * R₀.denAt (u t)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hRt, one_mul]
      have hright : R.denAt (u t) * R₀.denAt (u t) *
          (normalizingDenominator T τ Lf ef (u t) * (R₀.denAt (u t))⁻¹) =
          R.denAt (u t) * normalizingDenominator T τ Lf ef (u t) := by
        calc
          _ = (R₀.denAt (u t) * (R₀.denAt (u t))⁻¹) *
              (R.denAt (u t) * normalizingDenominator T τ Lf ef (u t)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hR₀t', one_mul]
      simpa only [RationalFamily.value, smul_smul, hleft, hright] using hR (u t)
    rw [hQvalue, ← ha, ← Representation.IntertwiningMap.smul_comp, hRv,
      Representation.IntertwiningMap.smul_comp, hb, ← hM]
  · change Q.denAt s ≠ 0
    rw [hQden]
    exact hs

end Pullback

section Composition

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ σ' : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 4000000 in
/-- Normalized presentations of `N(σ, π, ·)` regular at `s` and of `N(σ', σπ, ·)` regular
at `σs` compose to a normalized presentation of `N(σ'σ, π, ·)` regular at `s`, whose value
at `s` is the composite of the two values, when the normalized cocycle relation holds for
the pair `(σ, σ')`, for instance when the lengths add
(`cocycleAt_of_length_additive`). -/
theorem exists_normalized_compose_of_cocycleAt
    (hcoc : CocycleAt (ν := ν) σ σ' π)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hs₁ : P₁.IsRegularAt s)
    (hsQ : Q.IsRegularAt (permutedParameter σ s)) :
    ∃ P : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ)),
      IsNormalizedPresentation F ψ ν (σ' * σ) π P ∧ P.IsRegularAt s ∧
        P.value s = (Q.value (permutedParameter σ s)).comp (P₁.value s) := by
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence p F ψ ν N B π hπ (σ' * σ)
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence_proof p F ψ ν N B π hπ (σ' * σ)
  have hb := exists_normalizingNumerator_mul_denAt_ne_zero hL hP₀
  have hP₃ := isNormalizedPresentation_normalizedScale hL hP₀ hb
  have h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hs₁ hsQ⟩
  refine ⟨P₁.compose Q h, ⟨L, e, P₀, hL, hP₀, fun t => ?_⟩, ?_,
    RationalFamily.compose_value P₁ Q h s⟩
  · have hc : (normalizedScale L e P₀ hb).denAt t • (P₁.compose Q h).num t =
        (P₁.compose Q h).denAt t • (normalizedScale L e P₀ hb).num t := by
      have h5 := hcoc P₁ Q (normalizedScale L e P₀ hb) hP₁ hQ hP₃ t
      have hd := RationalFamily.compose_denAt P₁ Q h t
      have hn := RationalFamily.compose_num P₁ Q h t
      exact (congrArg ((normalizedScale L e P₀ hb).denAt t • ·) hn).trans
        (h5.trans (congrArg (· • (normalizedScale L e P₀ hb).num t) hd.symm))
    have hd := normalizedScale_denAt L e P₀ hb t
    have hn := normalizedScale_num L e P₀ hb t
    exact smul_relation_of_cocycle hc hd hn
  · exact ne_of_eq_of_ne (RationalFamily.compose_denAt P₁ Q h s) (mul_ne_zero hs₁ hsQ)

end Composition

section CompositionValue

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ σ' : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 1000000 in
/-- The cleared cocycle relation for a pair, written for the composite presentation. -/
theorem cocycleAt_compose (hcoc : CocycleAt (ν := ν) σ σ' π)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    {P₃ : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ))}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    (hP₃ : IsNormalizedPresentation F ψ ν (σ' * σ) π P₃)
    (h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0) (t : Fin B.length → ℂ) :
    P₃.denAt t • (P₁.compose Q h).num t = (P₁.compose Q h).denAt t • P₃.num t := by
  have hc := hcoc P₁ Q P₃ hP₁ hQ hP₃ t
  rw [RationalFamily.compose_denAt P₁ Q h t]
  exact hc

set_option maxHeartbeats 1000000 in
/-- When the cleared cocycle relation holds for `σ` and `σ'`, a normalized value of `σ' σ` at
a point where normalized presentations of `σ` and of `σ'` (at the moved point) are regular is
the composite of their values. -/
theorem IsNormalizedValue.eq_comp_of_cocycleAt
    (hcoc : CocycleAt (ν := ν) σ σ' π)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hs₁ : P₁.IsRegularAt s)
    (hsQ : Q.IsRegularAt (permutedParameter σ s))
    {A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (σ' * σ) π)
      (permutedParameter (σ' * σ) s)}
    (hA : IsNormalizedValue F ψ ν (σ' * σ) π s A) :
    A = (Q.value (permutedParameter σ s)).comp (P₁.value s) := by
  obtain ⟨P₃, hP₃, hs₃, rfl⟩ := hA
  have h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hs₁ hsQ⟩
  have hD : (P₁.compose Q h).IsRegularAt s :=
    ne_of_eq_of_ne (RationalFamily.compose_denAt P₁ Q h s) (mul_ne_zero hs₁ hsQ)
  have h1 : P₃.value s = (P₁.compose Q h).value s :=
    inv_smul_eq_of_cocycle (cocycleAt_compose hcoc hP₁ hQ hP₃ h s) hs₃ hD
  exact h1.trans (RationalFamily.compose_value P₁ Q h s)

end CompositionValue

end Langlands.NormalizedIntertwining
