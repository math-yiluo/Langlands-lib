import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity

/-!
# Descent of normalized presentations along Levi distribution quotients

A singleton principal-series presentation descends along a compatible source and target
Levi quotient when the majorants are integrable. If the cleared normalizing factors
match on the coarse parameter space, a regular fine normalized presentation supplies
an entire continuation of the coarse normalized compact coefficients. The continued
values intertwine the source and target Levi distribution maps.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F] {N : ℕ}
  [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]
  {B : BlockShape N} {π : Blocks F B} {πt : Blocks F (singletons N)}
  {σ : Equiv.Perm (Fin B.length)}

/-- The majorants for compact derivatives of the fine functions converge in a right cone
for each finite derivative order. -/
def HasLeviQuotientMajorants (μ : AdditiveHaarMeasure F) (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) (πt : Blocks F (singletons N)) : Prop :=
  ∀ L : ℕ, ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
    (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1).re - (s ij.2).re) →
    ∀ {f : Langlands.GeneralLinear N F → ℂ}, f ∈ inducedKFinite πt (singletonParameter B s) →
    ∀ W : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ W, X ∈ compactLeviDirections B) →
      W.length ≤ L → ∀ g : Langlands.GeneralLinear N F,
        Integrable (fun x : InversionCoordinates B σ → F => leviSupMajorant F B W f
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure)

/-- The coarse denominator is the restriction of the fine denominator and the
values at the displayed parameter commute with the two Levi distribution maps. -/
def IsLeviNormalizedValueDescent
    {r : Fin B.length → ℕ} {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
    {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}
    (hQ : IsLeviQuotient B π πt D c ν)
    (hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i)))
    (s : Fin B.length → ℂ)
    (P : MeromorphicFamily πt (permutedBlocks (singletonPermutation B σ) πt)
      id (permutedParameter (singletonPermutation B σ)))
    (R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  R.den = (fun t => P.den (singletonParameter B t)) ∧
    ∀ f : inducedKFinite πt (singletonParameter B s),
      (R.value s).val (hQ.toLinearMap s _ rfl f) =
        hQ'.toLinearMap (permutedParameter σ s) _
          (permutedParameter_singletonParameter B σ s) ((P.value (singletonParameter B s)).val f)

set_option maxHeartbeats 1800000 in
/-- A regular normalized singleton presentation descends with its restricted denominator.
The fine and coarse values commute with the source and target Levi quotient maps. -/
theorem exists_normalizedPresentation_of_leviQuotient
    (S : ParameterSystem F) (a : Fˣ)
    {r : Fin B.length → ℕ} {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
    {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}
    (hQ : IsLeviQuotient B π πt D c ν)
    (hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i)))
    (χt : Fin N → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)
    (χt' : Fin N → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχt' : ∀ p (v : ((permutedBlocks (singletonPermutation B σ) πt :
      Blocks F (singletons N)) p).KFinite) g, v.val g = (χt' p g : ℂ) * v.val 1)
    (hχt'mem : ∀ p, (fun x => (χt' p x : ℂ)) ∈
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N)) p).space)
    (hmaj : HasLeviQuotientMajorants (S.selfDualMeasure a) B σ πt)
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hfact : ∀ ds, IsBlockParameters S πt ds → ∃ dss, IsBlockParameters S π dss ∧
      (∃ t, normalizingNumerator S σ dss t ≠ 0) ∧
      ∀ t, normalizingNumerator S (singletonPermutation B σ) ds (singletonParameter B t) =
          normalizingNumerator S σ dss t ∧
        normalizingDenominator S (singletonPermutation B σ) ds a (singletonParameter B t) =
          normalizingDenominator S σ dss a t)
    {s : Fin B.length → ℂ}
    (P : MeromorphicFamily πt (permutedBlocks (singletonPermutation B σ) πt)
      id (permutedParameter (singletonPermutation B σ)))
    (hP : IsNormalizedPresentation S a (singletonPermutation B σ) πt P)
    (hPs : P.IsRegularAt (singletonParameter B s)) :
    ∃ R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π R ∧ IsLeviNormalizedValueDescent hQ hQ' s P R := by
  let μ := S.selfDualMeasure a
  let τ := singletonPermutation B σ
  let p := singletonParameter B
  let q := permutedParameter σ
  have hp : Differentiable ℂ p := differentiable_pi.mpr fun _ => differentiable_apply _
  obtain ⟨ds, U, hds, hU, hPU⟩ := hP
  obtain ⟨dss, hdss, hn₁ne, hn⟩ := hfact ds hds
  obtain ⟨V, hV, hVden⟩ := exists_unnormalizedPresentation_of_leviQuotient μ B σ hQ hQ'
    χt hχt hχtmem χt' hχt' hχt'mem U hU hmaj
  obtain ⟨cU, hcU⟩ := hU
  obtain ⟨cV, hcV⟩ := hV
  let L := Finset.univ.sup fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length
  have hL (j : ∀ i, Fin (r i)) : (leviWord B fun i => D i (j i)).length ≤ L :=
    Finset.le_sup (f := fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length)
      (Finset.mem_univ j)
  obtain ⟨cM, hcM⟩ := hmaj L
  let c₀ := max (max cU cV) cM
  let C₀ : Set (Fin B.length → ℂ) := { t | ∀ ij ∈ permutationInversions B.length σ, c₀ < (t ij.1 - t ij.2).re }
  let n₁ := normalizingNumerator S σ dss
  let n₂ := normalizingDenominator S σ dss a
  let C := C₀ ∩ {t | n₁ t ≠ 0}
  have hn₁d : Differentiable ℂ n₁ := normalizingNumerator_differentiable σ dss
  have hC₀ : IsOpen C₀ := isOpen_inversionCone σ c₀
  have hC : IsOpen C := hC₀.inter (isOpen_ne_fun hn₁d.continuous continuous_const)
  have hCne : C.Nonempty := (dense_ne_zero_of_differentiable hn₁d hn₁ne).inter_open_nonempty C₀ hC₀
    (inversionCone_nonempty σ c₀)
  have hUright (t) (ht : t ∈ C) := hcU (p t) (singletonParameter_cone B σ (fun ij hij =>
    ((le_max_left cU cV).trans (le_max_left _ _)).trans_lt (ht.1 ij hij)))
  have hVright (t) (ht : t ∈ C) := hcV t (fun ij hij =>
    ((le_max_right cU cV).trans (le_max_left _ _)).trans_lt (ht.1 ij hij))
  have hmajorant (t) (ht : t ∈ C) := @hcM t (fun ij hij => by
    rw [← Complex.sub_re]
    exact (le_max_right _ _).trans_lt (ht.1 ij hij))
  let b (t : Fin B.length → ℂ) := (P.den (p t) * n₂ t) / (n₁ t * V.den t)
  have hb (t) (ht : t ∈ C) : (n₁ t * V.den t) * b t = P.den (p t) * n₂ t := by
    change (n₁ t * V.den t) * ((P.den (p t) * n₂ t) / (n₁ t * V.den t)) = _
    rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero ht.2 (hVright t ht).1)]
  have hq₀ : (0 : Fin N → ℂ) = singletonParameter (permutedShape B σ) (q 0) := rfl
  let Λ (k : unitaryCompact F N) (m : (permutedShape B σ).Levi F) :
      inducedKFinite (permutedBlocks τ πt : Blocks F (singletons N)) 0 →ₗ[ℂ] ℂ :=
    LinearMap.proj m ∘ₗ LinearMap.proj k ∘ₗ compactRestriction ∘ₗ hQ'.toLinearMap (q 0) 0 hq₀
  let G (f₀ : inducedKFinite πt (p 0)) k m (t : Fin B.length → ℂ) := Λ k m
    (landing χt hχt hχtmem χt' hχt' hχt'mem P (p 0) (p t) f₀)
  have hGd (f₀) k m : Differentiable ℂ (G f₀ k m) :=
    (differentiable_landing χt hχt hχtmem χt' hχt' hχt'mem P (p 0) (Λ k m) f₀).comp hp
  let flat (t : Fin B.length → ℂ) := borelFlatWeight.shift χt hχt hχtmem (p 0) (p t)
  let Q' (t : Fin B.length → ℂ) :=
    hQ'.toLinearMap (q t) (permutedParameter τ (p t)) (permutedParameter_singletonParameter B σ t)
  have hflat (t) (f₀ : inducedKFinite πt (p 0)) :
      compactRestriction (hQ.toLinearMap t (p t) rfl (flat t f₀)) =
        compactRestriction (hQ.toLinearMap 0 (p 0) rfl f₀) := by
    dsimp only [flat, p]
    rw [hQ.toLinearMap_shift χt hχt hχtmem, hQ.compactRestriction_shift]
  have hG (f₀) k m t :
      G f₀ k m t = compactRestriction (Q' t ((P.num (p t)).val (flat t f₀))) k m := by
    let w := (P.num (p t)).val (flat t f₀)
    have he := hQ'.toLinearMap_shift' χt' hχt' hχt'mem (q t) (q 0) _ 0
      (permutedParameter_singletonParameter B σ t) hq₀ w
    change compactRestriction (hQ'.toLinearMap (q 0) 0 hq₀
      (borelFlatWeight.shift χt' hχt' hχt'mem _ 0 w)) k m = compactRestriction (Q' t w) k m
    rw [he, hQ'.compactRestriction_shift]
  have hcoef (f₀ : inducedKFinite πt (p 0)) k m t (ht : t ∈ C) :
      G f₀ k m t = b t * V.chartNumerator t (compactRestriction (hQ.toLinearMap 0 (p 0) rfl f₀)) k m := by
    let z := flat t f₀
    let v := hQ.toLinearMap t (p t) rfl z
    let Λt : inducedKFinite (permutedBlocks τ πt : Blocks F (singletons N))
        (permutedParameter τ (p t)) →ₗ[ℂ] ℂ :=
      LinearMap.proj m ∘ₗ LinearMap.proj k ∘ₗ compactRestriction ∘ₗ Q' t
    let w := (U.value (p t)).val z
    have hwI : (fun g => ∫ x : InversionCoordinates B σ → F,
        z.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
          ∂(Measure.pi fun _ => μ.measure)) = w.val := by
      funext g
      calc
        _ = ∫ y : InversionCoordinates (singletons N) τ → F,
            z.val ((weylRepresentative F (singletons N) τ)⁻¹ * inversionRadical F (singletons N) τ y * g)
              ∂(Measure.pi fun _ => μ.measure) := by
          rw [weylRepresentative_singletonPermutation]
          exact (integral_inversionRadical_singletonPermutation B σ F μ.measure
            (fun y => z.val ((weylRepresentative F B σ)⁻¹ * y * g))).symm
        _ = _ := ((hUright t ht).2 z g).2
    have hsm := hwI.symm ▸ smooth_of_mem_inducedKFinite w
    have hval : (V.value t).val v = Q' t w := by
      apply Subtype.ext
      funext g
      have hi := (leviDistributionTransform_intertwining μ.measure B σ D c ν hQ.finite hQ.skew
        (smooth_of_mem_inducedKFinite z) hsm hL (hmajorant t ht z.2) g).2
      rw [hwI] at hi
      exact (((hVright t ht).2 v g).2).symm.trans hi
    have hraw : V.chartNumerator t (compactRestriction (hQ.toLinearMap 0 (p 0) rfl f₀)) k m =
        Λt ((U.num (p t)).val z) := by
      have hdV : V.den t • (V.value t).val v = (V.num t).val v := by
        change V.den t • ((V.den t)⁻¹ • (V.num t).val v) = _
        rw [smul_smul, mul_inv_cancel₀ (hVright t ht).1, one_smul]
      have hdU : V.den t • w = (U.num (p t)).val z := by
        change V.den t • ((U.den (p t))⁻¹ • (U.num (p t)).val z) = _
        rw [hVden, smul_smul, mul_inv_cancel₀ (hUright t ht).1, one_smul]
      have he : (V.num t).val v = Q' t ((U.num (p t)).val z) := by
        rw [← hdV, hval, ← hdU, map_smul]
      rw [← hflat t f₀]
      exact (congrFun (congrFun (V.chart t v) k) m).symm.trans
        (congrArg (fun w => compactRestriction w k m) he)
    have hn' := congrArg (fun A : InducedMap πt (p t) (permutedBlocks τ πt) (permutedParameter τ (p t)) =>
      Λt (A.val z)) (hPU (p t))
    change Λt ((normalizingNumerator S τ ds (p t) * U.den (p t)) • (P.num (p t)).val z) =
      Λt ((P.den (p t) * normalizingDenominator S τ ds a (p t)) • (U.num (p t)).val z) at hn'
    have hG' : G f₀ k m t = Λt ((P.num (p t)).val z) := hG f₀ k m t
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, (hn t).1, (hn t).2, ← hG', ← hraw] at hn'
    have hUV : V.den t = U.den (p t) := congrFun hVden t
    rw [← hUV] at hn'
    apply mul_left_cancel₀ (mul_ne_zero ht.2 (hVright t ht).1)
    rw [hn', ← mul_assoc, hb t ht]
  have hEntire : V.HasEntireCompactContinuationOn C b := by
    intro f k m
    obtain ⟨f₀, rfl⟩ := hQ.toLinearMap_surjective 0 (p 0) rfl f
    exact ⟨G f₀ k m, hGd f₀ k m, hcoef f₀ k m⟩
  obtain ⟨R, hR, hRden, hRchart⟩ := exists_normalizedPresentation_of_compactChartContinuation
    hdss ⟨cV, hcV⟩ hadm hε hC hCne (P.den_differentiable.comp hp) hPs hEntire hb
  refine ⟨R, hR, hRden, fun f => ?_⟩
  let f₀ := borelFlatWeight.shift χt hχt hχtmem (p s) (p 0) f
  have hz : flat s f₀ = f := by
    dsimp only [flat, f₀]
    rw [FlatWeight.shift_shift, FlatWeight.shift_self]
  have hf := hflat s f₀
  rw [hz] at hf
  have hnum : (R.num s).val (hQ.toLinearMap s (p s) rfl f) = Q' s ((P.num (p s)).val f) := by
    apply compactRestriction_injective (q s)
    funext k m
    calc
      _ = R.chartNumerator s (compactRestriction (hQ.toLinearMap s (p s) rfl f)) k m :=
        congrFun (congrFun (R.chart s _) k) m
      _ = R.chartNumerator s (compactRestriction (hQ.toLinearMap 0 (p 0) rfl f₀)) k m :=
        congrArg (fun φ => R.chartNumerator s φ k m) hf
      _ = G f₀ k m s := hRchart _ k m _ (hGd f₀ k m) (hcoef f₀ k m) s
      _ = _ := by simpa only [hz] using hG f₀ k m s
  change (R.den s)⁻¹ • (R.num s).val (hQ.toLinearMap s (p s) rfl f) =
    Q' s ((P.den (p s))⁻¹ • (P.num (p s)).val f)
  rw [congrFun hRden s, hnum, map_smul, Function.comp_apply]

/-- A regular normalized singleton presentation gives coarse holomorphy when both
cleared normalizing factors identify under the restriction. -/
theorem normalizedHolomorphicAt_of_leviQuotient
    (S : ParameterSystem F) (a : Fˣ)
    {r : Fin B.length → ℕ} {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
    {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}
    (hQ : IsLeviQuotient B π πt D c ν)
    (hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i)))
    (χt : Fin N → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)
    (χt' : Fin N → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχt' : ∀ p (v : ((permutedBlocks (singletonPermutation B σ) πt :
      Blocks F (singletons N)) p).KFinite) g, v.val g = (χt' p g : ℂ) * v.val 1)
    (hχt'mem : ∀ p, (fun x => (χt' p x : ℂ)) ∈
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N)) p).space)
    (hmaj : HasLeviQuotientMajorants (S.selfDualMeasure a) B σ πt)
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hfact : ∀ ds, IsBlockParameters S πt ds → ∃ dss, IsBlockParameters S π dss ∧
      (∃ t, normalizingNumerator S σ dss t ≠ 0) ∧
      ∀ t, normalizingNumerator S (singletonPermutation B σ) ds (singletonParameter B t) =
          normalizingNumerator S σ dss t ∧
        normalizingDenominator S (singletonPermutation B σ) ds a (singletonParameter B t) =
          normalizingDenominator S σ dss a t)
    {s : Fin B.length → ℂ}
    (hP : IsNormalizedHolomorphicAt S a (singletonPermutation B σ) πt (singletonParameter B s)) :
    IsNormalizedHolomorphicAt S a σ π s := by
  obtain ⟨P, hP, hPs⟩ := hP
  obtain ⟨R, hR, hRden, _⟩ := exists_normalizedPresentation_of_leviQuotient S a hQ hQ'
    χt hχt hχtmem χt' hχt' hχt'mem hmaj hadm hε hfact P hP hPs
  refine ⟨R, hR, ?_⟩
  rwa [MeromorphicFamily.IsRegularAt, congrFun hRden s]

end Langlands.NormalizedIntertwining.Archimedean
