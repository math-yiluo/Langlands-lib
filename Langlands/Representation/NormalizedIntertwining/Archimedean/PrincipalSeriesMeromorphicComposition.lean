import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation

/-!
# Composition in the principal-series compact picture

For character blocks, the chart numerator of the first map applied to a
fixed compact-finite vector ranges in a finite-dimensional space. This
gives an entire chart numerator for the composite.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B C D : BlockShape N}

private theorem compactRestriction_inducedRep_one {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B.Levi F) :
    compactRestriction (inducedRep π s (compactToUnitary k) f) 1 m =
      compactRestriction f k m := by
  change (inducingCharacter B s m)⁻¹ *
    f.val ((B.leviEmbedding F m * 1) * Unitary.toUnits (compactToUnitary k)) =
    (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val)
  rw [mul_one, toUnits_compactToUnitary]

/-- The compact translates of one induced vector lie in a finite-dimensional
subspace of its induced module. -/
private theorem exists_finiteDimensional_inducedRep_orbit {π : Blocks F B}
    {s : Fin B.length → ℂ} (v : inducedKFinite π s) :
    ∃ E : Submodule ℂ (inducedKFinite π s), FiniteDimensional ℂ E ∧
      ∀ k : unitaryCompact F N, inducedRep π s (compactToUnitary k) v ∈ E := by
  let S := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
      (v : Langlands.GeneralLinear N F → ℂ))
  have hv : (v : Langlands.GeneralLinear N F → ℂ) ∈ inducedSpace π s ⊓
      kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
        (unitaryCompact F N) := v.2
  have hS : FiniteDimensional ℂ S := (Submodule.mem_inf.mp hv).2
  refine ⟨S.comap (inducedKFinite π s).subtype, ?_, fun k => ?_⟩
  · refine FiniteDimensional.of_injective
      ((inducedKFinite π s).subtype.restrict (p := S.comap (inducedKFinite π s).subtype)
        (q := S) fun x hx => hx) ?_
    intro x y hxy
    have h2 := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h2)
  · change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (Unitary.toUnits (compactToUnitary k)) (v : Langlands.GeneralLinear N F → ℂ) ∈ S
    rw [toUnits_compactToUnitary]
    exact Submodule.subset_span ⟨k, rfl⟩

/-- For character blocks, the Levi variable of a compact chart contributes the product of
the block characters. -/
private theorem compactRestriction_eval_character {π : Blocks F B} {s : Fin B.length → ℂ}
    (χ : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →* ℂˣ)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B.Levi F) :
    compactRestriction f k m = (∏ i, (χ i (m i) : ℂ)) * compactRestriction f k 1 := by
  classical
  let φ := compactRestriction f k
  have hupdate (i : Fin B.length) (a : B.Levi F) (x : Langlands.GeneralLinear (B.size i) F) :
      φ (Function.update a i x) = (χ i x : ℂ) * φ (Function.update a i 1) :=
    hχ i ⟨_, leviSliceFactor_mem_KFinite f k a i⟩ x
  let a := fun T : Finset (Fin B.length) => fun i => if i ∈ T then m i else 1
  have hprod (T : Finset (Fin B.length)) :
      φ (a T) = (∏ i ∈ T, (χ i (m i) : ℂ)) * φ 1 := by
    induction T using Finset.induction_on with
    | empty => simp [a, Pi.one_def]
    | @insert i T hi hT =>
      have ha : a (insert i T) = Function.update (a T) i (m i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [a]
        · simp [a, hj]
      have h₁ : Function.update (a T) i 1 = a T := by
        apply Function.update_eq_self_iff.mpr
        simp [a, hi]
      rw [ha, hupdate, h₁, hT, Finset.prod_insert hi, mul_assoc]
  simpa [a] using hprod Finset.univ

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The chart numerator applied to a fixed character-induction vector has a
finite expansion in parameter-independent functions with entire coefficients. -/
theorem chartNumerator_exists_finiteSum {ι : Type} [Fintype ι]
    {π : Blocks F B} {τ : Blocks F C}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {η : (ι → ℂ) → Fin C.length → ℂ}
    (h : FlatWeight F B)
    (χ : ∀ i, Langlands.GeneralLinear (B.size i) F →* ℂˣ)
    (ξ : ∀ i, Langlands.GeneralLinear (C.size i) F →* ℂˣ)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (hχmem : ∀ i, (fun g => (χ i g : ℂ)) ∈ (π i).space)
    (hξ : ∀ i (v : (τ i).KFinite) g, v.val g = (ξ i g : ℂ) * v.val 1)
    (P : MeromorphicFamily π τ θ η) (v : inducedKFinite π 0) :
    ∃ (d : ℕ) (u : Fin d → CompactChart F C) (a : Fin d → (ι → ℂ) → ℂ),
      (∀ i, Differentiable ℂ (a i)) ∧
      ∀ t, P.chartNumerator t (compactRestriction v) = ∑ i, a i t • u i := by
  classical
  let b : inducedKFinite π 0 →ₗ[ℂ] CompactChart F B := compactRestriction
  have hP (t : ι → ℂ) (w : inducedKFinite π 0) :
      P.chartNumerator t (b w) = compactRestriction
        ((P.num t).val (h.shift χ hχ hχmem 0 (θ t) w)) := by
    rw [P.chart, FlatWeight.compactRestriction_shift]
  obtain ⟨E, _, hcontains⟩ := exists_finiteDimensional_inducedRep_orbit v
  let : Module.Free ℂ E := Module.Free.of_divisionRing ℂ E
  let e := Module.finBasis ℂ E
  let orbit (k : unitaryCompact F N) : E :=
    ⟨inducedRep π 0 (compactToUnitary k) v, hcontains k⟩
  refine ⟨Module.finrank ℂ E, fun i k m => (∏ j, (ξ j (m j) : ℂ)) * e.repr (orbit k) i,
    fun i t => P.chartNumerator t (b (e i).val) 1 1,
    fun i => P.chartNumerator_differentiable _ _ _, ?_⟩
  intro t
  funext k m
  have hcoeff :
      P.chartNumerator t (b v) k m =
        (∏ i, (ξ i (m i) : ℂ)) * P.chartNumerator t
          (b (inducedRep π 0 (compactToUnitary k) v)) 1 1 := by
    rw [hP, hP, FlatWeight.shift_inducedRep,
      (HarishChandraPair.mem_coefficientIntertwiners.mp (P.num t).2).1,
      compactRestriction_inducedRep_one]
    exact compactRestriction_eval_character ξ hξ _ _ _
  have hb : inducedRep π 0 (compactToUnitary k) v =
      ∑ i, e.repr (orbit k) i • (e i).val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg (fun x : E => x.val) (e.sum_repr (orbit k)).symm
  change P.chartNumerator t (b v) k m = _
  rw [hcoeff, hb]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Meromorphic families compose on character inductions, with the product
denominator and the ordinary composition of the induced numerators. -/
theorem exists_meromorphicFamily_comp {ι : Type} [Fintype ι]
    {π : Blocks F B} {τ : Blocks F C} {ρ : Blocks F D}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {η : (ι → ℂ) → Fin C.length → ℂ}
    {ψ : (ι → ℂ) → Fin D.length → ℂ}
    (h : FlatWeight F B)
    (χ : ∀ i, Langlands.GeneralLinear (B.size i) F →* ℂˣ)
    (ξ : ∀ i, Langlands.GeneralLinear (C.size i) F →* ℂˣ)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (hχmem : ∀ i, (fun g => (χ i g : ℂ)) ∈ (π i).space)
    (hξ : ∀ i (v : (τ i).KFinite) g, v.val g = (ξ i g : ℂ) * v.val 1)
    (P : MeromorphicFamily π τ θ η) (Q : MeromorphicFamily τ ρ η ψ)
    (hden : ∃ t, P.den t ≠ 0 ∧ Q.den t ≠ 0) :
    ∃ R : MeromorphicFamily π ρ θ ψ, (∀ t, R.den t = Q.den t * P.den t) ∧
      ∀ t, (R.num t).val = (Q.num t).val.comp (P.num t).val := by
  classical
  let b : inducedKFinite π 0 →ₗ[ℂ] CompactChart F B := compactRestriction
  obtain ⟨pr, hpr⟩ := b.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
  have hleft (f : inducedKFinite π 0) : pr (b f) = f :=
    DFunLike.congr_fun hpr f
  have hproj (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      b (pr (compactRestriction f)) = compactRestriction f := by
    have hs : b (h.shift χ hχ hχmem (θ t) 0 f) = compactRestriction f :=
      FlatWeight.compactRestriction_shift ..
    rw [← hs, hleft]
  let A (t : ι → ℂ) := (Q.chartNumerator t).comp ((P.chartNumerator t).comp (b.comp pr))
  have hA (φ : CompactChart F B) (k : unitaryCompact F N) (m : D.Levi F) :
      Differentiable ℂ fun t => A t φ k m := by
    obtain ⟨d, r, a, ha, hsum⟩ := chartNumerator_exists_finiteSum h χ ξ hχ hχmem hξ P (pr φ)
    have hA_sum : (fun t => A t φ k m) = fun t =>
        ∑ i, a i t * Q.chartNumerator t (r i) k m := by
      funext t
      change Q.chartNumerator t (P.chartNumerator t (compactRestriction (pr φ))) k m = _
      rw [hsum]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hA_sum]
    exact Differentiable.fun_sum fun i _ => (ha i).mul (Q.chartNumerator_differentiable _ _ _)
  obtain ⟨t, hPt, hQt⟩ := hden
  refine ⟨{
    den := fun t => Q.den t * P.den t
    den_differentiable := Q.den_differentiable.mul P.den_differentiable
    den_ne_zero := ⟨t, mul_ne_zero hQt hPt⟩
    chartNumerator := A
    chartNumerator_differentiable := hA
    num := fun t => HarishChandraPair.coefficientIntertwinersComp (P.num t) (Q.num t)
    chart := ?_ }, fun _ => rfl, fun _ => rfl⟩
  intro t f
  change compactRestriction ((Q.num t).val ((P.num t).val f)) =
    Q.chartNumerator t (P.chartNumerator t (b (pr (compactRestriction f))))
  rw [hproj, Q.chart, P.chart]

end Langlands.NormalizedIntertwining.Archimedean
