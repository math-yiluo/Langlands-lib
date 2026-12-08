import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Langlands.Analysis.SeveralComplex.EntireIdentity

/-!
# Descent through embeddings in the compact picture

An intertwining family factors through an embedding of induced modules when the embedding
acts by one map on the compact charts and contains the numerator's image on a nonempty open
set. Admissibility makes the entire chart evaluations compatible with a linear left inverse.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {ι : Type} [Fintype ι]
  {B C D : BlockShape N} {π : Blocks F B} {ρ : Blocks F C} {η : Blocks F D}
  {θ : (ι → ℂ) → Fin B.length → ℂ}
  {ψ : (ι → ℂ) → Fin C.length → ℂ}
  {ω : (ι → ℂ) → Fin D.length → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary linear map on the codomain chart preserves entire numerator evaluations
on the compact restriction of an induced vector, when the codomain blocks are admissible. -/
theorem MeromorphicFamily.differentiable_linear_chartNumerator
    (P : MeromorphicFamily π ρ θ ψ) (hadm : ∀ i, IsAdmissibleGKModule (ρ i).gkRep)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (L : CompactChart F C →ₗ[ℂ] V)
    (l : V →ₗ[ℂ] ℂ) {s : Fin B.length → ℂ} (f : inducedKFinite π s) :
    Differentiable ℂ fun t => l (L (P.chartNumerator t (compactRestriction f))) := by
  obtain ⟨W, hW, hP⟩ := P.exists_finiteDimensional_chartNumerator_range B hadm s f
  let g (t : ι → ℂ) := P.chartNumerator t (compactRestriction f)
  let U : CompactChart F C →ₗ[ℂ] ((unitaryCompact F N × C.Levi F) → ℂ) :=
    { toFun := Function.uncurry
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨J, _, p, b, _, hb⟩ := RealLeviProducts.exists_interp (W.map U)
  have hg (t : ι → ℂ) : g t = ∑ j, g t (p j).1 (p j).2 • Function.curry (b j) := by
    have h := hb (U (g t)) (Submodule.mem_map_of_mem (hP t))
    funext k m
    simpa only [Finset.sum_apply, Pi.smul_apply, U, LinearMap.coe_mk, AddHom.coe_mk,
      Function.uncurry, Function.curry] using congrFun h (k, m)
  change Differentiable ℂ (fun t => l (L (g t)))
  have he (t : ι → ℂ) :
      l (L (g t)) = ∑ j, g t (p j).1 (p j).2 * l (L (Function.curry (b j))) := by
    conv_lhs => rw [hg t]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [funext he]
  exact Differentiable.fun_sum fun j _ =>
    (P.chartNumerator_differentiable (compactRestriction f) (p j).1 (p j).2).mul_const _

private def chartEvaluation (k : unitaryCompact F N) (m : C.Levi F) :
    CompactChart F C →ₗ[ℂ] ℂ where
  toFun φ := φ k m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem mem_intertwiners_of_embedding
    {s : Fin B.length → ℂ} {u : Fin D.length → ℂ} {v : Fin C.length → ℂ}
    (E : InducedMap η u ρ v) (P : InducedMap π s ρ v)
    (A : inducedKFinite π s →ₗ[ℂ] inducedKFinite η u)
    (hi : Function.Injective E.1) (hA : ∀ f, E.1 (A f) = P.1 f) :
    A ∈ HarishChandraPair.coefficientIntertwiners
      (inducedRep π s) (inducedLie π s) (inducedRep η u) (inducedLie η u) := by
  have hEK := (HarishChandraPair.mem_coefficientIntertwiners.mp E.2).1
  have hEL := (HarishChandraPair.mem_coefficientIntertwiners.mp E.2).2
  have hPK := (HarishChandraPair.mem_coefficientIntertwiners.mp P.2).1
  have hPL := (HarishChandraPair.mem_coefficientIntertwiners.mp P.2).2
  apply HarishChandraPair.mem_coefficientIntertwiners.mpr
  constructor
  · intro k f
    apply hi
    rw [hA, hEK, hA, hPK]
  · intro X f
    apply hi
    rw [hA, hEL, hA, hPL]

set_option backward.isDefEq.respectTransparency false in
/-- A numerator which lands in a chart-constant embedding on a nonempty open set descends
through the embedding with its denominator unchanged. -/
theorem MeromorphicFamily.exists_factorThrough_embedding
    (P : MeromorphicFamily π ρ θ ψ) (hadm : ∀ i, IsAdmissibleGKModule (ρ i).gkRep)
    (E : ∀ t, InducedMap η (ω t) ρ (ψ t))
    (e : CompactChart F D →ₗ[ℂ] CompactChart F C)
    (hE : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hi : ∀ t, Function.Injective (E t).1)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hrange : ∀ t ∈ U, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1) :
    ∃ Q : MeromorphicFamily π η θ ω, Q.den = P.den ∧
      ∀ t f, (E t).1 ((Q.num t).1 f) = (P.num t).1 f := by
  let R : inducedKFinite η (ω 0) →ₗ[ℂ] CompactChart F D := compactRestriction
  have heR : Function.Injective (e.comp R) := by
    intro f g h
    change e (compactRestriction f) = e (compactRestriction g) at h
    rw [← hE 0 f, ← hE 0 g] at h
    exact hi 0 (compactRestriction_injective (ψ 0) h)
  obtain ⟨L, hL⟩ := (e.comp R).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr heR)
  let T := R.comp L
  have hTe (t : ι → ℂ) (v : inducedKFinite η (ω t)) :
      T (e (compactRestriction v)) = compactRestriction v := by
    let v₀ := changeExponents D η (ω t) (ω 0) v
    have hv₀ : R v₀ = compactRestriction v :=
      compactRestriction_changeExponents D η (ω t) (ω 0) v
    rw [← hv₀]
    exact congrArg R (LinearMap.congr_fun hL v₀)
  have hfixed (s : Fin B.length → ℂ) (f : inducedKFinite π s) (t : ι → ℂ) :
      e (T (P.chartNumerator t (compactRestriction f))) =
        P.chartNumerator t (compactRestriction f) := by
    let g (u : ι → ℂ) := P.chartNumerator u (compactRestriction f)
    have hUfix (u : ι → ℂ) (hu : u ∈ U) : e (T (g u)) = g u := by
      let f' := changeExponents B π s (θ u) f
      obtain ⟨v, hv⟩ := hrange u hu (LinearMap.mem_range_self (P.num u).1 f')
      have hchart : g u = e (compactRestriction v) := by
        rw [← hE, hv, P.chart, compactRestriction_changeExponents]
      rw [hchart, hTe]
    funext k m
    let z (u : ι → ℂ) := e (T (g u)) k m - g u k m
    have hdiff : Differentiable ℂ z :=
      (P.differentiable_linear_chartNumerator hadm (e.comp T) (chartEvaluation k m) f).sub
        (P.chartNumerator_differentiable (compactRestriction f) k m)
    obtain ⟨u, hu⟩ := hne
    have hz : z = 0 := eq_zero_of_eventuallyEq_zero hdiff
      (Filter.eventually_of_mem (hU.mem_nhds hu) fun u' hu' =>
        sub_eq_zero.mpr (congrFun (congrFun (hUfix u' hu') k) m))
    exact sub_eq_zero.mp (congrFun hz t)
  let A (t : ι → ℂ) : inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite η (ω t) :=
    (changeExponents D η (ω 0) (ω t)).comp
      (L.comp ((P.chartNumerator t).comp compactRestriction))
  have hAchart (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      compactRestriction (A t f) = T (P.chartNumerator t (compactRestriction f)) :=
    compactRestriction_changeExponents D η (ω 0) (ω t) _
  have hA (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      (E t).1 (A t f) = (P.num t).1 f := by
    apply compactRestriction_injective (ψ t)
    rw [hE, hAchart, hfixed, P.chart]
  let R₀ : inducedKFinite π (θ 0) →ₗ[ℂ] CompactChart F B := compactRestriction
  obtain ⟨L₀, hL₀⟩ := R₀.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective (θ 0)))
  let Q : MeromorphicFamily π η θ ω :=
    { den := P.den
      den_differentiable := P.den_differentiable
      den_ne_zero := P.den_ne_zero
      chartNumerator := fun t => T.comp ((P.chartNumerator t).comp (R₀.comp L₀))
      chartNumerator_differentiable := fun φ k m =>
        P.differentiable_linear_chartNumerator hadm T (chartEvaluation k m) (L₀ φ)
      num := fun t => ⟨A t, mem_intertwiners_of_embedding (E t) (P.num t) (A t) (hi t) (hA t)⟩
      chart := by
        intro t f
        have hφ : R₀ (L₀ (compactRestriction f)) = compactRestriction f := by
          let f₀ := changeExponents B π (θ t) (θ 0) f
          have hf₀ : R₀ f₀ = compactRestriction f :=
            compactRestriction_changeExponents B π (θ t) (θ 0) f
          rw [← hf₀]
          exact congrArg R₀ (LinearMap.congr_fun hL₀ f₀)
        change compactRestriction (A t f) = T (P.chartNumerator t (R₀ (L₀ (compactRestriction f))))
        rw [hφ, hAchart] }
  exact ⟨Q, rfl, hA⟩

omit [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
/-- Two embeddings of the same family with constant compact charts differ by a
chart-constant automorphism when their ranges agree at one parameter. -/
theorem exists_align_embedding
    (E E₀ : ∀ t, InducedMap π (θ t) ρ (ψ t))
    (e e₀ : CompactChart F B →ₗ[ℂ] CompactChart F C)
    (hE : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hE₀ : ∀ t f, compactRestriction ((E₀ t).1 f) = e₀ (compactRestriction f))
    (hi : ∀ t, Function.Injective (E t).1) (hi₀ : ∀ t, Function.Injective (E₀ t).1)
    {s : ι → ℂ} (hrange : LinearMap.range (E s).1 = LinearMap.range (E₀ s).1) :
    ∃ (T : ∀ t, InducedMap π (θ t) π (θ t)) (a : CompactChart F B →ₗ[ℂ] CompactChart F B),
      (∀ t, Function.Bijective (T t).1) ∧
      (∀ t f, compactRestriction ((T t).1 f) = a (compactRestriction f)) ∧
      (∀ t f, (E t).1 ((T t).1 f) = (E₀ t).1 f) := by
  have descend (P Q : ∀ t, InducedMap π (θ t) ρ (ψ t))
      (p q : CompactChart F B →ₗ[ℂ] CompactChart F C)
      (hP : ∀ t f, compactRestriction ((P t).1 f) = p (compactRestriction f))
      (hQ : ∀ t f, compactRestriction ((Q t).1 f) = q (compactRestriction f))
      (h : LinearMap.range (P s).1 ≤ LinearMap.range (Q s).1)
      (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      ∃ g, (Q t).1 g = (P t).1 f := by
    let fₛ := changeExponents B π (θ t) (θ s) f
    obtain ⟨gₛ, hgₛ⟩ := h (LinearMap.mem_range_self (P s).1 fₛ)
    refine ⟨changeExponents B π (θ s) (θ t) gₛ, compactRestriction_injective (ψ t) ?_⟩
    rw [hQ, hP, compactRestriction_changeExponents, ← hQ s gₛ, hgₛ, hP]
    rw [compactRestriction_changeExponents]
  let R : inducedKFinite π (θ s) →ₗ[ℂ] CompactChart F B := compactRestriction
  have heR : Function.Injective (e.comp R) := by
    intro f g h
    change e (compactRestriction f) = e (compactRestriction g) at h
    rw [← hE s f, ← hE s g] at h
    exact hi s (compactRestriction_injective (ψ s) h)
  obtain ⟨L, hL⟩ := (e.comp R).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr heR)
  let a := R.comp (L.comp e₀)
  let T (t : ι → ℂ) : inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite π (θ t) :=
    (changeExponents B π (θ s) (θ t)).comp (L.comp (e₀.comp compactRestriction))
  have hT (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      compactRestriction (T t f) = a (compactRestriction f) :=
    compactRestriction_changeExponents B π (θ s) (θ t) _
  have hcomp (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      (E t).1 (T t f) = (E₀ t).1 f := by
    obtain ⟨g, hg⟩ := descend E₀ E e₀ e hE₀ hE hrange.ge t f
    rw [← hg]
    suffices heq : T t f = g from congrArg (E t).1 heq
    apply compactRestriction_injective (θ t)
    rw [hT]
    have heq : e₀ (compactRestriction f) = e (compactRestriction g) := by rw [← hE₀, ← hE, hg]
    change R (L (e₀ (compactRestriction f))) = compactRestriction g
    rw [heq]
    let gₛ := changeExponents B π (θ t) (θ s) g
    have hgₛ : R gₛ = compactRestriction g := compactRestriction_changeExponents B π (θ t) (θ s) g
    rw [← hgₛ]
    exact congrArg R (LinearMap.congr_fun hL gₛ)
  refine ⟨fun t => ⟨T t, mem_intertwiners_of_embedding (E t) (E₀ t) (T t) (hi t) (hcomp t)⟩,
    a, ?_, hT, hcomp⟩
  intro t
  constructor
  · intro f g h
    apply hi₀ t
    rw [← hcomp t f, ← hcomp t g, h]
  · intro g
    obtain ⟨f, hf⟩ := descend E E₀ e e₀ hE hE₀ hrange.le t g
    exact ⟨f, hi t ((hcomp t f).trans hf)⟩

/-- Precomposition by a family given by a fixed compact chart map leaves the
denominator unchanged. -/
def MeromorphicFamily.precompose_chart
    {A : BlockShape N} {δ : Blocks F A} {ζ : (ι → ℂ) → Fin A.length → ℂ}
    (P : MeromorphicFamily π ρ θ ψ) (E : ∀ t, InducedMap δ (ζ t) π (θ t))
    (e : CompactChart F A →ₗ[ℂ] CompactChart F B)
    (hE : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) :
    MeromorphicFamily δ ρ ζ ψ where
  den := P.den
  den_differentiable := P.den_differentiable
  den_ne_zero := P.den_ne_zero
  num t := HarishChandraPair.coefficientIntertwinersComp (E t) (P.num t)
  chartNumerator t := (P.chartNumerator t).comp e
  chartNumerator_differentiable φ := P.chartNumerator_differentiable (e φ)
  chart t f := by
    change compactRestriction ((P.num t).1 ((E t).1 f)) = P.chartNumerator t (e (compactRestriction f))
    rw [P.chart, hE]

end Langlands.NormalizedIntertwining.Archimedean
