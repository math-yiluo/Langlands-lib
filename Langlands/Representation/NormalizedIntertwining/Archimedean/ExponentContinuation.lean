import Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentWeightCalculus
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation

/-!
# Continuation of families of maps between block inductions

Let `A(t) : I(π, θ(t)) → I(π', θ'(t))` be maps of `(𝔤, K)`-modules between inductions of
arbitrary blocks, given for `t` in a nonempty open set `C`, with `θ`, `θ'` holomorphic. If
`den` is entire and nonzero on `C`, the compact pictures of `den(t) A(t)` on vectors with a
fixed compact picture agree on `C` with entire functions, and for each such vector they lie
in one finite-dimensional space, then `A` has a meromorphic presentation with denominator
`den` whose value at every `t ∈ C` is `A(t)`. The proof changes the inducing exponents with
`changeExponents` and uses the formula `inducedLie_changeExponents` of the module
`Archimedean.ExponentWeightCalculus`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Continuation -/

/-- Continuation of a family of `(𝔤, K)`-maps `A(t) : I(π, θ(t)) → I(π', θ'(t))` between
inductions of arbitrary blocks, given on a nonempty open set `C`, with `θ`, `θ'`
holomorphic. Suppose `den` is entire and nonzero on `C`; for every `f₀ ∈ I(π, 0)` the compact
pictures of `A(s)(f₀ read in I(π, θ(s)))`, `s ∈ C`, lie in one finite-dimensional space; and
each compact-picture coefficient of `den(s) A(s)(f₀ read in I(π, θ(s)))` agrees on `C` with
an entire function. Then `A` has a meromorphic presentation along `θ`, `θ'` with denominator
`den` whose value at every `s ∈ C` is `A(s)`. -/
theorem MeromorphicFamily.exists_of_continuation {ι : Type} [Fintype ι] {B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (hθ : ∀ l, Differentiable ℂ fun t => θ t l) (hθ' : ∀ l, Differentiable ℂ fun t => θ' t l)
    {C : Set (ι → ℂ)} (hC : IsOpen C) (hne : C.Nonempty)
    (A : ∀ t, InducedMap π (θ t) π' (θ' t)) {den : (ι → ℂ) → ℂ}
    (hden : Differentiable ℂ den) (hden_ne : ∀ s ∈ C, den s ≠ 0)
    (hL : ∀ f : inducedKFinite π 0, ∃ L : Submodule ℂ (CompactChart F B'),
      FiniteDimensional ℂ L ∧
        ∀ s ∈ C, compactRestriction ((A s).1 (changeExponents B π 0 (θ s) f)) ∈ L)
    (hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact F N) (m : B'.Levi F),
      ∃ G : (ι → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ s ∈ C,
        G s = den s * compactRestriction ((A s).1 (changeExponents B π 0 (θ s) f)) k m) :
    ∃ P : MeromorphicFamily π π' θ θ', P.den = den ∧ ∀ s ∈ C, P.value s = A s := by
  classical
  let E := changeExponents (B := B) (F := F)
  let E' := changeExponents (B := B') (F := F)
  -- Uncurried compact pictures.
  let U : CompactChart F B' →ₗ[ℂ] (unitaryCompact F N × B'.Levi F → ℂ) :=
    { toFun := Function.uncurry
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let c' : inducedKFinite π' 0 →ₗ[ℂ] (unitaryCompact F N × B'.Levi F → ℂ) :=
    U ∘ₗ compactRestriction (π := π') (s := 0)
  have hc' : Function.Injective c' := by
    intro f h hfh
    apply compactRestriction_injective (π := π') 0
    funext k m
    exact congrFun hfh (k, m)
  have hc'E : ∀ r (w : inducedKFinite π' r), c' (E' π' r 0 w) = U (compactRestriction w) := by
    intro r w
    change U (compactRestriction (changeExponents B' π' r 0 w)) = _
    rw [compactRestriction_changeExponents]
  -- The continued coefficients `Φ`.
  let a : (ι → ℂ) → inducedKFinite π 0 →ₗ[ℂ] (unitaryCompact F N × B'.Levi F → ℂ) := fun s =>
    den s • (U ∘ₗ compactRestriction ∘ₗ (A s).1 ∘ₗ E π 0 (θ s))
  obtain ⟨Φ, hΦd, hΦC⟩ := exists_entire_extension a hC hne fun v p => by
    obtain ⟨G, hGd, hGC⟩ := hG v p.1 p.2
    exact ⟨G, hGd, fun s hs => hGC s hs⟩
  have hΦC' : ∀ s ∈ C, ∀ v,
      Φ s v = c' (E' π' (θ' s) 0 (den s • (A s).1 (E π 0 (θ s) v))) := by
    intro s hs v
    rw [hΦC s hs, hc'E, map_smul]
    rfl
  -- Landing in the compact pictures of `I(π', 0)`, by interpolation.
  have hland : ∀ v : inducedKFinite π 0, ∃ (J : Type) (_ : Fintype J)
      (p : J → unitaryCompact F N × B'.Levi F) (b : J → inducedKFinite π' 0),
      ∀ t, Φ t v = ∑ j, Φ t v (p j) • c' (b j) := by
    intro v
    obtain ⟨L, hLfin, hLv⟩ := hL v
    let W := LinearMap.range c' ⊓ L.map U
    have : FiniteDimensional ℂ W :=
      Submodule.finiteDimensional_of_le (inf_le_right : W ≤ L.map U)
    obtain ⟨J, hJ, p, b, hbW, hb⟩ := RealLeviProducts.exists_interp W
    choose b' hb' using fun j => LinearMap.mem_range.mp (Submodule.mem_inf.mp (hbW j)).1
    refine ⟨J, hJ, p, b', fun t => ?_⟩
    have hC' : ∀ s ∈ C, Φ s v ∈ W := by
      intro s hs
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [hΦC' s hs v]
        exact LinearMap.mem_range_self _ _
      · rw [hΦC s hs]
        exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hLv s hs))
    funext q
    have heq := Langlands.Analysis.eq_of_differentiable_eqOn_open (hΦd v q)
      (Differentiable.fun_sum fun j _ => (hΦd v (p j)).mul_const (b j q)) hC hne
      fun s hs => by
        have := congrFun (hb (Φ s v) (hC' s hs)) q
        simpa [Finset.sum_apply] using this
    have := congrFun heq t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb'] at this ⊢
    exact this
  choose J hJ p b hrep using hland
  have hmem : ∀ t v, Φ t v ∈ LinearMap.range c' := by
    intro t v
    rw [hrep v t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  let e := LinearEquiv.ofInjective c' hc'
  let Num : (ι → ℂ) → inducedKFinite π 0 →ₗ[ℂ] inducedKFinite π' 0 := fun t =>
    e.symm.toLinearMap ∘ₗ (Φ t).codRestrict _ (fun v => hmem t v)
  have hNum : ∀ t v, c' (Num t v) = Φ t v := by
    intro t v
    change c' (e.symm ⟨Φ t v, hmem t v⟩) = Φ t v
    rw [← LinearEquiv.ofInjective_apply (h := hc'), LinearEquiv.apply_symm_apply]
  have hNum_rep : ∀ t v, Num t v = ∑ j, Φ t v (p v j) • b v j := by
    intro t v
    apply hc'
    rw [hNum, map_sum]
    simp only [map_smul]
    exact hrep v t
  have hNumd : ∀ (Λ : inducedKFinite π' 0 →ₗ[ℂ] ℂ) v, Differentiable ℂ fun t => Λ (Num t v) := by
    intro Λ v
    simp only [hNum_rep, map_sum, map_smul, smul_eq_mul]
    exact Differentiable.fun_sum fun j _ => (hΦd v (p v j)).mul_const _
  have hNumC : ∀ s ∈ C, ∀ v, Num s v = E' π' (θ' s) 0 (den s • (A s).1 (E π 0 (θ s) v)) := by
    intro s hs v
    apply hc'
    rw [hNum, hΦC' s hs]
  have hNumK : ∀ t q v, Num t (inducedRep π 0 q v) = inducedRep π' 0 q (Num t v) := by
    intro t q v
    apply hc'
    funext x
    have hR : c' (inducedRep π' 0 q (Num t v)) x = Φ t v (x.1 * unitaryToCompact q, x.2) := by
      change compactRestriction (inducedRep π' 0 q (Num t v)) x.1 x.2 = _
      rw [compactRestriction_inducedRep', ← hNum]
      rfl
    rw [hR, hNum]
    have heq := Langlands.Analysis.eq_of_differentiable_eqOn_open (hΦd (inducedRep π 0 q v) x)
      (hΦd v (x.1 * unitaryToCompact q, x.2)) hC hne fun s hs => by
        rw [hΦC' s hs, hΦC' s hs]
        change compactRestriction _ x.1 x.2 = compactRestriction _ (x.1 * unitaryToCompact q) x.2
        rw [changeExponents_inducedRep,
          (HarishChandraPair.mem_coefficientIntertwiners.mp (A s).2).1, ← map_smul,
          changeExponents_inducedRep, compactRestriction_inducedRep']
    exact congrFun heq t
  -- The numerators.
  let num : ∀ t, inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite π' (θ' t) := fun t =>
    E' π' 0 (θ' t) ∘ₗ Num t ∘ₗ E π (θ t) 0
  have hnum_apply : ∀ t f, num t f = E' π' 0 (θ' t) (Num t (E π (θ t) 0 f)) := fun _ _ => rfl
  have hnumC : ∀ s ∈ C, num s = den s • (A s).1 := by
    intro s hs
    refine LinearMap.ext fun f => ?_
    rw [hnum_apply, hNumC s hs]
    simp only [E, E', changeExponents_changeExponents, changeExponents_self,
      LinearMap.smul_apply]
  have hnumK : ∀ t q f, num t (inducedRep π (θ t) q f) = inducedRep π' (θ' t) q (num t f) := by
    intro t q f
    rw [hnum_apply, hnum_apply]
    simp only [E, E', changeExponents_inducedRep, hNumK]
  have hlie : ∀ t (X : Matrix (Fin N) (Fin N) F) f,
      num t (inducedLie π (θ t) (1 ⊗ₜ X) f) = inducedLie π' (θ' t) (1 ⊗ₜ X) (num t f) := by
    intro t X f
    obtain ⟨f₀, rfl⟩ : ∃ f₀, E π 0 (θ t) f₀ = f :=
      ⟨E π (θ t) 0 f, by simp only [E, changeExponents_changeExponents, changeExponents_self]⟩
    -- Both sides, read in `I(π', 0)`, are entire in the parameter.
    have hF1 : ∀ r q,
        c' (E' π' (θ' r) 0 (num r (inducedLie π (θ r) (1 ⊗ₜ X) (E π 0 (θ r) f₀)))) q =
          Φ r (inducedLie π 0 (1 ⊗ₜ X) f₀) q +
            ∑ l, θ r l * Φ r (exponentCorrection π 0 l X f₀) q := by
      intro r q
      rw [hnum_apply]
      simp only [E, E', inducedLie_changeExponents, changeExponents_changeExponents,
        changeExponents_self, Pi.zero_apply, sub_zero, hNum, map_add, map_sum, map_smul,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hF2 : ∀ r q,
        c' (E' π' (θ' r) 0 (inducedLie π' (θ' r) (1 ⊗ₜ X) (num r (E π 0 (θ r) f₀)))) q =
          c' (inducedLie π' 0 (1 ⊗ₜ X) (Num r f₀)) q +
            ∑ l, θ' r l * c' (exponentCorrection π' 0 l X (Num r f₀)) q := by
      intro r q
      rw [hnum_apply]
      simp only [E, E', inducedLie_changeExponents, changeExponents_changeExponents,
        changeExponents_self, Pi.zero_apply, sub_zero, map_add, map_sum, map_smul,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- On `C` the two sides agree, since `A(s)` commutes with the right derivatives.
    have hC1 : ∀ s ∈ C, ∀ q,
        c' (E' π' (θ' s) 0 (num s (inducedLie π (θ s) (1 ⊗ₜ X) (E π 0 (θ s) f₀)))) q =
          c' (E' π' (θ' s) 0 (inducedLie π' (θ' s) (1 ⊗ₜ X) (num s (E π 0 (θ s) f₀)))) q := by
      intro s hs q
      rw [hnumC s hs]
      simp only [LinearMap.smul_apply,
        (HarishChandraPair.mem_coefficientIntertwiners.mp (A s).2).2, map_smul]
    have key : ∀ q,
        c' (E' π' (θ' t) 0 (num t (inducedLie π (θ t) (1 ⊗ₜ X) (E π 0 (θ t) f₀)))) q =
          c' (E' π' (θ' t) 0 (inducedLie π' (θ' t) (1 ⊗ₜ X) (num t (E π 0 (θ t) f₀)))) q := by
      intro q
      have hd1 : Differentiable ℂ fun r =>
          c' (E' π' (θ' r) 0 (num r (inducedLie π (θ r) (1 ⊗ₜ X) (E π 0 (θ r) f₀)))) q := by
        simp only [hF1]
        exact (hΦd _ q).add (Differentiable.fun_sum fun l _ => (hθ l).mul (hΦd _ q))
      have hd2 : Differentiable ℂ fun r =>
          c' (E' π' (θ' r) 0 (inducedLie π' (θ' r) (1 ⊗ₜ X) (num r (E π 0 (θ r) f₀)))) q := by
        simp only [hF2]
        let ev : (unitaryCompact F N × B'.Levi F → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj q
        exact (hNumd (ev ∘ₗ c' ∘ₗ inducedLie π' 0 (1 ⊗ₜ X)) f₀).add
          (Differentiable.fun_sum fun l _ =>
            (hθ' l).mul (hNumd (ev ∘ₗ c' ∘ₗ exponentCorrection π' 0 l X) f₀))
      exact congrFun (Langlands.Analysis.eq_of_differentiable_eqOn_open hd1 hd2 hC hne
        fun s hs => hC1 s hs q) t
    apply compactRestriction_injective (π := π') (θ' t)
    funext k m
    have := key (k, m)
    rwa [hc'E, hc'E] at this
  -- The compact charts.
  have hcinj := compactRestriction_injective (π := π) 0
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl
    (LinearMap.range (compactRestriction (π := π) (s := 0)))
  let pr : CompactChart F B →ₗ[ℂ] inducedKFinite π 0 :=
    LinearMap.linearProjOfIsCompl Q _ hcinj hQ
  have hpr : ∀ f, pr (compactRestriction f) = f := fun f =>
    LinearMap.linearProjOfIsCompl_apply_left Q _ hcinj hQ f
  have hchart : ∀ t (f : inducedKFinite π (θ t)),
      compactRestriction (num t f) = compactRestriction (Num t (pr (compactRestriction f))) := by
    intro t f
    have h1 : E π (θ t) 0 f = pr (compactRestriction f) := by
      rw [← hpr (E π (θ t) 0 f)]
      simp only [E, compactRestriction_changeExponents]
    rw [hnum_apply, h1]
    simp only [E', compactRestriction_changeExponents]
  obtain ⟨s₀, hs₀⟩ := hne
  let P : MeromorphicFamily π π' θ θ' :=
    { den := den
      den_differentiable := hden
      den_ne_zero := ⟨s₀, hden_ne s₀ hs₀⟩
      chartNumerator := fun t => compactRestriction ∘ₗ Num t ∘ₗ pr
      chartNumerator_differentiable := fun φ k m => by
        let Λ : inducedKFinite π' 0 →ₗ[ℂ] ℂ :=
          LinearMap.proj m ∘ₗ LinearMap.proj k ∘ₗ compactRestriction
        exact hNumd Λ (pr φ)
      num := fun t => ⟨num t, mem_coefficientIntertwiners_of_real (num t) (hnumK t) (hlie t)⟩
      chart := hchart }
  refine ⟨P, rfl, fun s hs => ?_⟩
  apply Subtype.ext
  change (den s)⁻¹ • num s = (A s).1
  rw [hnumC s hs, inv_smul_smul₀ (hden_ne s hs)]

end Langlands.NormalizedIntertwining.Archimedean
