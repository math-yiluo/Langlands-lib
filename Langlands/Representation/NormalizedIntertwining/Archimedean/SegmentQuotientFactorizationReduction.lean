import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs
import Langlands.Analysis.SeveralComplex.EntireIdentity

/-!
# The archimedean segment square from the restricted cocycle relation

Mœglin–Waldspurger (1989), §I.11 (i), p. 641, for `F = ℝ` and `F = ℂ`: the restricted cocycle
relation of §I.1 (1) implies the factorization square through the normalized segment image.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Filter
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ}

/-- A family of linear functionals `Ψ t`, holomorphic in `t` at every input, evaluated along a
family `v t` that stays in one finite-dimensional space of functions and is holomorphic at every
point, is holomorphic. -/
theorem differentiable_apply_of_mem_finiteDimensional_functionSpace {ι X Y : Type} [Fintype ι]
    (L : Submodule ℂ (X → Y → ℂ)) [FiniteDimensional ℂ L]
    (v : (ι → ℂ) → X → Y → ℂ) (hvL : ∀ t, v t ∈ L)
    (hv : ∀ x y, Differentiable ℂ fun t => v t x y)
    (Ψ : (ι → ℂ) → (X → Y → ℂ) →ₗ[ℂ] ℂ) (hΨ : ∀ φ, Differentiable ℂ fun t => Ψ t φ) :
    Differentiable ℂ fun t => Ψ t (v t) := by
  let U : (X → Y → ℂ) →ₗ[ℂ] (X × Y → ℂ) :=
    { toFun := Function.uncurry
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨J, _, p, b, _, hb⟩ := RealLeviProducts.exists_interp (L.map U)
  have hg (t : ι → ℂ) : v t = ∑ j, v t (p j).1 (p j).2 • Function.curry (b j) := by
    have h := hb (U (v t)) (Submodule.mem_map_of_mem (hvL t))
    funext x y
    have h' := congrFun h (x, y)
    simpa only [Finset.sum_apply, Pi.smul_apply, U, LinearMap.coe_mk, AddHom.coe_mk,
      Function.uncurry, Function.curry] using h'
  have he (t : ι → ℂ) :
      Ψ t (v t) = ∑ j, v t (p j).1 (p j).2 * Ψ t (Function.curry (b j)) := by
    conv_lhs => rw [hg t]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [funext he]
  exact Differentiable.fun_sum fun j _ => (hv (p j).1 (p j).2).mul (hΨ _)

/-- Two functions continuous at `t₀` that agree on a dense set agree at `t₀`. -/
theorem eq_of_continuousAt_of_eqOn_dense {ι : Type} [Fintype ι] {G₁ G₂ : (ι → ℂ) → ℂ}
    {S : Set (ι → ℂ)} (hS : Dense S) (hG : ∀ t ∈ S, G₁ t = G₂ t) {t₀ : ι → ℂ}
    (h₁ : ContinuousAt G₁ t₀) (h₂ : ContinuousAt G₂ t₀) : G₁ t₀ = G₂ t₀ := by
  have : (𝓝[S] t₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hS.closure_eq ▸ Set.mem_univ t₀)
  exact tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hG)

/-- The points at which the denominator of a meromorphic presentation does not vanish form a
dense open set. -/
theorem MeromorphicFamily.isOpen_dense_den_ne_zero {ι : Type} [Fintype ι] {B B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} (P : MeromorphicFamily π π' θ θ') :
    IsOpen {t | P.den t ≠ 0} ∧ Dense {t | P.den t ≠ 0} := by
  refine ⟨isOpen_ne_fun P.den_differentiable.continuous continuous_const,
    Langlands.Analysis.SeveralComplex.dense_ne_zero P.den_differentiable fun h => ?_⟩
  obtain ⟨t, ht⟩ := P.den_ne_zero
  exact ht (congrFun h t)

/-- The inducing character `∏_i |det m_i|^{s_i} δ_P(m)^{1/2}` at a fixed Levi element depends
continuously on a continuously varying exponent `s`. -/
theorem continuous_inducingCharacter_parameter {ι : Type} {B : BlockShape N}
    {lam : (ι → ℂ) → Fin B.length → ℂ} (hlam : Continuous lam) (m : B.Levi F) :
    Continuous fun t => inducingCharacter B (lam t) m := by
  unfold inducingCharacter
  refine continuous_finsetProd _ fun i _ => ?_
  refine Continuous.const_cpow (((continuous_apply i).comp hlam).add continuous_const)
    (Or.inl ?_)
  exact Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _))

/-- The square through `N_σ` in general shapes. Let `E(t) : I(J, μ t) → I(ρ₃, λ₃ t)` be injective
maps of `(𝔤, K)`-modules, given by one map `e` on compact charts, whose images contain the values
of `P₂`. Let `P₆ ∘ P₂` and `P₄` satisfy the cleared cocycle relation, and let `Q` satisfy
`den₆ • Q.num = Q.den • (num₆ ∘ E)`. At a point `t₀` at which `P₂`, `P₄` and `Q` are regular,
`E(t₀) h = P₂(t₀) f` implies `Q(t₀) h = P₄(t₀) f` as functions on `GL_N(F)`. -/
theorem value_eq_value_of_cleared_cocycle {ι : Type} [Fintype ι]
    {BJ B₁ B₃ B₄ B₅ : BlockShape N} {J : Blocks F BJ} {ρ : Blocks F B₁} {ρ₃ : Blocks F B₃}
    {ρ₄ : Blocks F B₄} {ρ₅ : Blocks F B₅}
    {μ : (ι → ℂ) → Fin BJ.length → ℂ} {lam₁ : (ι → ℂ) → Fin B₁.length → ℂ}
    {lam₃ : (ι → ℂ) → Fin B₃.length → ℂ} {lam₄ : (ι → ℂ) → Fin B₄.length → ℂ}
    {lam₅ : (ι → ℂ) → Fin B₅.length → ℂ}
    (P₂ : MeromorphicFamily ρ ρ₃ lam₁ lam₃) (P₆ : MeromorphicFamily ρ₃ ρ₄ lam₃ lam₄)
    (P₄ : MeromorphicFamily ρ ρ₅ lam₁ lam₅) (Q : MeromorphicFamily J ρ₄ μ lam₄)
    (E : ∀ t, InducedMap J (μ t) ρ₃ (lam₃ t)) (e : CompactChart F BJ →ₗ[ℂ] CompactChart F B₃)
    (he : ∀ t x, compactRestriction ((E t).1 x) = e (compactRestriction x))
    (hinj : ∀ t, Function.Injective (E t).1)
    (hadm : ∀ i, IsAdmissibleGKModule (ρ₃ i).gkRep)
    (hrange : ∀ t, P₂.den t ≠ 0 → ∀ x, ∃ y, (E t).1 y = (P₂.value t).1 x)
    (hcoc : ∀ t x, P₄.den t • ((P₆.num t).1 ((P₂.num t).1 x) : GeneralLinear N F → ℂ) =
      (P₂.den t * P₆.den t) • ((P₄.num t).1 x : GeneralLinear N F → ℂ))
    (hQ : ∀ t y, P₆.den t • ((Q.num t).1 y : GeneralLinear N F → ℂ) =
      Q.den t • ((P₆.num t).1 ((E t).1 y) : GeneralLinear N F → ℂ))
    (hlam₄ : Continuous lam₄) (hlam₅ : Continuous lam₅)
    {t₀ : ι → ℂ} (h₂ : P₂.den t₀ ≠ 0) (h₄ : P₄.den t₀ ≠ 0) (hq : Q.den t₀ ≠ 0)
    (f : inducedKFinite ρ (lam₁ t₀)) (h : inducedKFinite J (μ t₀))
    (hfh : (E t₀).1 h = (P₂.value t₀).1 f) :
    ((Q.value t₀).1 h : GeneralLinear N F → ℂ) = ((P₄.value t₀).1 f : GeneralLinear N F → ℂ) := by
  classical
  set φ := compactRestriction f with hφ
  obtain ⟨L, hL, hPL⟩ := P₂.exists_finiteDimensional_chartNumerator_range B₁ hadm (lam₁ t₀) f
  -- A left inverse of `e` on the compact pictures of `I(J, ·)`, which do not depend on `t`.
  set V₀ := LinearMap.range (compactRestriction (π := J) (s := μ t₀)) with hV₀
  have hV (t : ι → ℂ) (y : inducedKFinite J (μ t)) : compactRestriction y ∈ V₀ :=
    ⟨changeExponents BJ J (μ t) (μ t₀) y, compactRestriction_changeExponents BJ J _ _ y⟩
  have heinj : LinearMap.ker (e.comp V₀.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, y, rfl⟩ hy
    have hE : (E t₀).1 y = 0 := by
      apply compactRestriction_injective (π := ρ₃) (lam₃ t₀)
      rw [he, map_zero]
      exact hy
    have hy0 : y = 0 := hinj t₀ (by rw [hE, map_zero])
    subst hy0
    ext1
    simp
  obtain ⟨r, hr⟩ := (e.comp V₀.subtype).exists_leftInverse_of_injective heinj
  let r' : CompactChart F B₃ →ₗ[ℂ] CompactChart F BJ := V₀.subtype.comp r
  have hre (x : CompactChart F BJ) (hx : x ∈ V₀) : r' (e x) = x := by
    have := LinearMap.congr_fun hr ⟨x, hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp only [r', LinearMap.comp_apply, Submodule.subtype_apply, this]
  -- The values of `Q` through the compact picture.
  have hQval (t : ι → ℂ) (y : inducedKFinite J (μ t)) (x : inducedKFinite ρ (lam₁ t))
      (hx : compactRestriction x = φ) (hxy : (E t).1 y = (P₂.value t).1 x)
      (q : B₄.parabolic F) (k : unitaryCompact F N) :
      ((Q.value t).1 y).1 ((q : GeneralLinear N F) * (k : GeneralLinear N F)) =
        inducingCharacter B₄ (lam₄ t) (B₄.leviProjection F q) *
          ((Q.den t)⁻¹ * ((P₂.den t)⁻¹ *
            Q.chartNumerator t (r' (P₂.chartNumerator t φ)) k (B₄.leviProjection F q))) := by
    have hy : compactRestriction y = (P₂.den t)⁻¹ • r' (P₂.chartNumerator t φ) := by
      rw [← hre _ (hV t y), ← he, hxy, MeromorphicFamily.compactRestriction_value, hx,
        map_smul]
    rw [apply_parabolic_mul_unitary, MeromorphicFamily.compactRestriction_value, hy]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  -- The values of `P₄` through the compact picture.
  have hP₄val (t : ι → ℂ) (x : inducedKFinite ρ (lam₁ t)) (hx : compactRestriction x = φ)
      (q : B₅.parabolic F) (k : unitaryCompact F N) :
      ((P₄.value t).1 x).1 ((q : GeneralLinear N F) * (k : GeneralLinear N F)) =
        inducingCharacter B₅ (lam₅ t) (B₅.leviProjection F q) *
          ((P₄.den t)⁻¹ * P₄.chartNumerator t φ k (B₅.leviProjection F q)) := by
    rw [apply_parabolic_mul_unitary, MeromorphicFamily.compactRestriction_value, hx]
    simp only [Pi.smul_apply, smul_eq_mul]
  -- The square where all four denominators are nonzero.
  have hreg (t : ι → ℂ) (h2 : P₂.den t ≠ 0) (h4 : P₄.den t ≠ 0) (h6 : P₆.den t ≠ 0)
      (hq' : Q.den t ≠ 0) (y : inducedKFinite J (μ t)) (x : inducedKFinite ρ (lam₁ t))
      (hxy : (E t).1 y = (P₂.value t).1 x) :
      ((Q.value t).1 y : GeneralLinear N F → ℂ) = ((P₄.value t).1 x : GeneralLinear N F → ℂ) := by
    funext g
    have h₁ := congrFun (hQ t y) g
    have h₂' := congrFun (hcoc t x) g
    have h₃ : ((P₆.num t).1 ((E t).1 y) : GeneralLinear N F → ℂ) g =
        (P₂.den t)⁻¹ * ((P₆.num t).1 ((P₂.num t).1 x) : GeneralLinear N F → ℂ) g := by
      rw [hxy]
      change ((P₆.num t).1 ((P₂.den t)⁻¹ • (P₂.num t).1 x) : GeneralLinear N F → ℂ) g = _
      rw [map_smul]
      rfl
    change (Q.den t)⁻¹ * ((Q.num t).1 y : GeneralLinear N F → ℂ) g =
      (P₄.den t)⁻¹ * ((P₄.num t).1 x : GeneralLinear N F → ℂ) g
    simp only [Pi.smul_apply, smul_eq_mul] at h₁ h₂'
    rw [h₃] at h₁
    have ha : ((Q.num t).1 y : GeneralLinear N F → ℂ) g = (P₆.den t)⁻¹ * (Q.den t *
        ((P₂.den t)⁻¹ * ((P₆.num t).1 ((P₂.num t).1 x) : GeneralLinear N F → ℂ) g)) := by
      rw [← h₁]
      field_simp
    have hb : ((P₆.num t).1 ((P₂.num t).1 x) : GeneralLinear N F → ℂ) g =
        (P₄.den t)⁻¹ * (P₂.den t * P₆.den t * ((P₄.num t).1 x : GeneralLinear N F → ℂ) g) := by
      rw [← h₂']
      field_simp
    rw [ha, hb]
    field_simp
  -- Pass to the limit at `t₀`.
  funext g
  obtain ⟨q₄, k₄, hg₄⟩ := exists_parabolic_mul_unitary (B := B₄) g
  obtain ⟨q₅, k₅, hg₅⟩ := exists_parabolic_mul_unitary (B := B₅) g
  let G₁ : (ι → ℂ) → ℂ := fun t =>
    inducingCharacter B₄ (lam₄ t) (B₄.leviProjection F q₄) *
      ((Q.den t)⁻¹ * ((P₂.den t)⁻¹ *
        Q.chartNumerator t (r' (P₂.chartNumerator t φ)) k₄ (B₄.leviProjection F q₄)))
  let G₂ : (ι → ℂ) → ℂ := fun t =>
    inducingCharacter B₅ (lam₅ t) (B₅.leviProjection F q₅) *
      ((P₄.den t)⁻¹ * P₄.chartNumerator t φ k₅ (B₅.leviProjection F q₅))
  have hG₁ : ((Q.value t₀).1 h : GeneralLinear N F → ℂ) g = G₁ t₀ := by
    rw [hg₄]
    exact hQval t₀ h f rfl hfh q₄ k₄
  have hG₂ : ((P₄.value t₀).1 f : GeneralLinear N F → ℂ) g = G₂ t₀ := by
    rw [hg₅]
    exact hP₄val t₀ f rfl q₅ k₅
  rw [hG₁, hG₂]
  have hinter {s u : Set (ι → ℂ)} (hs : IsOpen s ∧ Dense s) (hu : IsOpen u ∧ Dense u) :
      IsOpen (s ∩ u) ∧ Dense (s ∩ u) :=
    ⟨hs.1.inter hu.1, hs.2.inter_of_isOpen_left hu.2 hs.1⟩
  have hS := hinter (hinter (hinter
    P₂.isOpen_dense_den_ne_zero P₄.isOpen_dense_den_ne_zero) P₆.isOpen_dense_den_ne_zero)
    Q.isOpen_dense_den_ne_zero
  refine eq_of_continuousAt_of_eqOn_dense hS.2 ?_ ?_ ?_
  · rintro t ⟨⟨⟨h2, h4⟩, h6⟩, hq'⟩
    let x := changeExponents B₁ ρ (lam₁ t₀) (lam₁ t) f
    have hx : compactRestriction x = φ := compactRestriction_changeExponents B₁ ρ _ _ f
    obtain ⟨y, hy⟩ := hrange t h2 x
    have e₁ := hQval t y x hx hy q₄ k₄
    have e₂ := hP₄val t x hx q₅ k₅
    change _ = _ at e₁ e₂
    simp only [G₁, G₂]
    rw [← e₁, ← e₂, ← hg₄, ← hg₅]
    exact congrFun (hreg t h2 h4 h6 hq' y x hy) g
  · have hD : Differentiable ℂ fun t =>
        Q.chartNumerator t (r' (P₂.chartNumerator t φ)) k₄ (B₄.leviProjection F q₄) :=
      differentiable_apply_of_mem_finiteDimensional_functionSpace L (fun t => P₂.chartNumerator t φ) hPL
        (fun x y => P₂.chartNumerator_differentiable φ x y)
        (fun t => (LinearMap.proj (B₄.leviProjection F q₄)).comp
          ((LinearMap.proj k₄).comp ((Q.chartNumerator t).comp r')))
        (fun φ' => Q.chartNumerator_differentiable (r' φ') k₄ _)
    exact (continuous_inducingCharacter_parameter hlam₄ _).continuousAt.mul
      ((Q.den_differentiable.continuous.continuousAt.inv₀ hq).mul
        ((P₂.den_differentiable.continuous.continuousAt.inv₀ h₂).mul hD.continuous.continuousAt))
  · exact (continuous_inducingCharacter_parameter hlam₅ _).continuousAt.mul
      ((P₄.den_differentiable.continuous.continuousAt.inv₀ h₄).mul
        (P₄.chartNumerator_differentiable φ k₅ _).continuous.continuousAt)

/-- Permuting the coordinates of a continuously varying exponent is continuous. -/
theorem continuous_permutedParameter {ι : Type} {B : BlockShape N} (σ : Equiv.Perm (Fin B.length))
    {lam : (ι → ℂ) → Fin B.length → ℂ} (hlam : Continuous lam) :
    Continuous fun t => permutedParameter σ (lam t) :=
  continuous_pi fun _ => (continuous_apply _).comp hlam

/-- The segment exponents `b_i - c + t_i` depend continuously on `t`. -/
theorem continuous_segmentParameter {m : ℕ} (k : Fin m → ℕ) :
    Continuous (segmentParameter k) :=
  continuous_pi fun _ => continuous_const.add (continuous_apply _)

/-- MW §I.11 (i) from §I.1 (1): the restricted cocycle relation for the archimedean data `S`
implies the square through `N_σ`. -/
theorem segmentQuotientFactorizationFor_of_restrictedCocycleFor [MeasurableSpace F]
    (S : ParameterSystem F) (hC : RestrictedCocycleFor F S) :
    SegmentQuotientFactorizationFor F S := by
  intro c m n k π hπ J _ σ w' S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂ H₄ H₆ E hE hinj hrange HN
    t₀ _ _ _ A₂ A₄ Aσ hA₂ hA₄ hAσ f h hfh
  obtain ⟨e, he⟩ := hE
  obtain ⟨P₂, hP₂, hr₂, rfl⟩ := hA₂
  obtain ⟨P₄, hP₄, hr₄, rfl⟩ := hA₄
  obtain ⟨Q, ⟨P₆, hP₆, hQ⟩, hrq, rfl⟩ := hAσ
  have hρ : ∀ i, (ρ i).IsIrreducibleAdmissible := fun _ => hπ _
  have hcoc := hC c _ S₂ ρ hρ w σ (Fin m) lam P₂ P₆ P₄ hP₂ hP₆ hP₄
  have hlam : Continuous lam :=
    continuous_permutedParameter _ (continuous_permutedParameter _ (continuous_segmentParameter k))
  refine value_eq_value_of_cleared_cocycle P₂ P₆ P₄ Q E e he hinj (fun i => (hρ _).2) ?_ ?_ hQ
    (continuous_permutedParameter _ (continuous_permutedParameter _ hlam))
    (continuous_permutedParameter _ hlam) hr₂ hr₄ hrq f h (Subtype.ext hfh)
  · intro t ht x
    have hR := hrange t (P₂.value t) ⟨P₂, hP₂, ht, rfl⟩
    have hx : (P₂.value t).1 x ∈ LinearMap.range (E t).1 := hR ▸ LinearMap.mem_range_self _ x
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  · intro t x
    exact congrArg (fun L => (L x).1) (hcoc t)

/-- MW §I.11 (i) from §I.1 (1), for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
theorem segmentQuotientFactorizationStatement_of_restrictedCocycleStatement
    (hC : RestrictedCocycleStatement) : SegmentQuotientFactorizationStatement :=
  ⟨segmentQuotientFactorizationFor_of_restrictedCocycleFor _ hC.1,
    segmentQuotientFactorizationFor_of_restrictedCocycleFor _ hC.2⟩

end Langlands.NormalizedIntertwining.Archimedean
