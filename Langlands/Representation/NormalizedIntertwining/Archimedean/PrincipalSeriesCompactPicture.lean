import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneBlockCharacter
import Langlands.Global.ArchimedeanBlockCompactLevi

/-!
# The compact picture of inductions of characters

For `F = ℝ` or `ℂ`, a block shape `B` and blocks `π_i` whose `K`-finite functions are the
multiples of functions `χ_i` with `χ_i(1) = 1` (for irreducible admissible blocks of `GL_1(F)`
these are characters, module `Archimedean.GLOneBlockCharacter`), every `K`-finite `f ∈ I(π, s)`
satisfies `f(m u k) = ∏_i |det m_i|^{s_i} δ_P(m)^{1/2} ∏_i χ_i(m_i) f(k)`. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean.PrincipalSeries

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- An embedded Levi element normalizes the unipotent radical of the standard upper block
parabolic. -/
theorem leviEmbedding_conj_mem_unipotentSubgroup (m : B.Levi F)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F) :
    B.leviEmbedding F m * u * (B.leviEmbedding F m)⁻¹ ∈ B.unipotentSubgroup F := by
  obtain ⟨u', hu', rfl⟩ := Subgroup.mem_map.mp hu
  refine Subgroup.mem_map.mpr ⟨B.leviInParabolic F m * u' * (B.leviInParabolic F m)⁻¹,
    (show (B.unipotentRadical F).Normal from inferInstance).conj_mem u' hu' _, ?_⟩
  simp [B.leviInParabolic_val]

/-- Elements of `K = O(n)` or `U(n)` have `|det k|_F = 1`. -/
theorem normalizedDeterminantAbs_eq_one {n : ℕ} {k : Langlands.GeneralLinear n F}
    (hk : k ∈ unitaryCompact F n) : normalizedDeterminantAbs F n k = 1 := by
  have hdet : ‖Matrix.det (k : Matrix (Fin n) (Fin n) F)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hk)
  apply Units.ext
  apply NNReal.eq
  rw [normalizedDeterminantAbs_apply, hdet, one_pow, Units.val_one, NNReal.coe_one]

/-- The inducing character does not change under right multiplication by a compact Levi
element. -/
theorem inducingCharacter_mul_unitary (s : Fin B.length → ℂ) (m q : B.Levi F)
    (hq : ∀ i, q i ∈ unitaryCompact F (B.size i)) :
    inducingCharacter B s (m * q) = inducingCharacter B s m := by
  simp only [inducingCharacter, Pi.mul_apply, map_mul, normalizedDeterminantAbs_eq_one (hq _),
    mul_one]

theorem inducingCharacter_one (s : Fin B.length → ℂ) :
    inducingCharacter B s (1 : B.Levi F) = 1 := by
  simp [inducingCharacter]

theorem inducingCharacter_ne_zero (s : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter B s m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  exact Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _))))

/-- The embedded compact Levi lies in `K`. -/
theorem leviEmbedding_mem_unitaryCompact (q : B.Levi F)
    (hq : ∀ i, q i ∈ unitaryCompact F (B.size i)) :
    B.leviEmbedding F q ∈ unitaryCompact F N :=
  (Langlands.Global.ArchimedeanCompactBlocks.compactLeviEmbedding F B fun i => ⟨q i, hq i⟩).2

/-- Right multiplication of the slice by a compact Levi element moves the base point. -/
theorem slice_mul_unitary (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (g : Langlands.GeneralLinear N F) (m q : B.Levi F)
    (hq : ∀ i, q i ∈ unitaryCompact F (B.size i)) :
    slice B s f g (m * q) = slice B s f (B.leviEmbedding F q * g) m := by
  simp only [slice, inducingCharacter_mul_unitary s m q hq, map_mul, mul_assoc]

/-- The slice at `1` of a right translate is the slice at the translating element. -/
theorem slice_rightTranslation_one (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (g : Langlands.GeneralLinear N F) :
    slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f) 1 =
      slice B s f g := by
  funext m
  change (inducingCharacter B s m)⁻¹ * f (B.leviEmbedding F m * 1 * g) = _
  rw [mul_one]
  rfl

/-- The slice at `1`, as a linear map. -/
def sliceOne (s : Fin B.length → ℂ) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) where
  toFun f := slice B s f 1
  map_add' f₁ f₂ := by
    funext m
    simp [slice, mul_add]
  map_smul' c f := by
    funext m
    simp only [slice, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem update_mul_mulSingle (m : B.Levi F) (l : Fin B.length)
    (y k : Langlands.GeneralLinear (B.size l) F) :
    Function.update m l (y * k) = Function.update m l y * Pi.mulSingle l k := by
  funext i
  by_cases hi : i = l
  · subst hi
    simp
  · simp [Function.update_of_ne hi, Pi.mulSingle_eq_of_ne hi]

theorem prod_update (v : ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ) (m : B.Levi F)
    (l : Fin B.length) (y : Langlands.GeneralLinear (B.size l) F) :
    ∏ i, v i (Function.update m l y i) =
      (∏ i ∈ Finset.univ.erase l, v i (m i)) * v l y := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

variable {π : Blocks F B}

/-- Fixing all Levi coordinates but one sends the tensor product `π_1 ⊗ ⋯ ⊗ π_m` into the
space of the remaining block. -/
theorem update_mem_space {φ : B.Levi F → ℂ} (hφ : φ ∈ leviProduct π) (m : B.Levi F)
    (l : Fin B.length) : (fun y => φ (Function.update m l y)) ∈ (π l).space := by
  let Ev : (B.Levi F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size l) F → ℂ) :=
    LinearMap.funLeft ℂ ℂ fun y => Function.update m l y
  have hle : leviProduct π ≤ (π l).space.comap Ev := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    show Ev (fun m' => ∏ i, (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m' i)) ∈
      (π l).space
    have h1 : Ev (fun m' => ∏ i, (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m' i)) =
        (∏ i ∈ Finset.univ.erase l, (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m i)) •
          (v l : Langlands.GeneralLinear (B.size l) F → ℂ) := by
      funext y
      change ∏ i, (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (Function.update m l y i) = _
      rw [prod_update (fun i => (v i : Langlands.GeneralLinear (B.size i) F → ℂ)) m l y]
      rfl
    rw [h1]
    exact (π l).space.smul_mem _ (v l).2
  exact hle hφ

/-- For `f ∈ I(π, s)` and `k ∈ K`, fixing all coordinates of the slice at `k` but one gives a
`K`-finite function of the remaining block. -/
theorem update_slice_mem_kFinite {s : Fin B.length → ℂ} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) {k : Langlands.GeneralLinear N F}
    (hk : k ∈ unitaryCompact F N) (m : B.Levi F) (l : Fin B.length) :
    (fun y => slice B s f k (Function.update m l y)) ∈ (π l).KFinite := by
  have hcov : f ∈ covariantFunctions π s := hf.1.2 []
  refine ⟨update_mem_space (hcov.2 k) m l, (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
  let W := Submodule.span ℂ (Set.range fun k' : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k' : _) f)
  have hW : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  let T : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size l) F → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun y => Function.update m l y) ∘ₗ sliceOne s
  have hfin : FiniteDimensional ℂ (W.map T) := inferInstance
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ : _ ≤ W.map T)
  rintro _ ⟨kl, rfl⟩
  let q : B.Levi F := Pi.mulSingle l (kl : Langlands.GeneralLinear (B.size l) F)
  have hq : ∀ i, q i ∈ unitaryCompact F (B.size i) := by
    intro i
    by_cases hi : i = l
    · subst hi
      simp only [q, Pi.mulSingle_eq_same]
      exact kl.2
    · simp only [q, Pi.mulSingle_eq_of_ne hi]
      exact one_mem _
  have hk' : B.leviEmbedding F q * k ∈ unitaryCompact F N :=
    mul_mem (leviEmbedding_mem_unitaryCompact q hq) hk
  have heq : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size l) F)
      (kl : Langlands.GeneralLinear (B.size l) F)
        (fun y => slice B s f k (Function.update m l y)) =
      T (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (B.leviEmbedding F q * k) f) := by
    funext y
    change slice B s f k (Function.update m l (y * kl)) =
      sliceOne s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (B.leviEmbedding F q * k) f) (Function.update m l y)
    rw [update_mul_mulSingle, slice_mul_unitary s f k _ q hq]
    change _ = slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (B.leviEmbedding F q * k) f) 1 (Function.update m l y)
    rw [slice_rightTranslation_one]
  show Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size l) F)
      (kl : Langlands.GeneralLinear (B.size l) F)
        (fun y => slice B s f k (Function.update m l y)) ∈ W.map T
  rw [heq]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨_, hk'⟩, rfl⟩)

variable (χ : ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ)

/-- If the `K`-finite functions of every block are the multiples of `χ_i` with `χ_i(1) = 1`,
the slice at `k ∈ K` of a `K`-finite `f ∈ I(π, s)` is `m ↦ f(k) ∏_i χ_i(m_i)`. -/
theorem slice_eq_prod (hχ1 : ∀ i, χ i 1 = 1)
    (hχ : ∀ i, ∀ φ ∈ (π i).KFinite, ∃ c : ℂ, φ = c • χ i) {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) (m : B.Levi F) :
    slice B s f k m = f k * ∏ i, χ i (m i) := by
  classical
  set φ := slice B s f k with hφ
  have hstep : ∀ (m : B.Levi F) (l : Fin B.length),
      φ m = φ (Function.update m l 1) * χ l (m l) := by
    intro m l
    obtain ⟨c, hc⟩ := hχ l _ (update_slice_mem_kFinite hf hk m l)
    have h1 := congrFun hc 1
    have h2 := congrFun hc (m l)
    simp only [Pi.smul_apply, smul_eq_mul, hχ1 l, mul_one] at h1 h2
    rw [Function.update_eq_self] at h2
    rw [hφ, h2, h1]
  have hind : ∀ S : Finset (Fin B.length), ∀ m : B.Levi F, (∀ i ∉ S, m i = 1) →
      φ m = φ 1 * ∏ i ∈ S, χ i (m i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro m hm
      have hm1 : m = 1 := funext fun i => hm i (Finset.notMem_empty i)
      rw [hm1, Finset.prod_empty, mul_one]
    | insert a S haS ih =>
      intro m hm
      have hupd : ∀ i ∉ S, Function.update m a 1 i = 1 := by
        intro i hi
        by_cases hia : i = a
        · subst hia
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne hia]
          exact hm i fun h => (Finset.mem_insert.mp h).elim hia hi
      rw [hstep m a, ih _ hupd, Finset.prod_insert haS]
      have hprod : ∏ i ∈ S, χ i (Function.update m a 1 i) = ∏ i ∈ S, χ i (m i) :=
        Finset.prod_congr rfl fun i hi =>
          by rw [Function.update_of_ne (by rintro rfl; exact haS hi)]
      rw [hprod]
      ring
  have hφ1 : φ 1 = f k := by
    simp only [hφ, slice, inducingCharacter_one, inv_one, one_mul, map_one]
  rw [hind Finset.univ m (fun i hi => absurd (Finset.mem_univ i) hi), hφ1]

/-- The values of a `K`-finite `f ∈ I(π, s)` on `P K`:
`f(m u k) = ∏_i |det m_i|^{s_i} δ_P(m)^{1/2} ∏_i χ_i(m_i) f(k)`. -/
theorem apply_leviEmbedding_mul_mul (hχ1 : ∀ i, χ i 1 = 1)
    (hχ : ∀ i, ∀ φ ∈ (π i).KFinite, ∃ c : ℂ, φ = c • χ i) {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s) (m : B.Levi F)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    f (B.leviEmbedding F m * u * k) = inducingCharacter B s m * (∏ i, χ i (m i)) * f k := by
  have hcov : f ∈ covariantFunctions π s := hf.1.2 []
  have h1 : f (B.leviEmbedding F m * u * k) = f (B.leviEmbedding F m * k) := by
    have := hcov.1 _ (leviEmbedding_conj_mem_unipotentSubgroup m hu) (B.leviEmbedding F m * k)
    rw [← this]
    congr 1
    group
  have h2 := slice_eq_prod χ hχ1 hχ hf hk m
  simp only [slice] at h2
  rw [h1, mul_assoc, mul_comm (∏ i, χ i (m i)) (f k), ← h2, ← mul_assoc,
    mul_inv_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

end Langlands.NormalizedIntertwining.Archimedean.PrincipalSeries
