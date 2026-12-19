import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral

/-! # The normalized constant term on Schwartz–Bruhat tests

`ParabolicChart.constant` sends a test function on `X` to a test function on `Y`,
complex linearly, for a continuous character `ω`. The compact subgroup `K` and the
closed embedding `Y × U → X` confine the integrand to a compact set uniformly in
`(y, u)`; local constancy in `y` follows by a compact-tube argument. The theorem
`parabolicTest` proves `ParabolicTestStatement`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory HarmonicAnalysis Filter Topology Function

universe u v w z

namespace ParabolicChart

section Conjugation

variable {G : Type u} [Group G] {X : Type v} (B : TwistedSpace G X)

/-- Conjugation by the identity is the identity. -/
theorem conj_one (p : X) : B.conj 1 p = p := by
  rw [TwistedSpace.conj, inv_one, B.one_left, B.right_one]

/-- Conjugation by `k⁻¹` undoes conjugation by `k`. -/
theorem conj_inv_conj (k : G) (p : X) : B.conj k⁻¹ (B.conj k p) = p := by
  rw [← B.conj_mul, mul_inv_cancel, conj_one]

/-- Conjugation is jointly continuous on a topological twisted space. -/
theorem continuous_conj [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    (h : B.IsTopological) : Continuous (fun q : G × X => B.conj q.1 q.2) := by
  unfold TwistedSpace.conj
  exact h.continuous_right.comp
    ((h.continuous_left.comp (continuous_fst.inv.prodMk continuous_snd)).prodMk
      continuous_fst)

end Conjugation

variable {G : Type u} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)

/-- The Levi inclusion `j` is continuous, being the closed embedding at `u = 1`. -/
theorem continuous_j : Continuous P.j := by
  have h : P.j =
      (fun q : Y × P.U => B.right (P.j q.1) q.2.val) ∘ (fun y => (y, (1 : P.U))) := by
    funext y
    simp only [comp_apply, OneMemClass.coe_one, B.right_one]
  rw [h]
  exact P.product.continuous.comp (continuous_id.prodMk continuous_const)

/-- The point `k⁻¹ j(y) u k` as a continuous function of `(y, u, k)`. -/
theorem continuous_conjRight [IsTopologicalGroup G] :
    Continuous fun q : Y × (P.U × P.K) =>
      B.conj q.2.2.val (B.right (P.j q.1) q.2.1.val) :=
  (continuous_conj B P.ambient).comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
      (P.ambient.continuous_right.comp ((P.continuous_j.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))))

/-- The pairs `(y, u)` for which some `k ∈ K` conjugates `j(y)u` into `S`. -/
def conjPreimage (S : Set X) : Set (Y × P.U) :=
  (fun q : Y × P.U => B.right (P.j q.1) q.2.val) ⁻¹'
    ((fun q : G × X => B.conj q.1⁻¹ q.2) '' ((P.K : Set G) ×ˢ S))

/-- For compact `S`, the set `conjPreimage S` is compact. -/
theorem isCompact_conjPreimage [IsTopologicalGroup G] {S : Set X} (hS : IsCompact S) :
    IsCompact (P.conjPreimage S) :=
  P.product.isProperMap.isCompact_preimage ((P.compact.prod hS).image
    ((continuous_conj B P.ambient).comp (continuous_fst.inv.prodMk continuous_snd)))

/-- If `k⁻¹ j(y) u k ∈ S` for some `k ∈ K`, then `(y, u) ∈ conjPreimage S`. -/
theorem mem_conjPreimage {S : Set X} {y : Y} {u : P.U} (k : P.K)
    (h : B.conj k.val (B.right (P.j y) u.val) ∈ S) : (y, u) ∈ P.conjPreimage S :=
  ⟨(k.val, B.conj k.val (B.right (P.j y) u.val)), ⟨k.property, h⟩,
    conj_inv_conj B k.val _⟩

/-- A nonzero value of the integrand puts `(y, u)` in `conjPreimage (tsupport f)`. -/
theorem mem_conjPreimage_tsupport (f : SchwartzBruhat X) {y : Y} {u : P.U} (k : P.K)
    (h : f (B.conj k.val (B.right (P.j y) u.val)) ≠ 0) :
    (y, u) ∈ P.conjPreimage (tsupport (f : X → ℂ)) :=
  P.mem_conjPreimage k (subset_tsupport _ h)

/-- The integrand of `constant` at `y` is integrable on `U × K`. -/
theorem integrable_constant [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] (ω : G →* ℂˣ) (hω : Continuous fun g => (ω g : ℂ))
    (f : SchwartzBruhat X) (y : Y) :
    Integrable (fun z : P.U × P.K =>
      (ω z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j y) z.1.val))) (P.du.prod P.dk) := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  have hQ := P.isCompact_conjPreimage f.hasCompactSupport
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (hω.comp (continuous_subtype_val.comp continuous_snd)).mul
      (f.continuous.comp (P.continuous_conjRight.comp
        (continuous_const.prodMk continuous_id)))
  · refine HasCompactSupport.intro ((hQ.image continuous_snd).prod isCompact_univ) ?_
    intro q hq
    by_contra h
    exact hq ⟨⟨(y, q.1), P.mem_conjPreimage_tsupport f q.2 (right_ne_zero_of_mul h), rfl⟩,
      Set.mem_univ _⟩

/-- The integrand at `y` vanishes unless `y` lies in the first projection of
`conjPreimage (tsupport f)`. -/
theorem integrand_eq_zero (f : SchwartzBruhat X) {y : Y}
    (hy : y ∉ Prod.fst '' P.conjPreimage (tsupport (f : X → ℂ))) (q : P.U × P.K) :
    f (B.conj q.2.val (B.right (P.j y) q.1.val)) = 0 := by
  by_contra h
  exact hy ⟨(y, q.1), P.mem_conjPreimage_tsupport f q.2 h, rfl⟩

/-- The support of `constant ω f` lies in the first projection of
`conjPreimage (tsupport f)`. -/
theorem support_constant_subset (ω : G →* ℂˣ) (f : SchwartzBruhat X) :
    support (P.constant ω f) ⊆ Prod.fst '' P.conjPreimage (tsupport (f : X → ℂ)) := by
  intro y hy
  by_contra h
  apply hy
  simp only [constant, P.integrand_eq_zero f h, mul_zero, integral_zero]

/-- The function `constant ω f` has compact support. -/
theorem hasCompactSupport_constant [IsTopologicalGroup G] [T2Space Y] (ω : G →* ℂˣ)
    (f : SchwartzBruhat X) : HasCompactSupport (P.constant ω f) :=
  HasCompactSupport.intro
    ((P.isCompact_conjPreimage f.hasCompactSupport).image continuous_fst)
    fun _ hy => notMem_support.mp fun h => hy (P.support_constant_subset ω f h)

/-- A compact-tube argument proves local constancy of `constant`. -/
theorem isLocallyConstant_constant [IsTopologicalGroup G] (ω : G →* ℂˣ)
    (f : SchwartzBruhat X) : IsLocallyConstant (P.constant ω f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y₀
  have : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  have hQ := P.isCompact_conjPreimage f.hasCompactSupport
  have hK : IsCompact
      ((Prod.snd '' P.conjPreimage (tsupport (f : X → ℂ))) ×ˢ (Set.univ : Set P.K)) :=
    (hQ.image continuous_snd).prod isCompact_univ
  have he : ∀ᶠ y in 𝓝 y₀,
      ∀ q ∈ (Prod.snd '' P.conjPreimage (tsupport (f : X → ℂ))) ×ˢ (Set.univ : Set P.K),
        f (B.conj q.2.val (B.right (P.j y) q.1.val)) =
          f (B.conj q.2.val (B.right (P.j y₀) q.1.val)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro q _
    have h₁ : IsLocallyConstant fun r : Y × (P.U × P.K) =>
        f (B.conj r.2.2.val (B.right (P.j r.1) r.2.1.val)) :=
      f.locallyConstant.comp_continuous P.continuous_conjRight
    have h₂ : IsLocallyConstant fun r : Y × (P.U × P.K) =>
        f (B.conj r.2.2.val (B.right (P.j y₀) r.2.1.val)) :=
      f.locallyConstant.comp_continuous
        (P.continuous_conjRight.comp (continuous_const.prodMk continuous_snd))
    filter_upwards [h₁.eventually_eq (y₀, q), h₂.eventually_eq (y₀, q)] with r hr hr'
    exact hr.trans hr'.symm
  filter_upwards [he, P.smooth.eventually_eq y₀] with y hy hr
  have hpt : ∀ q : P.U × P.K, f (B.conj q.2.val (B.right (P.j y) q.1.val)) =
      f (B.conj q.2.val (B.right (P.j y₀) q.1.val)) := by
    intro q
    by_cases hq : q.1 ∈ Prod.snd '' P.conjPreimage (tsupport (f : X → ℂ))
    · exact hy q ⟨hq, Set.mem_univ _⟩
    · have h₁ : f (B.conj q.2.val (B.right (P.j y) q.1.val)) = 0 := by
        by_contra h
        exact hq ⟨(y, q.1), P.mem_conjPreimage_tsupport f q.2 h, rfl⟩
      have h₂ : f (B.conj q.2.val (B.right (P.j y₀) q.1.val)) = 0 := by
        by_contra h
        exact hq ⟨(y₀, q.1), P.mem_conjPreimage_tsupport f q.2 h, rfl⟩
      rw [h₁, h₂]
  simp only [constant, hpt, hr]

/-- The normalized constant term as a complex linear map of Schwartz–Bruhat spaces. -/
def constantTest [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] [T2Space Y] (ω : G →* ℂˣ) (hω : Continuous fun g => (ω g : ℂ)) :
    SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y where
  toFun f := ⟨P.constant ω f, P.isLocallyConstant_constant ω f,
    P.hasCompactSupport_constant ω f⟩
  map_add' f g := by
    ext y
    change P.constant ω (f + g) y = P.constant ω f y + P.constant ω g y
    simp only [constant]
    rw [← mul_add, ← integral_add (P.integrable_constant ω hω f y)
      (P.integrable_constant ω hω g y)]
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext y
    change P.constant ω (c • f) y = c * P.constant ω f y
    simp only [constant, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm c, ← integral_const_mul c]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun q => mul_left_comm _ _ _)

/-- The evaluation law of `constantTest`. -/
@[simp]
theorem constantTest_apply [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] [T2Space Y] (ω : G →* ℂˣ)
    (hω : Continuous fun g => (ω g : ℂ)) (f : SchwartzBruhat X) (y : Y) :
    P.constantTest ω hω f y = P.constant ω f y := rfl

end ParabolicChart

/-- For a continuous character `ω`, the normalized constant term `ParabolicChart.constant`
is the evaluation law of a unique complex linear map of Schwartz–Bruhat spaces. -/
theorem parabolicTest : ParabolicTestStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ Y _ _ B C P ω hω
  refine ⟨P.constantTest ω hω, fun f y => rfl, fun T hT => ?_⟩
  ext f y
  exact hT f y

end Langlands.Endoscopy.SimultaneousTransfer
