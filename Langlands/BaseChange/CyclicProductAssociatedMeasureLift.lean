import Langlands.BaseChange.CyclicProductNormCoordinates

/-! # Lifting measure association from the field factor of a cyclic product

Let `E ≃ L^{m+1}` be cyclic product coordinates, with `σ` shifting the coordinates and acting by
`τ` on the wrap-around. Norm association of the ordered product `ẑ` of the coordinates of
`δ ∈ GL_n(E)` with `γ ∈ GL_n(F)`, through a conjugator `b ∈ GL_n(L)`, lifts to norm association
of `δ` with `γ`. If moreover conjugation by `b` carries a measure on the `τ`-centralizer of `ẑ`
to the base change of a measure on the centralizer of `γ`, then the lifted conjugator carries
the corresponding measure on the `σ`-centralizer of `δ` to the base change of the same measure:
the measures are associated. -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

universe u v w

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
variable {L : Type w} [CommRing L] [Algebra F L]
variable [TopologicalSpace E] [TopologicalSpace L] {m n : ℕ}
variable (c : E ≃ₐ[F] (Fin (m + 1) → L)) (hc : Continuous c) (hc' : Continuous c.symm)

local notation "κ" => cyclicProductGLCoordinates (n := n) c hc hc'

variable {σ : E ≃ₐ[F] E} {τ : L ≃ₐ[F] L}
variable (hshift : ∀ (x : E) (i : Fin m), c (σ x) i.castSucc = c x i.succ)
variable (hwrap : ∀ x : E, c (σ x) (Fin.last m) = τ (c x 0))

include hshift in
/-- The first coordinate of the `i`-th Frobenius iterate is the `i`-th coordinate. -/
theorem cyclicProductGLCoordinates_iterate_zero (x : GeneralLinear n E) (i : Fin (m + 1)) :
    κ (entrywiseAut (σ ^ i.val) n x) 0 = κ x i := by
  induction i using Fin.induction generalizing x with
  | zero => simp [entrywiseAut_one_apply]
  | succ i ih =>
    change κ (entrywiseAut (σ ^ (i.val + 1)) n x) 0 = κ x i.succ
    rw [pow_succ, entrywiseAut_mul_apply]
    have hi := ih (entrywiseAut σ n x)
    simp only [Fin.val_castSucc] at hi
    exact hi.trans (cyclicProductGLCoordinates_shift c hc hc' hshift x i)

include hshift in
/-- The coordinates of a cyclic norm are conjugate to its first coordinate through the
partial norms. -/
theorem cyclicProductGLCoordinates_cyclicNorm_conj (l : ℕ) (hσ : σ ^ l = 1)
    (x : GeneralLinear n E) (i : Fin (m + 1)) :
    κ (cyclicNorm σ l x) i = (κ (cyclicNorm σ i.val x) 0)⁻¹ *
      κ (cyclicNorm σ l x) 0 * κ (cyclicNorm σ i.val x) 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [← cyclicProductGLCoordinates_shift c hc hc' hshift, entrywiseAut_cyclicNorm,
      hσ, entrywiseAut_one_apply, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply,
      Pi.inv_apply, ih]
    rw [Fin.val_succ, cyclicNorm_succ, map_mul, Pi.mul_apply]
    have hi := cyclicProductGLCoordinates_iterate_zero c hc hc' hshift x i.castSucc
    simp only [Fin.val_castSucc] at hi ⊢
    rw [hi]
    group

omit [TopologicalSpace E] in
/-- An element of the `σ`-centralizer of `x` intertwines the partial norms with its Frobenius
iterates. -/
theorem cyclicNorm_mul_entrywiseAut_of_mem_sigmaCentralizer {x g : GeneralLinear n E}
    (hg : g ∈ sigmaCentralizer σ n x) (k : ℕ) :
    cyclicNorm σ k x * entrywiseAut (σ ^ k) n g = g * cyclicNorm σ k x := by
  have h1 : x * entrywiseAut σ n g = g * x := by
    have h := (TraceFormula.mem_twistedCentralizer _ _ _).mp hg
    calc x * entrywiseAut σ n g = g * (g⁻¹ * x * entrywiseAut σ n g) := by group
      _ = g * x := by rw [h]
  induction k with
  | zero => simp [entrywiseAut_one_apply]
  | succ k ih =>
    rw [cyclicNorm_succ, pow_succ, entrywiseAut_mul_apply, mul_assoc, ← map_mul, h1, map_mul,
      ← mul_assoc, ih, mul_assoc]

include hshift in
/-- The coordinates of an element of the `σ`-centralizer are conjugate to its first coordinate
through the partial norms. -/
theorem cyclicProductGLCoordinates_sigmaCentralizer_conj {x g : GeneralLinear n E}
    (hg : g ∈ sigmaCentralizer σ n x) (i : Fin (m + 1)) :
    κ g i = (κ (cyclicNorm σ i.val x) 0)⁻¹ * κ g 0 * κ (cyclicNorm σ i.val x) 0 := by
  have h := congrArg (fun z : GeneralLinear n E => κ z 0)
    (cyclicNorm_mul_entrywiseAut_of_mem_sigmaCentralizer hg i.val)
  simp only [map_mul, Pi.mul_apply, cyclicProductGLCoordinates_iterate_zero c hc hc' hshift] at h
  rw [mul_assoc, ← h]
  group

/-- The lifted conjugator: its `i`-th coordinate is `b` translated by the inverse of the
first coordinate of the `i`-th partial norm. -/
def cyclicProductAssociatedLift (x : GeneralLinear n E) (b : GeneralLinear n L) :
    GeneralLinear n E :=
  (κ).symm fun i => (κ (cyclicNorm σ i.val x) 0)⁻¹ * b

include hshift hwrap in
/-- The lifted conjugator realizes norm association of `x` with `γ`. -/
theorem cyclicProductAssociatedLift_norm (d : ℕ) (hσ : σ ^ ((m + 1) * d) = 1)
    (x : GeneralLinear n E) (γ : GeneralLinear n F) (b : GeneralLinear n L)
    (hb : b⁻¹ * cyclicNorm τ d (List.ofFn (κ x)).prod * b = baseChange F L n γ) :
    (cyclicProductAssociatedLift c hc hc' (σ := σ) x b)⁻¹ * cyclicNorm σ ((m + 1) * d) x *
      cyclicProductAssociatedLift c hc hc' (σ := σ) x b = baseChange F E n γ := by
  apply (κ).injective
  funext i
  have ha : κ (cyclicProductAssociatedLift c hc hc' (σ := σ) x b) i =
      (κ (cyclicNorm σ i.val x) 0)⁻¹ * b :=
    congrFun ((κ).apply_symm_apply _) i
  rw [map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, ha,
    cyclicProductGLCoordinates_cyclicNorm_conj c hc hc' hshift _ hσ,
    cyclicProductGLCoordinates_norm_zero c hc hc' hshift hwrap,
    cyclicProductGLCoordinates_baseChange]
  rw [← hb]
  group

include hshift in
/-- Conjugating an element of the `σ`-centralizer by the lifted conjugator gives the constant
family of the `b`-conjugate of its first coordinate. -/
theorem cyclicProductAssociatedLift_conj {x g : GeneralLinear n E}
    (hg : g ∈ sigmaCentralizer σ n x) (b : GeneralLinear n L) :
    (cyclicProductAssociatedLift c hc hc' (σ := σ) x b)⁻¹ * g *
      cyclicProductAssociatedLift c hc hc' (σ := σ) x b =
      (κ).symm fun _ => b⁻¹ * κ g 0 * b := by
  apply (κ).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  funext i
  have ha : κ (cyclicProductAssociatedLift c hc hc' (σ := σ) x b) i =
      (κ (cyclicNorm σ i.val x) 0)⁻¹ * b :=
    congrFun ((κ).apply_symm_apply _) i
  rw [map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, ha,
    cyclicProductGLCoordinates_sigmaCentralizer_conj c hc hc' hshift hg i]
  group

/-- The constant family of a base change is the base change. -/
theorem cyclicProductGLCoordinates_symm_const_baseChange (γ : GeneralLinear n F) :
    (κ).symm (fun _ => baseChange F L n γ) = baseChange F E n γ := by
  apply (κ).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  funext i
  rw [cyclicProductGLCoordinates_baseChange]

section Measures

variable [IsTopologicalRing L] [MeasurableSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n L)] [BorelSpace (GeneralLinear n L)]

include hshift hwrap in
/-- **Lifting measure association.** If conjugation by `b` carries `μZ` on the `τ`-centralizer
of the ordered product to the base change of `μγ`, and `μZ` is the first-coordinate image of
`μδ`, then `μδ` and `μγ` are associated. -/
theorem IsAssociatedMeasure.of_cyclicProduct (d : ℕ) (hσ : σ ^ ((m + 1) * d) = 1)
    {δ : GeneralLinear n E} {γ : GeneralLinear n F}
    {μδ : Measure (sigmaCentralizer σ n δ)} {μγ : Measure (glCentralizer γ)}
    {μZ : Measure (sigmaCentralizer τ n (List.ofFn (κ δ)).prod)}
    (hZ : Measure.map Subtype.val μZ =
      Measure.map (fun z : sigmaCentralizer σ n δ => κ z.val 0) μδ)
    (b : GeneralLinear n L)
    (hb : b⁻¹ * cyclicNorm τ d (List.ofFn (κ δ)).prod * b = baseChange F L n γ)
    (hbase : Measurable (fun t : glCentralizer γ => baseChange F L n t.val))
    (hμ : Measure.map (fun z : sigmaCentralizer τ n (List.ofFn (κ δ)).prod =>
        b⁻¹ * (z : GeneralLinear n L) * b) μZ =
      Measure.map (fun t : glCentralizer γ => baseChange F L n t.val) μγ) :
    IsAssociatedMeasure σ ((m + 1) * d) δ γ μδ μγ := by
  refine ⟨cyclicProductAssociatedLift c hc hc' (σ := σ) δ b,
    cyclicProductAssociatedLift_norm c hc hc' hshift hwrap d hσ δ γ b hb, ?_⟩
  let Ψ : GeneralLinear n L → GeneralLinear n E := fun h => (κ).symm fun _ => h
  have hΨ : Measurable Ψ :=
    ((κ).symm.continuous.comp (continuous_pi fun _ => continuous_id)).measurable
  have hconj : Measurable (fun g : GeneralLinear n L => b⁻¹ * g * b) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hproj : Measurable (fun z : sigmaCentralizer σ n δ => κ z.val 0) :=
    (((continuous_apply 0).comp (κ).continuous).comp continuous_subtype_val).measurable
  have hfun : (fun g : sigmaCentralizer σ n δ =>
      (cyclicProductAssociatedLift c hc hc' (σ := σ) δ b)⁻¹ * (g : GeneralLinear n E) *
        cyclicProductAssociatedLift c hc hc' (σ := σ) δ b) =
      Ψ ∘ (fun g : GeneralLinear n L => b⁻¹ * g * b) ∘ (fun z : sigmaCentralizer σ n δ =>
        κ z.val 0) := by
    funext g
    exact cyclicProductAssociatedLift_conj c hc hc' hshift g.property b
  have hbaseE : (fun t : glCentralizer γ => baseChange F E n t.val) =
      Ψ ∘ (fun t : glCentralizer γ => baseChange F L n t.val) := by
    funext t
    exact (cyclicProductGLCoordinates_symm_const_baseChange c hc hc' t.val).symm
  rw [hfun, hbaseE, ← Measure.map_map hΨ hbase, ← hμ]
  have hZ' : Measure.map (fun z : sigmaCentralizer τ n (List.ofFn (κ δ)).prod =>
      b⁻¹ * (z : GeneralLinear n L) * b) μZ =
      Measure.map (fun g : GeneralLinear n L => b⁻¹ * g * b) (Measure.map Subtype.val μZ) :=
    (Measure.map_map hconj measurable_subtype_coe).symm
  rw [hZ', hZ, Measure.map_map hconj hproj, Measure.map_map hΨ (hconj.comp hproj)]

end Measures

end Langlands.BaseChange
