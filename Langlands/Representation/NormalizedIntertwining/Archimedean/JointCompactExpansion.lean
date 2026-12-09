import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRealization
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetAveraging
import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartExtension

/-!
# Expansion of joint compact data into joint transports

Over a finite family of archimedean places, a function on `∏_i GL_N(𝕜 i)` that transforms on
the left like the induced representations and whose compact data are right-`K`-finite
functions times Levi coefficients from compact-stable finite-dimensional subspaces is a finite
sum of joint transports of `K`-finite induced vectors (`exists_jointTransport_expansion`).
The proof separates the variables over the places (`mem_span_placeProducts`) and averages over
the compact Levi subgroups (`compactAverage`, `exists_inducedKFinite_compactAverage`).
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet (exists_dual_eq_sum_eval)

section Separation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  (K : ∀ i, Set (G i))

/-- The point with the entries of `k` at the places of `s` and `1` elsewhere. -/
def restrictPlaces (s : Finset ι) (k : ∀ i, K i) : ∀ i, G i :=
  fun i => if i ∈ s then (k i : G i) else 1

/-- Products over the places of `s` of one-place functions from the spaces `A i`. -/
def placeProducts (A : ∀ i, Submodule ℂ (G i → ℂ)) (s : Finset ι) : Set ((∀ i, K i) → ℂ) :=
  {f | ∃ a : ∀ i, G i → ℂ, (∀ i, a i ∈ A i) ∧ f = fun k => ∏ i ∈ s, a i (k i)}

variable {K}

omit [Fintype ι] in
/-- `restrictPlaces` on `insert j s` multiplies the entry at `j` by `k j`. -/
theorem restrictPlaces_insert {s : Finset ι} {j : ι} (hj : j ∉ s) (k : ∀ i, K i) :
    restrictPlaces K (insert j s) k =
      Function.update (restrictPlaces K s k) j (restrictPlaces K s k j * k j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [restrictPlaces, hj]
  · rw [Function.update_of_ne hi]
    simp [restrictPlaces, Finset.mem_insert, hi]

omit [Fintype ι] [∀ i, Group (G i)] in
/-- Multiplying a function in the span of products over `s` by a one-place function of `A j`
at a place `j ∉ s` gives a function in the span of products over `insert j s`. -/
theorem mul_mem_span_placeProducts (A : ∀ i, Submodule ℂ (G i → ℂ)) {s : Finset ι} {j : ι}
    (hj : j ∉ s) {a : G j → ℂ} (ha : a ∈ A j) {f : (∀ i, K i) → ℂ}
    (hf : f ∈ Submodule.span ℂ (placeProducts K A s)) :
    (fun k => a (k j) * f k) ∈ Submodule.span ℂ (placeProducts K A (insert j s)) := by
  let M : ((∀ i, K i) → ℂ) →ₗ[ℂ] ((∀ i, K i) → ℂ) :=
    LinearMap.mulLeft ℂ (fun k : ∀ i, K i => a (k j))
  have hle : Submodule.span ℂ (placeProducts K A s) ≤
      (Submodule.span ℂ (placeProducts K A (insert j s))).comap M := by
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.subset_span ⟨Function.update b j a, fun i => ?_, ?_⟩
    · by_cases hi : i = j
      · subst hi; simpa using ha
      · rw [Function.update_of_ne hi]; exact hb i
    · funext k
      change a (k j) * ∏ i ∈ s, b i (k i) = _
      rw [Finset.prod_insert hj, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
  exact hle hf

variable (A : ∀ i, Submodule ℂ (G i → ℂ)) (S : Submodule ℂ ((∀ i, G i) → ℂ))
  [FiniteDimensional ℂ S]

/-- **Separation of variables over the places.** Let `S` be a finite-dimensional space of
functions on `∏ G i`, stable under right translation at each place by elements of `K i`.
Suppose that every function of one place obtained from an element of `S` by fixing the other
entries and translating on the left lies in `A i`. Then on `∏ K i` every element of `S` is a
finite linear combination of products of one-place functions from the spaces `A i`. -/
theorem mem_span_placeProducts
    (hstable : ∀ ξ ∈ S, ∀ (j : ι) (k : G j), k ∈ K j →
      (fun g => ξ (Function.update g j (g j * k))) ∈ S)
    (hA : ∀ ξ ∈ S, ∀ (j : ι) (z : ∀ i, G i),
      (fun x : G j => ξ (Function.update z j (z j * x))) ∈ A j)
    {ξ : (∀ i, G i) → ℂ} (hξ : ξ ∈ S) :
    (fun k : ∀ i, K i => ξ fun i => k i) ∈ Submodule.span ℂ (placeProducts K A Finset.univ) := by
  suffices H : ∀ s : Finset ι, ∀ ξ ∈ S,
      (fun k : ∀ i, K i => ξ (restrictPlaces K s k)) ∈
        Submodule.span ℂ (placeProducts K A s) by
    have h := H Finset.univ ξ hξ
    have heq : (fun k : ∀ i, K i => ξ (restrictPlaces K Finset.univ k)) =
        fun k => ξ fun i => k i := by
      funext k
      congr 1
      funext i
      simp [restrictPlaces]
    rwa [heq] at h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro ξ _
    have h : (fun k : ∀ i, K i => ξ (restrictPlaces K ∅ k)) =
        ξ 1 • fun k : ∀ i, K i => ∏ i ∈ (∅ : Finset ι), (0 : G i → ℂ) (k i) := by
      funext k
      have h1 : restrictPlaces K ∅ k = 1 := by
        funext i
        simp [restrictPlaces]
      simp [h1]
    rw [h]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨fun _ => 0, fun i => (A i).zero_mem, rfl⟩)
  | @insert j s hj ih =>
    intro ξ hξ
    let b := Module.finBasis ℂ S
    have hcoord : ∀ l, ∃ (t : Finset (∀ i, G i)) (γ : (∀ i, G i) → ℂ),
        ∀ v : S, b.coord l v = ∑ x ∈ t, γ x * (v : (∀ i, G i) → ℂ) x := fun l =>
      exists_dual_eq_sum_eval S LinearMap.id (fun _ _ h => h) (b.coord l)
    choose t γ hγ using hcoord
    let a (l : Fin (Module.finrank ℂ S)) (x : G j) : ℂ :=
      ∑ z ∈ t l, γ l z * ξ (Function.update z j (z j * x))
    have ha (l) : a l ∈ A j := by
      have h : a l = ∑ z ∈ t l, γ l z • fun x : G j => ξ (Function.update z j (z j * x)) := by
        funext x
        simp [a]
      rw [h]
      exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hA ξ hξ j z)
    have hexp : (fun k : ∀ i, K i => ξ (restrictPlaces K (insert j s) k)) =
        ∑ l, fun k : ∀ i, K i =>
          a l (k j) * ((b l : S) : (∀ i, G i) → ℂ) (restrictPlaces K s k) := by
      funext k
      let η : S := ⟨fun g => ξ (Function.update g j (g j * k j)), hstable ξ hξ j _ (k j).2⟩
      have hη := b.sum_repr η
      have hval := congrFun (congrArg Subtype.val hη) (restrictPlaces K s k)
      rw [restrictPlaces_insert hj]
      change η.val (restrictPlaces K s k) = _
      rw [← hval]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [← Module.Basis.coord_apply, hγ]
    rw [hexp]
    exact Submodule.sum_mem _ fun l _ =>
      mul_mem_span_placeProducts A hj (ha l) (ih _ (b l).2)

end Separation

/-- The additive group of the Levi coefficients, built from their complex module structure, so
that their submodules inherit additive groups. -/
local instance leviCoefficientsAddCommGroup {F : Type} [RCLike F] {N : ℕ}
    {B : Langlands.GeneralLinear.BlockShape N} {π : Blocks F B} : AddCommGroup (LeviCoefficients π) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-! ### Compact averages at one place -/

section PlaceAverage

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Global.ArchimedeanCompactBlocks

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

theorem integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-- The block-diagonal embedding of the compact Levi is continuous. -/
theorem continuous_compactLeviEmbedding' :
    Continuous (compactLeviEmbedding F B) :=
  ((B.leviEmbeddingContinuous F).continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

variable (π) in
/-- The action of the compact Levi `∏_j K_j` of one place on the Levi coefficients
`⊗_j (π_j)_K`, by the actions of the compact blocks. -/
def compactAction :
    (∀ j : Fin B.length, unitaryCompact F (B.size j)) →* Module.End ℂ (LeviCoefficients π) where
  toFun q := PiTensorProduct.map fun j => (π j).gkRep (unitaryCompactMatrix F (B.size j) (q j))
  map_one' := by
    simp only [Pi.one_apply, map_one]
    exact PiTensorProduct.map_id
  map_mul' q r := by
    simp only [Pi.mul_apply, map_mul]
    exact PiTensorProduct.map_mul _ _

/-- The compact Levi action is right translation of the Levi argument. -/
theorem leviTensorMap_compactAction (q : ∀ j : Fin B.length, unitaryCompact F (B.size j))
    (v : LeviCoefficients π) (m : B.Levi F) :
    leviTensorMap π (compactAction π q v) m =
      leviTensorMap π v (m * fun j => (q j : Langlands.GeneralLinear (B.size j) F)) := by
  have h := leviTensorMap_compact π (fun j => unitaryCompactMatrix F (B.size j) (q j)) v m
  simp only [toUnits_unitaryCompactMatrix] at h
  exact h

/-- The functions `leviTensorMap π v` lie in `leviProduct π`. -/
theorem leviTensorMap_mem_leviProduct (v : LeviCoefficients π) :
    leviTensorMap π v ∈ leviProduct π := by
  have h : leviTensorMap π v ∈ LinearMap.range (leviTensorMap π) := ⟨v, rfl⟩
  rw [range_leviTensorMap] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨w, rfl⟩
  exact Submodule.subset_span ⟨fun i => ⟨(w i).val, (w i).2.1⟩, rfl⟩

variable {V : Submodule ℂ (LeviCoefficients π)}
  (hV : ∀ q, ∀ v ∈ V, compactAction π q v ∈ V)

/-- Matrix coefficients of the compact Levi action on a stable subspace `V`, in a basis `b`:
`q · b_e = ∑_{e'} compactCoordinate b e e' q • b_{e'}`. -/
def compactCoordinate {ι : Type*} (b : Module.Basis ι ℂ V) (e e' : ι)
    (q : ∀ j : Fin B.length, unitaryCompact F (B.size j)) : ℂ :=
  b.repr ((compactAction π q).restrict (hV q) (b e)) e'

/-- The compact Levi action on a basis vector of a stable subspace, in coordinates. -/
theorem compactAction_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (e : ι)
    (q : ∀ j : Fin B.length, unitaryCompact F (B.size j)) :
    compactAction π q (b e : LeviCoefficients π) =
      ∑ e', compactCoordinate hV b e e' q • (b e' : LeviCoefficients π) := by
  have h := congrArg Subtype.val (b.sum_repr ((compactAction π q).restrict (hV q) (b e)))
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.coe_restrict_apply] at h
  exact h.symm

/-- The matrix coefficients of the compact Levi action are multiplicative. -/
theorem compactCoordinate_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (e e' : ι)
    (r q : ∀ j : Fin B.length, unitaryCompact F (B.size j)) :
    compactCoordinate hV b e e' (r * q) =
      ∑ e'', compactCoordinate hV b e e'' q * compactCoordinate hV b e'' e' r := by
  have hres : (compactAction π (r * q)).restrict (hV (r * q)) =
      ((compactAction π r).restrict (hV r)).comp ((compactAction π q).restrict (hV q)) := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp only [LinearMap.coe_restrict_apply, LinearMap.comp_apply, map_mul,
      Module.End.mul_apply]
  unfold compactCoordinate
  rw [hres, LinearMap.comp_apply]
  set Rq := (compactAction π q).restrict (hV q)
  set Rr := (compactAction π r).restrict (hV r)
  have h : Rr (Rq (b e)) = ∑ e'', b.repr (Rq (b e)) e'' • Rr (b e'') := by
    conv_lhs => rw [← b.sum_repr (Rq (b e))]
    rw [map_sum Rr]
    simp_rw [map_smul Rr]
  rw [h, ← Module.Basis.coord_apply, map_sum (b.coord e')]
  simp_rw [map_smul (b.coord e'), Module.Basis.coord_apply, smul_eq_mul]

/-- The matrix coefficients of the compact Levi action are continuous. -/
theorem continuous_compactCoordinate [FiniteDimensional ℂ V] {ι : Type*}
    (b : Module.Basis ι ℂ V) (e e' : ι) : Continuous (compactCoordinate hV b e e') := by
  obtain ⟨t, γ, hγ⟩ := exists_dual_eq_sum_eval V (leviTensorMap π)
    (fun v _ hv => leviTensorMap_injective π (hv.trans (map_zero _).symm)) (b.coord e')
  have h : compactCoordinate hV b e e' = fun q => ∑ z ∈ t, γ z *
      leviTensorMap π (b e : LeviCoefficients π)
        (z * fun j => (q j : Langlands.GeneralLinear (B.size j) F)) := by
    funext q
    rw [compactCoordinate, ← Module.Basis.coord_apply, hγ]
    simp only [LinearMap.coe_restrict_apply, leviTensorMap_compactAction]
  rw [h]
  have hc := continuous_of_mem_leviProduct (leviTensorMap_mem_leviProduct (π := π)
    (b e : LeviCoefficients π))
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (hc.comp
    (continuous_const.mul (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))))

/-- The integrand of the compact average is continuous. -/
theorem continuous_compactAverage_integrand [FiniteDimensional ℂ V] {ι : Type*}
    (b : Module.Basis ι ℂ V) (e e' : ι) {a : Langlands.GeneralLinear N F → ℂ} (ha : Continuous a)
    (k : unitaryCompact F N) :
    Continuous fun q : ∀ j : Fin B.length, unitaryCompact F (B.size j) =>
      a (((compactLeviEmbedding F B q)⁻¹ * k : unitaryCompact F N) :
        Langlands.GeneralLinear N F) * compactCoordinate hV b e e' q :=
  (ha.comp (continuous_subtype_val.comp
    ((continuous_compactLeviEmbedding'.inv).mul continuous_const))).mul
    (continuous_compactCoordinate hV b e e')

variable [MeasurableSpace (∀ j : Fin B.length, unitaryCompact F (B.size j))]

/-- **The compact average at one place.** For a function `a` on `GL_N(F)`, the coordinate `e'`
of `∫_{K_M} a(q⁻¹ k) (q · b_e) dq`, `K_M = ∏_j K_j` the compact Levi. -/
def compactAverage (μ : Measure (∀ j : Fin B.length, unitaryCompact F (B.size j)))
    (a : Langlands.GeneralLinear N F → ℂ) {ι : Type*} (b : Module.Basis ι ℂ V) (e e' : ι)
    (k : unitaryCompact F N) : ℂ :=
  ∫ q, a (((compactLeviEmbedding F B q)⁻¹ * k : unitaryCompact F N) : Langlands.GeneralLinear N F) *
    compactCoordinate hV b e e' q ∂μ

variable [BorelSpace (∀ j : Fin B.length, unitaryCompact F (B.size j))]

/-- Covariance of the compact average under the compact Levi. -/
theorem compactAverage_compactLevi [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    (μ : Measure (∀ j : Fin B.length, unitaryCompact F (B.size j))) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] {a : Langlands.GeneralLinear N F → ℂ} (ha : Continuous a)
    (b : Module.Basis ι ℂ V) (e e' : ι) (r : ∀ j : Fin B.length, unitaryCompact F (B.size j))
    (k : unitaryCompact F N) :
    compactAverage hV μ a b e e' (compactLeviEmbedding F B r * k) =
      ∑ e'', compactAverage hV μ a b e e'' k * compactCoordinate hV b e'' e' r := by
  have := fun n => compactSpace_unitaryCompact_rclike (F := F) n
  unfold compactAverage
  rw [← integral_mul_left_eq_self _ r]
  have hk : ∀ q, (compactLeviEmbedding F B (r * q))⁻¹ * (compactLeviEmbedding F B r * k) =
      (compactLeviEmbedding F B q)⁻¹ * k := by
    intro q
    rw [map_mul]
    group
  simp only [hk, compactCoordinate_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun e'' _ => ?_
    rw [← integral_mul_const]
    congr 1
    funext q
    ring
  · intro e'' _
    refine integrable_of_continuous_compact μ
      (((continuous_compactAverage_integrand hV b e e'' ha k).mul
        (continuous_const (y := compactCoordinate hV b e'' e' r))).congr fun q => ?_)
    simp only [Pi.mul_apply]
    ring

/-- **Induced vectors with a prescribed compact average.** For a smooth right-`K`-finite
function `a` on `GL_N(F)` and a basis vector `b_e` of a compact-Levi-stable finite-dimensional
space `V` of Levi coefficients, there is a `K`-finite induced vector whose Levi slice at every
unitary `k` is `∑_{e'} compactAverage a b e e' k • b_{e'} = ∫_{K_M} a(q⁻¹ k) (q · b_e) dq`. -/
theorem exists_inducedKFinite_compactAverage (κ : LeviTensor.CompactFactor F N)
    (s : Fin B.length → ℂ) [FiniteDimensional ℂ V] {ι : Type} [Fintype ι]
    (μ : Measure (∀ j : Fin B.length, unitaryCompact F (B.size j))) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] {a : Langlands.GeneralLinear N F → ℂ}
    (ha : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ a)
    (hK : a ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N))
    (b : Module.Basis ι ℂ V) (e : ι) :
    ∃ f : inducedKFinite π s, ∀ k, leviTensorSlice s k f =
      ∑ e', compactAverage hV μ a b e e' k • (b e' : LeviCoefficients π) := by
  classical
  have := fun n => compactSpace_unitaryCompact_rclike (F := F) n
  have hac : Continuous a := ha.continuous
  have hchart : ∀ e', ∃ (t : Finset (Langlands.GeneralLinear N F))
      (γ : Langlands.GeneralLinear N F → ℂ),
      ∀ k, compactAverage hV μ a b e e' k = ∑ z ∈ t, γ z * a (z * k) := by
    intro e'
    let S : Submodule ℂ (Langlands.GeneralLinear N F → ℂ) := Submodule.span ℂ (Set.range
      fun k : unitaryCompact F N => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) a)
    have : FiniteDimensional ℂ S := hK
    have hcontS : ∀ h ∈ S, Continuous h := by
      intro h hh
      induction hh using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact hac.comp (continuous_id.mul continuous_const)
      | zero => exact continuous_const
      | add x y _ _ hx hy => exact hx.add hy
      | smul c x _ hx => exact continuous_const.mul hx
    let I (h : S) (q : ∀ j : Fin B.length, unitaryCompact F (B.size j)) : ℂ :=
      h.val (((compactLeviEmbedding F B q)⁻¹ : unitaryCompact F N) :
        Langlands.GeneralLinear N F) * compactCoordinate hV b e e' q
    have hI : ∀ h : S, Integrable (I h) μ := fun h =>
      integrable_of_continuous_compact μ (((hcontS _ h.2).comp (continuous_subtype_val.comp
        continuous_compactLeviEmbedding'.inv)).mul (continuous_compactCoordinate hV b e e'))
    let L : Module.Dual ℂ S :=
      { toFun := fun h => ∫ q, I h q ∂μ
        map_add' := fun h h' => by
          have hsum : I (h + h') = fun q => I h q + I h' q := funext fun q => add_mul _ _ _
          change ∫ q, I (h + h') q ∂μ = ∫ q, I h q ∂μ + ∫ q, I h' q ∂μ
          rw [hsum]
          exact integral_add (hI h) (hI h')
        map_smul' := fun c h => by
          have hsmul : I (c • h) = fun q => c * I h q := funext fun q => by
            change (c * h.val _) * _ = c * (h.val _ * _)
            ring
          change ∫ q, I (c • h) q ∂μ = c • ∫ q, I h q ∂μ
          rw [hsmul, smul_eq_mul]
          exact integral_const_mul c _ }
    obtain ⟨t, γ, hγ⟩ := exists_dual_eq_sum_eval S LinearMap.id (fun _ _ h => h) L
    refine ⟨t, γ, fun k => ?_⟩
    have hk : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) a ∈ S := Submodule.subset_span ⟨k, rfl⟩
    exact hγ ⟨_, hk⟩
  choose t γ hγ using hchart
  let φ : unitaryCompact F N → B.Levi F → ℂ := fun k =>
    leviTensorMap π (∑ e', compactAverage hV μ a b e e' k • (b e' : LeviCoefficients π))
  have hφ : ∀ k, φ k = ∑ p : (Σ e' : ι, (t e' : Set (Langlands.GeneralLinear N F))),
      a (p.2.val * k) • (γ p.1 p.2 • leviTensorMap π (b p.1 : LeviCoefficients π)) := by
    intro k
    simp only [φ, map_sum (leviTensorMap π), map_smul (leviTensorMap π), hγ, Finset.sum_smul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [← Finset.sum_coe_sort (t e')]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [smul_smul, mul_comm]
  have hcov : ∀ (r : ∀ j : Fin B.length, unitaryCompact F (B.size j)) k m,
      φ (compactLeviEmbedding F B r * k) m = φ k (m * fun j => (r j).val) := by
    intro r k m
    simp only [φ]
    rw [← leviTensorMap_compactAction]
    refine congrArg (fun X => leviTensorMap π X m) ?_
    simp only [compactAverage_compactLevi hV μ hac b e, map_sum (compactAction π r),
      map_smul (compactAction π r), compactAction_basis hV b, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
  obtain ⟨f, hf⟩ := exists_inducedKFinite_of_finite_chart (π' := π) (t := s) κ ha hK
    (fun p : (Σ e' : ι, (t e' : Set (Langlands.GeneralLinear N F))) => p.2.val)
    (fun p => γ p.1 p.2 • leviTensorMap π (b p.1 : LeviCoefficients π))
    (fun p => Submodule.smul_mem _ _ (leviTensorMap_mem_leviProduct _)) φ hφ hcov
  refine ⟨f, fun k => leviTensorMap_injective π ?_⟩
  rw [leviTensorMap_leviTensorSlice]
  exact hf k

end PlaceAverage

/-! ### Separation of a joint compact datum into smooth one-place functions -/

section PlaceExpansion

open Langlands.Archimedean Langlands.GeneralLinear

/-- The smooth right-`K`-finite functions on `GL_N(F)`. -/
def smoothKFiniteFunctions (F : Type) [RCLike F] (N : ℕ) :
    Submodule ℂ (Langlands.GeneralLinear N F → ℂ) where
  carrier := {f | ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f ∧
    f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N)}
  add_mem' ha hb := ⟨ha.1.add hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨contMDiff_const, zero_mem _⟩
  smul_mem' c _ hf :=
    ⟨((contDiff_const (c := c)).mul contDiff_id).contMDiff.comp hf.1, Submodule.smul_mem _ c hf.2⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)] {N : ℕ}

/-- A function of all the places, smooth in each place and right-finite under the joint
unitary group, is on the joint unitary group a finite sum of products of smooth right-`K`-finite
functions of one place. -/
theorem exists_place_expansion (c : (∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ)
    (hc_smooth : ∀ z i, ContMDiff (matrixModel (𝕜 i) N) 𝓘(ℝ, ℂ) ∞
      fun x => c (Function.update z i x))
    (hc_fin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : (∀ i, unitaryCompact (𝕜 i) N) =>
        fun g : (∀ i, Langlands.GeneralLinear N (𝕜 i)) => c fun i => g i * k i))) :
    ∃ (n : ℕ) (coef : Fin n → ℂ) (fa : Fin n → ∀ i, Langlands.GeneralLinear N (𝕜 i) → ℂ),
      (∀ l i, fa l i ∈ smoothKFiniteFunctions (𝕜 i) N) ∧
      ∀ k : ∀ i, unitaryCompact (𝕜 i) N,
        c (fun i => k i) = ∑ l, coef l * ∏ i, fa l i (k i) := by
  set S := Submodule.span ℂ (Set.range fun k : (∀ i, unitaryCompact (𝕜 i) N) =>
    fun g : (∀ i, Langlands.GeneralLinear N (𝕜 i)) => c fun i => g i * k i) with hS
  have hstable : ∀ ξ ∈ S, ∀ (j : ι) (k : Langlands.GeneralLinear N (𝕜 j)),
      k ∈ (unitaryCompact (𝕜 j) N : Set (Langlands.GeneralLinear N (𝕜 j))) →
      (fun g => ξ (Function.update g j (g j * k))) ∈ S := by
    intro ξ hξ j k hk
    let R : ((∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ) →ₗ[ℂ]
        ((∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ) :=
      LinearMap.funLeft ℂ ℂ (fun g => Function.update g j (g j * k))
    have hle : S ≤ S.comap R := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨k', rfl⟩
      refine Submodule.subset_span ⟨Function.update k' j (⟨k, hk⟩ * k' j), ?_⟩
      funext g
      change (c fun i => g i * _) = c fun i => Function.update g j (g j * k) i * _
      congr 1
      funext i
      by_cases hi : i = j
      · subst hi
        simp [mul_assoc]
      · simp [Function.update_of_ne hi]
    exact hle hξ
  have hA : ∀ ξ ∈ S, ∀ (j : ι) (z : ∀ i, Langlands.GeneralLinear N (𝕜 i)),
      (fun x : Langlands.GeneralLinear N (𝕜 j) => ξ (Function.update z j (z j * x))) ∈
        smoothKFiniteFunctions (𝕜 j) N := by
    intro ξ hξ j z
    refine ⟨?_, ?_⟩
    · induction hξ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k', rfl⟩ := hx
        have h1 := hc_smooth (fun i => z i * k' i) j
        have h2 : ContMDiff (matrixModel (𝕜 j) N) (matrixModel (𝕜 j) N) ∞
            (fun x : Langlands.GeneralLinear N (𝕜 j) => z j * x * (k' j : _)) :=
          (contMDiff_const.mul contMDiff_id).mul contMDiff_const
        convert h1.comp h2 using 1
        funext x
        simp only [Function.comp_apply]
        congr 1
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · simp [Function.update_of_ne hi]
      | zero => exact contMDiff_const
      | add x y _ _ hx hy => exact hx.add hy
      | smul a x _ hx => exact ((contDiff_const (c := a)).mul contDiff_id).contMDiff.comp hx
    · let T : ((∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ) →ₗ[ℂ]
          (Langlands.GeneralLinear N (𝕜 j) → ℂ) :=
        LinearMap.funLeft ℂ ℂ (fun x => Function.update z j (z j * x))
      have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact (𝕜 j) N =>
          Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N (𝕜 j))
            (k : Langlands.GeneralLinear N (𝕜 j)) (T ξ)) ≤ S.map T := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine ⟨_, hstable ξ hξ j k k.2, ?_⟩
        funext x
        change ξ (Function.update (Function.update z j (z j * x)) j
          ((Function.update z j (z j * x)) j * k)) = ξ (Function.update z j (z j * (x * k)))
        rw [Function.update_idem, Function.update_self, mul_assoc]
      have : FiniteDimensional ℂ (S.map T) := Module.Finite.map S T
      exact Submodule.finiteDimensional_of_le hle
  have hc : c ∈ S := Submodule.subset_span ⟨1, by funext g; simp⟩
  have h := mem_span_placeProducts
    (K := fun i => (unitaryCompact (𝕜 i) N : Set (Langlands.GeneralLinear N (𝕜 i))))
    (fun i => smoothKFiniteFunctions (𝕜 i) N) S hstable hA hc
  obtain ⟨n, coef, g, hg⟩ := Submodule.mem_span_set'.mp h
  choose fa hfa hfeq using fun l => (g l).2
  refine ⟨n, coef, fa, hfa, fun k => ?_⟩
  have h1 := congrFun hg (fun i => ⟨(k i : Langlands.GeneralLinear N (𝕜 i)), (k i).2⟩)
  rw [← h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, hfeq l, smul_eq_mul]

end PlaceExpansion

/-! ### Expansion of joint compact data into joint transports -/

section JointAverage

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Global.ArchimedeanCompactBlocks Stages
  PrincipalSeries

/-- A pure tensor of finite sums expands as a sum over the choices of one term at each place. -/
theorem tprod_sum_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (y : ∀ i, κ i → ℂ) (x : ∀ i, κ i → M i) :
    PiTensorProduct.tprod ℂ (fun i => ∑ e, y i e • x i e) =
      ∑ e : (∀ i, κ i), (∏ i, y i (e i)) • PiTensorProduct.tprod ℂ (fun i => x i (e i)) := by
  rw [MultilinearMap.map_sum]
  simp_rw [MultilinearMap.map_smul_univ]

/-- Expansion of an element of `W ⊗ M` along a basis of `M`. -/
theorem tmul_basis_expansion {W M : Type*} [AddCommMonoid W] [Module ℂ W] [AddCommMonoid M]
    [Module ℂ M] {κ : Type*} [Fintype κ] (bM : Module.Basis κ ℂ M) (X : W ⊗[ℂ] M) :
    X = ∑ e, (TensorProduct.rid ℂ W (LinearMap.lTensor W (bM.coord e) X)) ⊗ₜ bM e := by
  induction X using TensorProduct.inductionOn with
  | tmul w y =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply]
    simp_rw [TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, bM.sum_repr]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]

/-- A compact Hausdorff group carries a left-invariant probability measure. -/
theorem exists_haar_probability (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant := by
  refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, inferInstance⟩
  have h := Measure.haarMeasure_self (G := G) (K₀ := ⊤)
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h

/-- Fubini's theorem for finite sums of products of functions of one coordinate each. -/
theorem integral_sum_mul_prod {ι : Type*} [Fintype ι] {Q : ι → Type*}
    [∀ i, MeasurableSpace (Q i)] (μ : ∀ i, Measure (Q i)) [∀ i, SigmaFinite (μ i)] {X : Type*}
    [Fintype X] (C : X → ℂ) (h : X → ∀ i, Q i → ℂ) (hint : ∀ x i, Integrable (h x i) (μ i)) :
    ∫ q, ∑ x, C x * ∏ i, h x i (q i) ∂Measure.pi μ = ∑ x, C x * ∏ i, ∫ y, h x i y ∂μ i := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro x _
    exact (Integrable.fintype_prod_dep (hint x)).const_mul _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

/-- The joint compact Levi action: `compactAction` at every place. -/
def jointCompactAction (q : ∀ i, ∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j)) :
    (⨂[ℂ] i, LeviCoefficients (π i)) →ₗ[ℂ] (⨂[ℂ] i, LeviCoefficients (π i)) :=
  PiTensorProduct.map fun i => compactAction (π i) (q i)

omit [Fintype ι] in
/-- The compact law of a joint realization at one place. -/
theorem IsJointRealization.compact_update
    {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)} (hΘ : IsJointRealization Θ) (c : W)
    (w : ∀ i, LeviCoefficients (π i)) (m : JointLevi 𝕜 B) (a : ι)
    (r : ∀ j : Fin B.length, unitaryCompact (𝕜 a) (B.size j)) :
    Θ (c ⊗ₜ PiTensorProduct.tprod ℂ (Function.update w a (compactAction (π a) r (w a)))) m =
      Θ (c ⊗ₜ PiTensorProduct.tprod ℂ w)
        (Function.update m a (m a * fun j => (r j : Langlands.GeneralLinear (B.size j) (𝕜 a)))) := by
  have h := (hΘ a c w m).2.1 (fun j => unitaryCompactMatrix (𝕜 a) (B.size j) (r j)) (w a) (m a)
  rw [slotRealization_apply, slotRealization_apply] at h
  simp only [toUnits_unitaryCompactMatrix, Function.update_eq_self] at h
  exact h

/-- **The compact law of a joint realization.** -/
theorem IsJointRealization.compact {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (q : ∀ i, ∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j))
    (X : JointCoefficients W π) (m : JointLevi 𝕜 B) :
    Θ (LinearMap.lTensor W (jointCompactAction q) X) m =
      Θ X (fun i => m i * fun j => (q i j : Langlands.GeneralLinear (B.size j) (𝕜 i))) := by
  set m' : JointLevi 𝕜 B := fun i => m i * fun j => (q i j : Langlands.GeneralLinear (B.size j) (𝕜 i))
  have key : ∀ (c : W) (w : ∀ i, LeviCoefficients (π i)) (A : Finset ι),
      Θ (c ⊗ₜ PiTensorProduct.tprod ℂ
          (fun i => if i ∈ A then compactAction (π i) (q i) (w i) else w i))
        (fun i => if i ∈ A then m i else m' i) = Θ (c ⊗ₜ PiTensorProduct.tprod ℂ w) m' := by
    intro c w A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      rw [← ih]
      set wA : ∀ i, LeviCoefficients (π i) :=
        fun i => if i ∈ A then compactAction (π i) (q i) (w i) else w i
      set mA : JointLevi 𝕜 B := fun i => if i ∈ A then m i else m' i
      have hw : (fun i => if i ∈ insert a A then compactAction (π i) (q i) (w i) else w i) =
          Function.update wA a (compactAction (π a) (q a) (wA a)) := by
        funext i
        by_cases hi : i = a
        · subst hi
          simp [wA, ha]
        · simp [wA, Finset.mem_insert, hi]
      have hm : mA = Function.update (fun i => if i ∈ insert a A then m i else m' i) a
          ((fun i => if i ∈ insert a A then m i else m' i) a *
            fun j => (q a j : Langlands.GeneralLinear (B.size j) (𝕜 a))) := by
        funext i
        by_cases hi : i = a
        · subst hi
          simp [mA, m', ha]
        · simp [mA, Finset.mem_insert, hi]
      rw [hw, hm]
      exact hΘ.compact_update c wA _ a (q a)
  have hlin : (LinearMap.proj (R := ℂ) (φ := fun _ : JointLevi 𝕜 B => ℂ) m).comp
      (Θ.comp (LinearMap.lTensor W (jointCompactAction q))) =
      (LinearMap.proj (R := ℂ) (φ := fun _ : JointLevi 𝕜 B => ℂ) m').comp Θ := by
    refine linearMap_ext_tmul_tprod (M := fun i => LeviCoefficients (π i)) (P := ℂ) fun c w => ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, jointCompactAction,
      PiTensorProduct.map_tprod, LinearMap.proj_apply]
    simpa using key c w Finset.univ
  exact LinearMap.congr_fun hlin X

/-- The joint compact action on coefficients from compact-stable finite-dimensional subspaces
`V i`, written in a product basis: the coordinates are products of the one-place matrix
coefficients `compactCoordinate`. -/
theorem jointCompactAction_expansion {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    {V : ∀ i, Submodule ℂ (LeviCoefficients (π i))}
    (hV : ∀ i q, ∀ v ∈ V i, compactAction (π i) q v ∈ V i) {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (bV : ∀ i, Module.Basis (κ i) ℂ (V i))
    (q : ∀ i, ∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j)) (Y : W ⊗[ℂ] (⨂[ℂ] i, V i))
    (m : JointLevi 𝕜 B) :
    Θ (LinearMap.lTensor W (jointCompactAction q)
        (LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype) Y)) m =
      ∑ e : (∀ i, κ i), ∑ e' : (∀ i, κ i),
        (∏ i, compactCoordinate (hV i) (bV i) (e i) (e' i) (q i)) *
          Θ (TensorProduct.rid ℂ W
              (LinearMap.lTensor W ((Basis.piTensorProduct bV).coord e) Y) ⊗ₜ
            PiTensorProduct.tprod ℂ fun i => ((bV i (e' i) : V i) : LeviCoefficients (π i))) m := by
  have hcb : ∀ i e (r : ∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j)),
      compactAction (π i) r ((bV i e : V i) : LeviCoefficients (π i)) =
        ∑ e', compactCoordinate (hV i) (bV i) e e' r • ((bV i e' : V i) : LeviCoefficients (π i)) :=
    fun i => compactAction_basis (hV i) (bV i)
  conv_lhs => rw [tmul_basis_expansion (Basis.piTensorProduct bV) Y]
  simp only [map_sum, LinearMap.lTensor_tmul, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, jointCompactAction, Submodule.subtype_apply, hcb, tprod_sum_smul,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

/-- **Expansion into joint transports.** Let `Φ u` be functions on `∏_i GL_N(F_i)`, depending
on a parameter `u`, which for `u` in a set `U` and at `g = p k` (`p` parabolic, `k` unitary at
every place) are the inducing characters at `p` times `∑_a c_a(k) Θ(Λ_a u)(m_p)`, where the
`c_a` are smooth in each place and right-finite under the joint unitary group, and `Λ_a u` has
coefficients in compact-stable finite-dimensional subspaces `V_i`. Then for `u ∈ U` the `Φ u`
are finite sums of joint transports of `K`-finite induced vectors, with `W`-components given by
linear maps of `u` that do not depend on `U` or `Φ`. -/
theorem exists_jointTransport_expansion
    {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)} (hΘ : IsJointRealization Θ)
    (κ : ∀ i, LeviTensor.CompactFactor (𝕜 i) N) (s : ι → Fin B.length → ℂ)
    (V : ∀ i, Submodule ℂ (LeviCoefficients (π i))) [∀ i, FiniteDimensional ℂ (V i)]
    (hV : ∀ i q, ∀ v ∈ V i, compactAction (π i) q v ∈ V i)
    {α : Type*} [Fintype α] (c : α → (∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ)
    (hc_smooth : ∀ a z i, ContMDiff (matrixModel (𝕜 i) N) 𝓘(ℝ, ℂ) ∞
      fun x => c a (Function.update z i x))
    (hc_fin : ∀ a, FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : (∀ i, unitaryCompact (𝕜 i) N) =>
        fun g : (∀ i, Langlands.GeneralLinear N (𝕜 i)) => c a fun i => g i * k i)))
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (Λ : α → Z →ₗ[ℂ] W ⊗[ℂ] (⨂[ℂ] i, V i))
    (Φ : Z → (∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ) (U : Set Z)
    (hΦ : ∀ u ∈ U, ∀ (p : ∀ i, B.parabolic (𝕜 i)) (k : ∀ i, unitaryCompact (𝕜 i) N),
      Φ u (fun i => (p i : Langlands.GeneralLinear N (𝕜 i)) * k i) =
        (∏ i, inducingCharacter B (s i) (B.leviProjection (𝕜 i) (p i))) *
          ∑ a, c a (fun i => k i) *
            Θ (LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype) (Λ a u))
              (fun i => B.leviProjection (𝕜 i) (p i))) :
    ∃ (d : ℕ) (Λ' : Fin d → Z →ₗ[ℂ] W) (f : Fin d → ∀ i, inducedKFinite (π i) (s i)),
      ∀ u ∈ U, ∀ g,
        Φ u g = ∑ j, jointTransport s Θ (Λ' j u ⊗ₜ PiTensorProduct.tprod ℂ (f j)) g := by
  classical
  let _ : ∀ i, MeasurableSpace (∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j)) :=
    fun i => borel _
  have : ∀ i, BorelSpace (∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j)) :=
    fun i => ⟨rfl⟩
  have := fun i n => compactSpace_unitaryCompact_rclike (F := 𝕜 i) n
  choose μ hμprob hμinv using fun i =>
    exists_haar_probability (∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j))
  choose n coef fa hfa hexp using fun a => exists_place_expansion (c a) (hc_smooth a) (hc_fin a)
  let r : ι → ℕ := fun i => Module.finrank ℂ (V i)
  let bV : ∀ i, Module.Basis (Fin (r i)) ℂ (V i) := fun i => Module.finBasis ℂ (V i)
  let lam : ∀ a, (∀ i, Fin (r i)) → Z →ₗ[ℂ] W := fun a e =>
    (TensorProduct.rid ℂ W).toLinearMap ∘ₗ
      LinearMap.lTensor W ((Basis.piTensorProduct bV).coord e) ∘ₗ Λ a
  choose fv hfv using fun i (a : α) (l : Fin (n a)) (e : Fin (r i)) =>
    exists_inducedKFinite_compactAverage (hV i) (κ i) (s i) (μ i) (hfa a l i).1 (hfa a l i).2
      (bV i) e
  let J := Σ a : α, Fin (n a) × (∀ i, Fin (r i))
  let F : Z → (∀ i, Langlands.GeneralLinear N (𝕜 i)) → J → ℂ := fun u g y =>
    jointTransport s Θ ((coef y.1 y.2.1 • lam y.1 y.2.2) u ⊗ₜ
      PiTensorProduct.tprod ℂ (fun i => fv i y.1 y.2.1 (y.2.2 i))) g
  have key : ∀ u ∈ U, ∀ g, Φ u g = ∑ y : J, F u g y := by
    intro u hu g
    set p : ∀ i, B.parabolic (𝕜 i) := fun i => iwasawaParabolic B (g i) with hp
    set k : ∀ i, unitaryCompact (𝕜 i) N := fun i => iwasawaCompact B (g i) with hk
    have hg : g = fun i => (p i : Langlands.GeneralLinear N (𝕜 i)) * k i :=
      funext fun i => iwasawa_eq B (g i)
    let T : ∀ a, (∀ i, Fin (r i)) → (∀ i, Fin (r i)) → ℂ := fun a e e' =>
      Θ (TensorProduct.rid ℂ W
          (LinearMap.lTensor W ((Basis.piTensorProduct bV).coord e) (Λ a u)) ⊗ₜ
        PiTensorProduct.tprod ℂ fun i => ((bV i (e' i) : V i) : LeviCoefficients (π i)))
        (fun i => B.leviProjection (𝕜 i) (p i))
    let X := Σ a : α, Fin (n a) × ((∀ i, Fin (r i)) × (∀ i, Fin (r i)))
    let C : X → ℂ := fun x => (∏ i, inducingCharacter B (s i) (B.leviProjection (𝕜 i) (p i))) *
      coef x.1 x.2.1 * T x.1 x.2.2.1 x.2.2.2
    let h : X → ∀ i, (∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j)) → ℂ :=
      fun x i y => fa x.1 x.2.1 i (((compactLeviEmbedding (𝕜 i) B y)⁻¹ * k i :
          unitaryCompact (𝕜 i) N) : Langlands.GeneralLinear N (𝕜 i)) *
        compactCoordinate (hV i) (bV i) (x.2.2.1 i) (x.2.2.2 i) y
    have hint : ∀ x i, Integrable (h x i) (μ i) := fun x i =>
      integrable_of_continuous_compact (μ i) (continuous_compactAverage_integrand (hV i) (bV i)
        _ _ (hfa x.1 x.2.1 i).1.continuous (k i))
    have hR : ∑ y : J, F u g y = ∑ x : X, C x * ∏ i, ∫ z, h x i z ∂μ i := by
      simp only [J, X, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun e _ => ?_
      simp only [F, C, T, lam]
      rw [hg]
      simp only [LinearMap.smul_apply]
      rw [jointTransport_tmul_tprod_parabolic hΘ p k]
      simp only [hfv, tprod_sum_smul, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum,
        map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      refine Finset.sum_congr rfl fun e' _ => ?_
      simp only [h, compactAverage, ← TensorProduct.smul_tmul', map_smul, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hH : ∀ q : ∀ i, ∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j),
        Φ u g = ∑ x : X, C x * ∏ i, h x i (q i) := by
      intro q
      have hg' : g = fun i => ((p i * B.leviInParabolic (𝕜 i)
          (fun j => (q i j : Langlands.GeneralLinear (B.size j) (𝕜 i))) : B.parabolic (𝕜 i)) :
            Langlands.GeneralLinear N (𝕜 i)) *
          (((compactLeviEmbedding (𝕜 i) B (q i))⁻¹ * k i : unitaryCompact (𝕜 i) N) :
            Langlands.GeneralLinear N (𝕜 i)) := by
        rw [hg]
        funext i
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, BlockShape.leviInParabolic_val,
          compactLeviEmbedding_val, mul_assoc, mul_inv_cancel_left]
      have hlev : ∀ i, B.leviProjection (𝕜 i) (p i * B.leviInParabolic (𝕜 i)
          (fun j => (q i j : Langlands.GeneralLinear (B.size j) (𝕜 i)))) =
          B.leviProjection (𝕜 i) (p i) *
            fun j => (q i j : Langlands.GeneralLinear (B.size j) (𝕜 i)) := fun i => by
        rw [map_mul, BlockShape.leviProjection_section]
      have hχ' : ∀ i, inducingCharacter B (s i)
          (B.leviProjection (𝕜 i) (p i) *
            fun j => (q i j : Langlands.GeneralLinear (B.size j) (𝕜 i))) =
          inducingCharacter B (s i) (B.leviProjection (𝕜 i) (p i)) := fun i =>
        inducingCharacter_mul_unitary (s i) _ _ fun j => (q i j).2
      rw [hg', hΦ u hu]
      simp only [hlev, hχ']
      simp only [← hΘ.compact q, jointCompactAction_expansion hV bV q, hexp]
      simp only [X, C, h, T, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.prod_mul_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      ring
    calc Φ u g = ∫ _ : (∀ i, ∀ j : Fin B.length, unitaryCompact (𝕜 i) (B.size j)), Φ u g
          ∂Measure.pi μ := by simp
      _ = ∫ q, ∑ x : X, C x * ∏ i, h x i (q i) ∂Measure.pi μ :=
          integral_congr_ae (ae_of_all _ hH)
      _ = ∑ x : X, C x * ∏ i, ∫ z, h x i z ∂μ i := integral_sum_mul_prod μ C h hint
      _ = ∑ y : J, F u g y := hR.symm
  refine ⟨Fintype.card J, fun j => coef ((Fintype.equivFin J).symm j).1
      ((Fintype.equivFin J).symm j).2.1 • lam ((Fintype.equivFin J).symm j).1
        ((Fintype.equivFin J).symm j).2.2,
    fun j i => fv i ((Fintype.equivFin J).symm j).1 ((Fintype.equivFin J).symm j).2.1
      (((Fintype.equivFin J).symm j).2.2 i),
    fun u hu g => (key u hu g).trans ((Fintype.equivFin J).symm.sum_comp (F u g)).symm⟩

end JointAverage

end Langlands.NormalizedIntertwining.Archimedean
