import Langlands.Geometry.Manifold.BoundarylessOneParameterSubgroup
import Langlands.Geometry.Manifold.OneParameterSubgroupExistence
import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Langlands.LinearAlgebra.FixedSpaceBilinearSplitting
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Semisimple

/-! # Conjugation coordinates in boundaryless Lie groups -/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [I.Boundaryless] in
private theorem contMDiff_invariantField (v : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞
      (fun g : G ↦ (⟨g, mulInvariantVectorField v g⟩ : TangentBundle I G)) := by
  let zeroSection : G → TangentBundle I G := fun g ↦ TotalSpace.mk' E g 0
  let constant : G → TangentBundle I G := fun _ ↦ TotalSpace.mk' E 1 v
  have hzero : ContMDiff I I.tangent ∞ zeroSection := contMDiff_zeroSection _ _
  have hconst : ContMDiff I I.tangent ∞ constant := contMDiff_const
  have hprod : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have hmul := (contMDiff_mul (G := G) I ∞).contMDiff_tangentMap (m := ∞) (by simp)
  have hmulD := (contMDiff_mul (G := G) I ∞).mdifferentiable (by simp)
  convert (hmul.comp hprod).comp (hzero.prodMk hconst) using 1
  funext g
  simp only [comp_apply, tangentMap, zeroSection, constant]
  ext
  · simp [equivTangentBundleProd]
  · rw [mfderiv_prod_eq_add_apply (hmulD _)]
    simp +instances [mulInvariantVectorField, equivTangentBundleProd]

/-- In a boundaryless model, integral curves of smooth vector fields are smooth. -/
theorem contMDiff_of_smooth_isMIntegralCurve {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hV : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurve γ V) : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  intro t₀
  let x₀ := γ t₀
  let φ := extChartAt I x₀
  let F : E → E := fun y ↦ tangentCoordChange I (φ.symm y) x₀ (φ.symm y) (V (φ.symm y))
  have hF : ContDiffAt ℝ ∞ F (φ x₀) := by
    have h := hV.contMDiffAt (x := x₀)
    rw [contMDiffAt_iff] at h
    have h₂ := h.2
    rw [I.range_eq_univ, contDiffWithinAt_univ] at h₂
    exact h₂.snd
  have hev : ∀ᶠ t in 𝓝 t₀, HasDerivAt (φ ∘ γ) (F ((φ ∘ γ) t)) t := by
    have hs : ∀ᶠ t in 𝓝 t₀, γ t ∈ φ.source :=
      hγ.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds x₀)
    filter_upwards [(hγ.isMIntegralCurveAt t₀).eventually_hasDerivAt, hs] with t ht hs
    change HasDerivAt (φ ∘ γ)
      (tangentCoordChange I (φ.symm (φ (γ t))) x₀ (φ.symm (φ (γ t)))
        (V (φ.symm (φ (γ t))))) t
    rw [φ.left_inv hs]
    exact ht
  have hφγ : ContDiffAt ℝ ∞ (φ ∘ γ) t₀ :=
    contDiffAt_infty_of_eventually_hasDerivAt hF hev
  exact contMDiffAt_iff_target.2 ⟨hγ.continuous.continuousAt, hφγ.contMDiffAt⟩

variable [CompleteSpace E] [T2Space G]

private def oneParameter (v : GroupLieAlgebra I G) (t : ℝ) : G :=
  boundarylessOneParameterSubgroup v (Multiplicative.ofAdd t)

local notation "γ" => oneParameter I

@[simp] private theorem oneParameter_zero (v : GroupLieAlgebra I G) : γ v 0 = (1 : G) :=
  (boundarylessOneParameterSubgroup v).map_one

private theorem oneParameter_smooth (v : GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ v) :=
  contMDiff_of_smooth_isMIntegralCurve I (contMDiff_invariantField I v)
    (isMIntegralCurve_boundarylessOneParameterSubgroup v)

private theorem conjugation_oneParameter (g : G) (v : GroupLieAlgebra I G) (t : ℝ) :
    g * γ v t * g⁻¹ = γ (groupTangentConjugation I g v) t := by
  have h := isMIntegralCurve_boundarylessOneParameterSubgroup v
  have hc : IsMIntegralCurve (fun s ↦ g * γ v s * g⁻¹)
      (mulInvariantVectorField (groupTangentConjugation I g v)) := by
    change IsMIntegralCurve (γ v) (mulInvariantVectorField v) at h
    rw [isMIntegralCurve_iff_isMIntegralCurveOn] at h ⊢
    intro s hs
    have hd := (mdifferentiableAt_conjugation I g (γ v s)).hasMFDerivAt.comp_hasMFDerivWithinAt
      s (h s hs)
    refine hd.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
    rw [show mfderiv I I (fun x : G ↦ g * x * g⁻¹) (γ v s)
        (mulInvariantVectorField v (γ v s)) =
        mulInvariantVectorField (groupTangentConjugation I g v) (g * γ v s * g⁻¹) from
      mfderiv_conjugation_mul_left_apply I g (γ v s) v]
  have hv := (contMDiff_invariantField I (groupTangentConjugation I g v)).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hv hc (isMIntegralCurve_boundarylessOneParameterSubgroup (groupTangentConjugation I g v))
      (by simp)) t

omit [I.Boundaryless] [CompleteSpace E] [T2Space G] in
private theorem product_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (F → G)) (hl : ∀ f ∈ l, ContMDiff 𝓘(ℝ, F) I ∞ f) :
    ContMDiff 𝓘(ℝ, F) I ∞ (fun x ↦ (l.map fun f ↦ f x).prod) := by
  induction l with
  | nil => simpa using (contMDiff_const : ContMDiff 𝓘(ℝ, F) I ∞ fun _ : F ↦ (1 : G))
  | cons f l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hl f List.mem_cons_self).mul (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))

private def parameterProduct {n : ℕ} (v : Fin n → GroupLieAlgebra I G) (t : Fin n → ℝ) : G :=
  ((List.finRange n).map fun i ↦ γ (v i) (t i)).prod

private theorem parameterProduct_smooth {n : ℕ} (v : Fin n → GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞ (parameterProduct I v) := by
  have h := product_smooth I
    ((List.finRange n).map fun i (t : Fin n → ℝ) ↦ γ (v i) (t i)) (by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro i
      exact (oneParameter_smooth I (v i)).comp
        (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contMDiff)
  simp only [List.map_map, Function.comp_def] at h
  exact h

private theorem parameterProduct_zero {n : ℕ} (v : Fin n → GroupLieAlgebra I G) :
    parameterProduct I v 0 = 1 := by
  simp [parameterProduct]

private theorem parameterProduct_single {n : ℕ} (v : Fin n → GroupLieAlgebra I G)
    (i : Fin n) (s : ℝ) :
    parameterProduct I v (Pi.single i s) = γ (v i) s := by
  unfold parameterProduct
  rw [List.prod_map_eq_pow_single i _ (fun j hj _ ↦ by
    simp [Pi.single_eq_of_ne hj])]
  simp

variable [FiniteDimensional ℝ E]

/-- Multiply one-parameter subgroups in the directions of a basis of a tangent subspace. -/
def subspaceParameterProduct (P : Submodule ℝ E) (x : P) : G :=
  let b := Module.finBasis ℝ P
  parameterProduct I (fun i ↦ (b i : E)) (b.equivFun x)

@[simp] theorem subspaceParameterProduct_zero (P : Submodule ℝ E) :
    subspaceParameterProduct I P 0 = (1 : G) := by
  simp [subspaceParameterProduct, parameterProduct_zero]

theorem contMDiff_subspaceParameterProduct (P : Submodule ℝ E) :
    ContMDiff 𝓘(ℝ, P) I ∞ (subspaceParameterProduct I P : P → G) := by
  let b := Module.finBasis ℝ P
  let L : P ≃L[ℝ] (Fin (Module.finrank ℝ P) → ℝ) := b.equivFun.toContinuousLinearEquiv
  exact (parameterProduct_smooth I (fun i ↦ (b i : E))).comp L.contDiff.contMDiff

theorem hasMFDerivAt_subspaceParameterProduct (P : Submodule ℝ E) :
    HasMFDerivAt 𝓘(ℝ, P) I (subspaceParameterProduct I P : P → G) 0 P.subtypeL := by
  let b := Module.finBasis ℝ P
  let φ := extChartAt I (1 : G)
  let a : P → G := subspaceParameterProduct I P
  have ha0 : a 0 = 1 := subspaceParameterProduct_zero I P
  have hs := (contMDiff_subspaceParameterProduct I (G := G) P) 0
  have hφa : ContDiffAt ℝ ∞ (φ ∘ a) 0 := by
    change ContMDiffAt 𝓘(ℝ, P) I ∞ a 0 at hs
    have h := (contMDiffAt_iff_target.mp hs).2
    rw [ha0] at h
    exact h.contDiffAt
  let L := fderiv ℝ (φ ∘ a) 0
  have hd : HasFDerivAt (φ ∘ a) L 0 := (hφa.differentiableAt (by simp)).hasFDerivAt
  have hL : L = P.subtypeL := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    have hi : HasDerivAt (fun t : ℝ ↦ t • b i) (b i) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const (b i)
      rw [one_smul] at h
      exact h
    have he : (φ ∘ a) ∘ (fun t : ℝ ↦ t • b i) = φ ∘ γ (b i : E) := by
      funext t
      change φ (parameterProduct I (fun j ↦ (b j : E)) (b.equivFun (t • b i))) = _
      rw [show b.equivFun (t • b i) = Pi.single i t by
        ext j
        by_cases hij : i = j
        · subst j
          simp
        · simp [Ne.symm hij]]
      rw [parameterProduct_single]
      rfl
    have hd' : HasFDerivAt (φ ∘ a) L ((0 : ℝ) • b i) := by simpa only [zero_smul] using hd
    have h := hd'.comp_hasDerivAt (0 : ℝ) hi
    rw [he] at h
    exact h.unique (hasDerivAt_boundarylessOneParameterSubgroup (b i : E))
  have hm : MDifferentiableAt 𝓘(ℝ, P) I a 0 := hs.mdifferentiableAt (by simp)
  refine hm.hasMFDerivAt.congr_mfderiv ?_
  rw [hm.mfderiv_abuse]
  simp only [writtenInExtChartAt, ha0, extChartAt_model_space_eq_id, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe, comp_id]
  exact hL

/-- If the adjoint action fixes every vector in a subspace, its product of one-parameter
subgroups commutes with the group element. -/
theorem commute_subspaceParameterProduct (P : Submodule ℝ E) (g : G)
    (hP : ∀ v : P, groupTangentConjugation I g (v : E) = (v : E)) (x : P) :
    Commute g (subspaceParameterProduct I P x) := by
  let b := Module.finBasis ℝ P
  change Commute g (((List.finRange _).map fun i ↦ γ (b i : E) (b.equivFun x i)).prod)
  apply Commute.list_prod_right
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  intro i
  have h := conjugation_oneParameter I g (b i : E) (b.equivFun x i)
  rw [hP (b i)] at h
  exact (mul_inv_eq_iff_eq_mul.mp h : g * _ = _ * g)

omit [I.Boundaryless] [CompleteSpace E] [T2Space G] [FiniteDimensional ℝ E] in
private theorem hasMFDerivAt_mul_at_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f h : F → G} {x : F} {A B : F →L[ℝ] E}
    (hf : HasMFDerivAt 𝓘(ℝ, F) I f x A) (hh : HasMFDerivAt 𝓘(ℝ, F) I h x B)
    (hf₀ : f x = 1) (hh₀ : h x = 1) :
    HasMFDerivAt 𝓘(ℝ, F) I (fun y ↦ f y * h y) x (A + B) := by
  have hm := (contMDiff_mul (G := G) I ∞).contMDiffAt (x := ((1 : G), (1 : G)))
  have hmd := hm.mdifferentiableAt (by simp)
  have hd : HasMFDerivAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2)
      ((1 : G), (1 : G)) (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) := by
    refine hmd.hasMFDerivAt.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    rw [mfderiv_prod_eq_add_apply hmd]
    change (mfderiv I I (fun z : G ↦ z * 1) 1) p.1 +
      (mfderiv I I (fun z : G ↦ 1 * z) 1) p.2 = p.1 + p.2
    rw [show (fun z : G ↦ z * 1) = id from funext mul_one,
      show (fun z : G ↦ 1 * z) = id from funext one_mul, mfderiv_id]
    rfl
  have he : (f x, h x) = ((1 : G), (1 : G)) := by rw [hf₀, hh₀]
  have hc := (he ▸ hd).comp x (hf.prodMk hh)
  exact hc.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

omit [I.Boundaryless] [CompleteSpace E] [T2Space G] [FiniteDimensional ℝ E] in
private theorem hasMFDerivAt_inv_at_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G} {x : F} {A : F →L[ℝ] E}
    (hf : HasMFDerivAt 𝓘(ℝ, F) I f x A) (hf₀ : f x = 1) :
    HasMFDerivAt 𝓘(ℝ, F) I (fun y ↦ (f y)⁻¹) x (-A) := by
  have hd := ((contMDiff_inv (G := G) (I := I) (n := ∞)).contMDiffAt
    (x := f x)).mdifferentiableAt (by simp)
  let C : F →L[ℝ] E := (mfderiv I I (Inv.inv : G → G) (f x)).comp A
  have hc : HasMFDerivAt 𝓘(ℝ, F) I (fun y ↦ (f y)⁻¹) x C := hd.hasMFDerivAt.comp x hf
  have h := hasMFDerivAt_mul_at_one I (B := C) hf hc hf₀ (by simp [hf₀])
  have hzero : A + C = 0 := by
    rw [show (fun y : F ↦ f y * (f y)⁻¹) = fun _ ↦ (1 : G) from
      funext fun y ↦ mul_inv_cancel (f y)] at h
    exact h.mfderiv.symm.trans mfderiv_const
  exact hc.congr_mfderiv (eq_neg_of_add_eq_zero_right hzero)

/-- The derivative of the conjugation orbit map at the identity, in the coordinates
obtained by left translating the orbit point by `g⁻¹`. -/
def conjugationDifference (g : G) : E →ₗ[ℝ] E :=
  (groupTangentConjugation I g⁻¹).toLinearMap - LinearMap.id

local notation "D" => conjugationDifference I
local notation "Slice(" g ")" => LinearMap.range (D g) × LinearMap.ker (D g)

/-- Local conjugation of the translated centralizer slice by a transverse parameter. -/
def boundarylessConjugationSlice (g : G) (z : Slice(g)) : G :=
  let a := subspaceParameterProduct I (LinearMap.range (D g)) z.1
  let b := subspaceParameterProduct I (LinearMap.ker (D g)) z.2
  a * (g * b) * a⁻¹

@[simp] theorem boundarylessConjugationSlice_zero (g : G) :
    boundarylessConjugationSlice I g 0 = g := by
  change subspaceParameterProduct I _ 0 * (g * subspaceParameterProduct I _ 0) *
    (subspaceParameterProduct I _ 0)⁻¹ = g
  simp

theorem contMDiff_boundarylessConjugationSlice (g : G) :
    ContMDiff 𝓘(ℝ, Slice(g)) I ∞ (boundarylessConjugationSlice I g) := by
  have ha := (contMDiff_subspaceParameterProduct I (G := G) (LinearMap.range (D g))).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Slice(g) → _)).contMDiff
  have hb := (contMDiff_subspaceParameterProduct I (G := G) (LinearMap.ker (D g))).comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Slice(g) → _)).contMDiff
  exact (ha.mul (contMDiff_const.mul hb)).mul ha.inv

/-- The second block of the slice takes values in the centralizer of the orbit point. -/
theorem commute_centralizerParameter (g : G) (y : LinearMap.ker (D g)) :
    Commute g (subspaceParameterProduct I (LinearMap.ker (D g)) y) := by
  have h := commute_subspaceParameterProduct I (LinearMap.ker (D g)) g⁻¹
    (fun v ↦ sub_eq_zero.mp v.property) y
  simpa only [inv_inv] using h.inv_left

private theorem hasMFDerivAt_leftTranslatedSlice (g : G)
    (hD : IsCompl (LinearMap.range (D g)) (LinearMap.ker (D g))) :
    HasMFDerivAt 𝓘(ℝ, Slice(g)) I (fun z ↦ g⁻¹ * boundarylessConjugationSlice I g z) 0
      (Langlands.LinearAlgebra.rangeKerSliceEquiv (D g) hD).toContinuousLinearEquiv.toContinuousLinearMap := by
  let a : Slice(g) → G := subspaceParameterProduct I (LinearMap.range (D g)) ∘ Prod.fst
  let b : Slice(g) → G := subspaceParameterProduct I (LinearMap.ker (D g)) ∘ Prod.snd
  let X : Slice(g) →L[ℝ] E := (LinearMap.range (D g)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let Y : Slice(g) →L[ℝ] E := (LinearMap.ker (D g)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have ha0 : a 0 = 1 := subspaceParameterProduct_zero I (LinearMap.range (D g))
  have hb0 : b 0 = 1 := subspaceParameterProduct_zero I (LinearMap.ker (D g))
  have ha : HasMFDerivAt 𝓘(ℝ, Slice(g)) I a 0 X :=
    (hasMFDerivAt_subspaceParameterProduct I (G := G) (LinearMap.range (D g))).comp 0
      hasFDerivAt_fst.hasMFDerivAt
  have hb : HasMFDerivAt 𝓘(ℝ, Slice(g)) I b 0 Y :=
    (hasMFDerivAt_subspaceParameterProduct I (G := G) (LinearMap.ker (D g))).comp 0
      hasFDerivAt_snd.hasMFDerivAt
  let c (x : G) : G := g⁻¹ * x * (g⁻¹)⁻¹
  let A : E →L[ℝ] E := groupTangentConjugation I g⁻¹
  have hc : HasMFDerivAt I I c (a 0) A := by
    rw [ha0]
    exact (mdifferentiableAt_conjugation I g⁻¹ 1).hasMFDerivAt
  have hc0 : c (a 0) = 1 := by simp [c, ha0]
  have hcb := hasMFDerivAt_mul_at_one I (A := A.comp X) (B := Y)
    (hc.comp 0 ha) hb hc0 hb0
  have h := hasMFDerivAt_mul_at_one I (A := A.comp X + Y) (B := -X) hcb
    (hasMFDerivAt_inv_at_one I ha ha0) (by simp [hc0, hb0]) (by simp [ha0])
  have he : (fun z ↦ c (a z) * b z * (a z)⁻¹) =
      (fun z ↦ g⁻¹ * boundarylessConjugationSlice I g z) := by
    funext z
    simp only [c, boundarylessConjugationSlice, a, b, comp_apply, inv_inv, mul_assoc]
  rw [← he]
  refine h.congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  change A (z.1 : E) + (z.2 : E) + -(z.1 : E) =
    Langlands.LinearAlgebra.rangeKerSliceEquiv (D g) hD z
  rw [Langlands.LinearAlgebra.rangeKerSliceEquiv_apply]
  change _ = A (z.1 : E) - (z.1 : E) + (z.2 : E)
  abel

omit [CompleteSpace E] [T2Space G] [FiniteDimensional ℝ E] in
private theorem isLocalDiffeomorphAt_of_invertibleDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : F → G} {x : F} {A : F ≃L[ℝ] E}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f)
    (hd : HasMFDerivAt 𝓘(ℝ, F) I f x A.toContinuousLinearMap) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ f x := by
  let c := (chartAt H (f x)).trans I.toHomeomorph.toOpenPartialHomeomorph
  let ψ : F → E := c ∘ f
  let U := f ⁻¹' c.source
  have hx : f x ∈ c.source := ⟨mem_chart_source H (f x), mem_univ _⟩
  have hU : IsOpen U := c.open_source.preimage hf.continuous
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    ((contMDiffOn_extChartAt (I := I) (x := f x)).comp hf.contMDiffOn (fun _ hz ↦ hz.1)).contDiffOn
  have hdψ : HasFDerivAt ψ A.toContinuousLinearMap x := by
    have hc := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (f x))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at hc
    have h := (hc.comp x hd).hasFDerivAt
    rw [ContinuousLinearMap.id_comp] at h
    exact h
  let V := U ∩ (fderiv ℝ ψ) ⁻¹' {L | ContinuousLinearMap.IsInvertible L}
  have hV : IsOpen V := (hψ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
    hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hxV : x ∈ V := by
    refine ⟨hx, ?_⟩
    change (fderiv ℝ ψ x).IsInvertible
    rw [hdψ.fderiv]
    exact ⟨A, rfl⟩
  have hs := hψ.contDiffAt (hU.mem_nhds hx)
  let e := hs.toOpenPartialHomeomorph ψ hdψ (by simp)
  let e' := e.restrOpen V hV
  let e'' := e'.trans c.symm
  have he' : x ∈ e'.source := ⟨hs.mem_toOpenPartialHomeomorph_source hdψ (by simp), hxV⟩
  have he'' : x ∈ e''.source := ⟨he', c.map_source hx⟩
  have hforward : EqOn f e'' e''.source := fun y hy ↦
    (c.left_inv hy.1.2.1).symm
  have hinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e'.symm e'.target := by
    intro y hy
    have hv : e'.symm y ∈ V := (e'.map_target hy).2
    obtain ⟨B, hB⟩ := hv.2
    have hdiff := hψ.contDiffAt (hU.mem_nhds hv.1)
    have hder : HasFDerivAt e' B.toContinuousLinearMap (e'.symm y) :=
      ((hdiff.differentiableAt (by simp)).hasFDerivAt).congr_fderiv hB.symm
    exact (e'.contDiffAt_symm hy hder hdiff).contMDiffAt.contMDiffWithinAt
  refine ⟨{ toPartialEquiv := e''.toPartialEquiv
            open_source := e''.open_source
            open_target := e''.open_target
            contMDiffOn_toFun := hf.contMDiffOn.congr (fun y hy ↦ (hforward hy).symm)
            contMDiffOn_invFun := ?_ }, he'', hforward⟩
  exact hinv.comp ((contMDiffOn_extChartAt (I := I) (x := f x)).mono
    (fun _ hy ↦ hy.1.1)) (fun _ hy ↦ hy.2)

/-- When the adjoint fixed space and transverse range are complementary, conjugation
of the centralizer slice is a smooth local diffeomorphism at the origin. -/
theorem isLocalDiffeomorphAt_boundarylessConjugationSlice (g : G)
    (hD : IsCompl (LinearMap.range (D g)) (LinearMap.ker (D g))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Slice(g)) I ∞ (boundarylessConjugationSlice I g) 0 := by
  let : CompleteSpace (Slice(g)) := FiniteDimensional.complete ℝ _
  have h := isLocalDiffeomorphAt_of_invertibleDerivative I
    (contMDiff_const.mul (contMDiff_boundarylessConjugationSlice I g))
    (hasMFDerivAt_leftTranslatedSlice I g hD)
  let m : Diffeomorph I I G G ∞ := {
    toEquiv := Equiv.mulLeft g
    contMDiff_toFun := contMDiff_mul_left
    contMDiff_invFun := contMDiff_mul_left }
  have hm := h.comp I G (m.isLocalDiffeomorph (g⁻¹ * boundarylessConjugationSlice I g 0))
  change IsLocalDiffeomorphAt 𝓘(ℝ, Slice(g)) I ∞
    (m ∘ fun z ↦ g⁻¹ * boundarylessConjugationSlice I g z) 0 at hm
  have he : m ∘ (fun z ↦ g⁻¹ * boundarylessConjugationSlice I g z) =
      boundarylessConjugationSlice I g := by
    funext z
    change g * (g⁻¹ * boundarylessConjugationSlice I g z) = boundarylessConjugationSlice I g z
    simp
  rwa [he] at hm

omit [CompleteSpace E] in
private theorem isCompl_range_ker_of_isSemisimple (L : Module.End ℝ E)
    (hL : Module.End.IsSemisimple L) : IsCompl (LinearMap.range L) (LinearMap.ker L) := by
  have hk : LinearMap.ker L ∈ L.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    change L x ∈ LinearMap.ker L
    rw [show L x = 0 from hx]
    exact Submodule.zero_mem _
  obtain ⟨Q, hQ, hcomp⟩ := Module.End.isSemisimple_iff.mp hL (LinearMap.ker L) hk
  have hr : LinearMap.range L ≤ Q := by
    rintro y ⟨x, rfl⟩
    have hx : x ∈ LinearMap.ker L ⊔ Q := by rw [hcomp.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, show L u = 0 from hu, zero_add]
    rw [Module.End.mem_invtSubmodule] at hQ
    exact hQ hv
  exact (Submodule.isCompl_iff_disjoint _ _ L.finrank_range_add_finrank_ker.ge).2
    (Disjoint.mono_left hr hcomp.disjoint.symm)

omit [I.Boundaryless] [CompleteSpace E] [T2Space G] in
/-- Semisimplicity of the tangent adjoint action supplies the complementary spaces
in the local conjugation coordinates. -/
theorem isCompl_conjugationDifference_of_adjoint_semisimple (g : G)
    (hg : Module.End.IsSemisimple (groupTangentConjugation I g).toLinearMap) :
    IsCompl (LinearMap.range (D g)) (LinearMap.ker (D g)) := by
  let A (a : G) : E →L[ℝ] E := groupTangentConjugation I a
  have hA (a : G) (x : E) : A a⁻¹ (A a x) = x := groupTangentConjugation_inv_apply I a x
  have hunit : algebraMap ℝ (Module.End ℝ E) 1 = LinearMap.id := by
    rw [map_one]
    rfl
  have hD : Module.End.IsSemisimple (D g⁻¹) := by
    rw [conjugationDifference, inv_inv, ← hunit, Module.End.isSemisimple_sub_algebraMap_iff]
    exact hg
  have hker (a : G) : LinearMap.ker (D a⁻¹) ≤ LinearMap.ker (D a) := by
    intro x hx
    have h : A a x = x := by
      change A (a⁻¹)⁻¹ x - x = 0 at hx
      simpa only [inv_inv] using sub_eq_zero.mp hx
    change A a⁻¹ x - x = 0
    have hh := hA a x
    rw [h] at hh
    rw [hh, sub_self]
  have hrange (a : G) : LinearMap.range (D a⁻¹) ≤ LinearMap.range (D a) := by
    rintro y ⟨x, rfl⟩
    refine ⟨-(A a x), ?_⟩
    change A a⁻¹ (-(A a x)) - -(A a x) = A (a⁻¹)⁻¹ x - x
    rw [map_neg, hA, inv_inv]
    abel
  have hk : LinearMap.ker (D g⁻¹) = LinearMap.ker (D g) :=
    le_antisymm (hker g) (by simpa only [inv_inv] using hker g⁻¹)
  have hr : LinearMap.range (D g⁻¹) = LinearMap.range (D g) :=
    le_antisymm (hrange g) (by simpa only [inv_inv] using hrange g⁻¹)
  simpa only [hk, hr] using isCompl_range_ker_of_isSemisimple (D g⁻¹) hD

theorem isLocalDiffeomorphAt_boundarylessConjugationSlice_of_adjoint_semisimple (g : G)
    (hg : Module.End.IsSemisimple (groupTangentConjugation I g).toLinearMap) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Slice(g)) I ∞ (boundarylessConjugationSlice I g) 0 :=
  isLocalDiffeomorphAt_boundarylessConjugationSlice I g
    (isCompl_conjugationDifference_of_adjoint_semisimple I g hg)

end Langlands.Geometry.Manifold
