import Langlands.Representation.Archimedean.ManifoldTestEnvelopingAction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # The left regular action in smooth coordinates -/

noncomputable section

open Function Set Filter Bundle
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The tangent used by the left regular action at `g`, from the curve `y ↦ y⁻¹ * g`. -/
def leftRegularTangent (X : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
  mfderiv I I (fun y : G ↦ y⁻¹ * g) 1 X

/-- The tangent of the left regular action is a smooth vector field for each generator. -/
theorem contMDiff_leftRegularTangent (X : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞ (fun g : G ↦ (⟨g, leftRegularTangent I X g⟩ : TangentBundle I G)) := by
  let k (p : G × G) := p.1⁻¹ * p.2
  let z : G → TangentBundle I G := fun g ↦ TotalSpace.mk' E g 0
  let v : G → TangentBundle I G := fun _ ↦ TotalSpace.mk' E 1 X
  have hz : ContMDiff I I.tangent ∞ z := contMDiff_zeroSection _ _
  have hv : ContMDiff I I.tangent ∞ v := contMDiff_const
  have hprod : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have hk : ContMDiff (I.prod I) I ∞ k := contMDiff_fst.inv.mul contMDiff_snd
  have ht := hk.contMDiff_tangentMap (m := ∞) (by simp)
  convert (ht.comp hprod).comp (hv.prodMk hz) using 1
  funext g
  simp only [comp_apply, tangentMap, z, v]
  ext
  · simp [equivTangentBundleProd, k]
  · rw [mfderiv_prod_eq_add_apply (hk.mdifferentiable (by simp) _)]
    simp +instances [leftRegularTangent, equivTangentBundleProd, k]

variable (e : OpenPartialHomeomorph F G)

/-- The left regular directions at a point, expressed as a linear map in chart coordinates. -/
def coordinateLeftRegularFrame (p : F) : GroupLieAlgebra I G →L[ℝ] F :=
  (mfderiv I 𝓘(ℝ, F) e.symm (e p)).comp (mfderiv I I (fun y : G ↦ y⁻¹ * e p) 1)

/-- The tangent of the left regular action pulled back by a smooth chart. -/
def coordinateLeftRegularField (X : GroupLieAlgebra I G) (p : F) : F :=
  coordinateLeftRegularFrame I e p X

variable (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)

include he hs in
/-- The pulled-back field is smooth on the chart domain. -/
theorem contDiffOn_coordinateLeftRegularField (X : GroupLieAlgebra I G) :
    ContDiffOn ℝ ∞ (coordinateLeftRegularField I e X) e.source := by
  let V (g : G) : TangentBundle I G := ⟨g, leftRegularTangent I X g⟩
  have ht := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_target.uniqueMDiffOn
  have h : ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, F)).tangent ∞
      (tangentMapWithin I 𝓘(ℝ, F) e.symm e.target ∘ V ∘ e) e.source :=
    ht.comp ((contMDiff_leftRegularTangent I X).comp_contMDiffOn he)
      (fun p hp ↦ e.map_source hp)
  refine ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp_contMDiffOn h).contDiffOn.congr
    (fun p hp ↦ ?_)
  change mfderiv I 𝓘(ℝ, F) e.symm (e p) (leftRegularTangent I X (e p)) =
    mfderivWithin I 𝓘(ℝ, F) e.symm e.target (e p) (leftRegularTangent I X (e p))
  rw [mfderivWithin_of_isOpen e.open_target (e.map_source hp)]

include he hs in
/-- Chart coordinates turn the left regular derivative into differentiation along the field. -/
theorem leftRegularDirectionalValue_coordinate (X : GroupLieAlgebra I G) {f : G → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {p : F} (hp : p ∈ e.source) :
    leftRegularDirectionalValue I X f (e p) =
      fderiv ℝ (f ∘ e) p (coordinateLeftRegularField I e X p) := by
  let a (y : G) := y⁻¹ * e p
  have ha : ContMDiff I I ∞ a := (contMDiff_inv I ∞).mul contMDiff_const
  have ha₁ : a 1 = e p := by simp [a]
  have hfa : mfderiv I 𝓘(ℝ, ℂ) (f ∘ a) 1 =
      (mfderiv I 𝓘(ℝ, ℂ) f (e p)).comp (mfderiv I I a 1) := by
    rw [mfderiv_comp 1 (hf.mdifferentiable (by simp) _) (ha.mdifferentiable (by simp) _), ha₁]
  have hEq : (f ∘ e) ∘ e.symm =ᶠ[𝓝 (e p)] f := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with y hy
    exact congrArg f (e.right_inv hy)
  have hfe := (hf.comp_contMDiffOn he).contMDiffAt (e.open_source.mem_nhds hp)
  have hse := hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))
  have hfe' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (f ∘ e) (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact hfe.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (e p) hfe' (hse.mdifferentiableAt (by simp))
  rw [hEq.mfderiv_eq, e.left_inv hp, mfderiv_eq_fderiv] at hchain
  change mfderiv I 𝓘(ℝ, ℂ) f (e p) =
    (fderiv ℝ (f ∘ e) p).comp (mfderiv I 𝓘(ℝ, F) e.symm (e p)) at hchain
  rw [leftRegularDirectionalValue_eq]
  change (mfderiv I 𝓘(ℝ, ℂ) (f ∘ a) 1) X = _
  rw [hfa, hchain]
  rfl

include he hs in
/-- The left regular directions span the tangent space at every point of the chart domain. -/
theorem coordinateLeftRegularFrame_surjective {p : F} (hp : p ∈ e.source) :
    Function.Surjective (coordinateLeftRegularFrame I e p) := by
  let a (y : G) := y⁻¹ * e p
  let b (q : F) := e p * (e q)⁻¹
  have ha : ContMDiff I I ∞ a := (contMDiff_inv I ∞).mul contMDiff_const
  have ha₁ : a 1 = e p := by simp [a]
  have hbₚ : b p = 1 := by simp [b]
  have hb : ContMDiffOn 𝓘(ℝ, F) I ∞ b e.source := contMDiffOn_const.mul he.inv
  have hbD := (hb.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have heD : MDifferentiableAt I 𝓘(ℝ, F) e.symm (a 1) := by
    rw [ha₁]
    exact (hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt (by simp)
  have hcomp (h : F) : coordinateLeftRegularFrame I e p
      ((mfderiv 𝓘(ℝ, F) I b p) h) = h := by
    have hleft : (e.symm ∘ a) ∘ b =ᶠ[𝓝 p] id := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      simpa [a, b, mul_inv_rev, mul_assoc] using e.left_inv hq
    have hk : MDifferentiableAt I 𝓘(ℝ, F) (e.symm ∘ a) (b p) := by
      rw [hbₚ]
      exact heD.comp _ (ha.mdifferentiable (by simp) _)
    have hderiv := mfderiv_comp p hk hbD
    rw [hleft.mfderiv_eq, mfderiv_id, hbₚ,
      mfderiv_comp 1 heD (ha.mdifferentiable (by simp) _), ha₁] at hderiv
    exact (DFunLike.congr_fun hderiv h).symm
  exact fun h ↦ ⟨mfderiv 𝓘(ℝ, F) I b p h, hcomp h⟩

end Langlands.Archimedean
