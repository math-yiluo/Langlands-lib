import Langlands.Endoscopy.Weighted.ParameterSequences
import Langlands.Endoscopy.Weighted.RootOrbitCoroot

/-! # Root cocharacters on the parameter side -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootParameter
open Principal RootOrbitUnits Langlands.Algebra.SeparableTensor

variable {F L Ω : Type} [Field F] [NormedField L] [Field Ω] [Algebra F L] [Algebra F Ω]
  {W : Type*} [Group W] {p : W →* Gal(Ω/F)} {τ : Gal(L/F)}
  {U V : Type*} [CommGroup U] [CommGroup V] [TopologicalSpace U] {Y : TorusComplex W U V}

/-- The cocharacters on the complex side corresponding to the roots on
geometric points. -/
structure DualRoot (τ : Gal(L/F)) (p : W →* Gal(Ω/F)) (Y : TorusComplex W U V) where
  eval : (L →ₐ[F] Ω) → ℂˣ →ₜ* U
  neg : ∀ i x, eval (i.comp τ.toAlgHom) x = (eval i x)⁻¹
  equivariant : ∀ w i x, eval ((p w).toAlgHom.comp i) x = Y.act₀ w (eval i x)
  killed : ∀ i x, Y.d (eval i x) = 1

theorem continuous_pairNorm (hτ : Function.Involutive τ) :
    Continuous (pairNorm (p := p) τ hτ) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun x : RootParameter p L => fun i => axis x i * axis x (i.comp τ.toAlgHom))
  exact continuous_pi fun i => (continuous_axis i).mul (continuous_axis (i.comp τ.toAlgHom))

namespace DualRoot
variable [FiniteDimensional F L] (hτ : Function.Involutive τ) (g : Gauge τ Ω) (r : DualRoot τ p Y)

/-- Product over the positive half, defined on the full induced torus. -/
def product : RootParameter p L →* U where
  toFun x := ∏ i, if i ∈ g.pos then r.eval i (axis x i) else 1
  map_one' := by simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp

theorem product_congr {x y : RootParameter p L} (h : ∀ i ∈ g.pos, axis x i = axis y i) :
    product g r x = product g r y := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ g.pos <;> simp [hi, h]

theorem continuous_product [IsTopologicalGroup U] : Continuous (product g r) := by
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases hi : i ∈ g.pos
  · simp only [ite_eq_left hi]
    exact (r.eval i).continuous.comp (continuous_axis i)
  · simp only [ite_eq_right hi]
    exact continuous_const

theorem product_killed (x : RootParameter p L) : Y.d (product g r x) = 1 := by
  simp only [product, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact r.killed _ _
  · exact map_one _

include hτ in
theorem product_eq (g' : Gauge τ Ω) (x : normOne τ p) : product g r x.val = product g' r x.val := by
  apply Gauge.product_eq hτ g g' (fun i => r.eval i (axis x.val i))
  intro i
  have h : opposite τ x.val = x.val⁻¹ := eq_inv_of_mul_eq_one_left x.property
  have hi : axis x.val (i.comp τ.toAlgHom) = (axis x.val i)⁻¹ := by
    change axis (opposite τ x.val) i = _
    rw [h, map_inv, Pi.inv_apply]
  rw [r.neg, hi, map_inv, inv_inv]

include hτ in
theorem product_smul (w : W) (x : normOne τ p) :
    product g r (w • x).val = Y.act₀ w (product g r x.val) := by
  conv_rhs => rw [product_eq hτ g r (g.pull (p w))]
  simp only [product, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
  symm
  refine Fintype.prod_equiv (embeddingPermutation F L Ω (p w)) _ _ fun i => ?_
  have he : axis (w • x).val ((p w).toAlgHom.comp i) = axis x.val i := by
    change axis x.val ((p w).symm.toAlgHom.comp ((p w).toAlgHom.comp i)) = _
    exact congrArg (axis x.val) (AlgHom.ext fun y => (p w).symm_apply_apply (i y))
  simp only [Gauge.pull, Set.mem_ofPred_eq, embeddingPermutation_apply, he, r.equivariant]
  by_cases hi : (p w).toAlgHom.comp i ∈ g.pos <;> simp [hi]

theorem product_defect (w : W) (a : pairs τ p) :
    product g r ((normSequence τ hτ g p).defect w a).val =
      ∏ i, if i ∈ g.pos ∧ back p w i ∉ g.pos then r.eval i (axis a.val (back p w i)) else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ g.pos
  · rw [ite_eq_left hi, norm_defect τ hτ g w a i hi]
    by_cases hb : back p w i ∈ g.pos <;> simp [hi, hb]
  · simp [hi]

end DualRoot
end Langlands.Endoscopy.Weighted.RootParameter
