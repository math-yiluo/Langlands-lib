import Langlands.Endoscopy.Weighted.FacetIwahoriMotion
import Langlands.Endoscopy.Weighted.FacetProjection
import Langlands.Endoscopy.Weighted.FacetChartHeightProof

/-! # The central height of an Iwahori–Weyl lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj TensorProduct

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {t : Transport R k} {s : Transport T k}
  {v₀ v l : ToralPoint D ℚ}

/-- Projection of a rational direction to the flat of a Levi does not change
its value on a rational character of that Levi. -/
theorem Chart.eval_flatHeight (C : Chart T P) (he : t.Invariant e) {h : T ⊆ R}
    (hs : t.Restricts s h) (hl : t.RationalDirection l) (χ : rationalCharacters C.G) :
    C.eval t e (t.flatHeight e T l) χ = (l (LeviHeight.restrict C.p C.L χ) : ℝ) := by
  have hm : e.symm (realCocharacter l) ∈ t.flat e ∅ := by
    refine ⟨?_, fun τ z => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact False.elim ha
    · rw [LinearEquiv.apply_symm_apply]
      induction z using TensorProduct.inductionOn with
      | tmul q z => simp [realCocharacter, LinearMap.liftBaseChange_tmul, hl τ z]
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  refine (C.eval_projection he hs (U := ∅) ⟨_, hm⟩ χ).trans ?_
  change e (e.symm (realCocharacter l)) (ratMap D.X (LeviHeight.restrict C.p C.L χ)) = _
  simp [realCocharacter, ratMap, LinearMap.liftBaseChange_tmul]

/-- The central component of the displacement of a lift gives its valuation
height on the rational characters of the ambient group. -/
theorem Chart.Lifts.valuationHeight_eq_flatHeight {C : Chart R P} {n : t.iwahoriWeyl v₀}
    {g : rationalPoints C.G} (hn : C.Lifts t n g) (ht : C.Realizes t) (he : t.Invariant e)
    (h₀ : t.Position v₀) (hv : t.Position v) :
    valuationHeight C.G g = C.eval t e (t.flatHeight e R (n.val v - v)) := by
  apply AddMonoidHom.ext
  intro χ
  rw [C.eval_flatHeight he (ChartHeight.restricts_refl t)
    (ht.iwahoriWeyl_displacement h₀ n.property v hv)]
  exact (hn v hv).height χ

end Langlands.Endoscopy.Weighted.Facet
