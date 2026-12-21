import Langlands.Endoscopy.Weighted.FacetGradeAction
import Langlands.Endoscopy.Weighted.FacetMean

/-! # The height increment in the varying Levi test -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Inherited

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 170000

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T T' q q' : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {s : Transport T k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  {Y₁ : Inherited s S W v₀ e P} {Z₁ : Residual s v} {U₁ : Y₁.At Z₁}

theorem At.Inclusion.trans_action {U : Y.At Z} (j : U₁.Inclusion U) (i : U.Inclusion U₀)
    (y : U₁.compact.K) :
    (j.trans i).action d y = i.action d (j.map y) := by
  have eq : (j.trans i).map y = i.map (j.map y) := by
    apply Subtype.ext
    change rationalPoints.map (j.j ≫ i.j) y.val = rationalPoints.map i.j (rationalPoints.map j.j y.val)
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  exact congrArg (U₀.action d) eq

namespace Parabolic

private local instance pt : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance ms : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G

variable (J : Y.Parabolic T q) (J' : Y.Parabolic T' q') (U : Y.At Z) (i : U.Inclusion U₀)
  (π : t.flat e T' → t.flat e T) (u : t.flat e T' → ℂ)
  (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)

theorem heightVector_mul_zero (l : rationalPoints J.L.G) (hl : valuationHeight J.L.G l = 0)
    (x : rationalPoints Y.C.G) :
    J.heightVector (rationalPoints.map J.l l * x) = J.heightVector x := by
  apply J.height.1
  rw [J.eval_heightVector, J.eval_heightVector, J.Q.height_mul, hl, zero_add]

/-- The test on the Levi grade after integration over the ambient compact.
`π` sends the smaller face's height to the original height. -/
def kernelTest {h : T ⊆ R₀} (hs : t₀.Restricts s h)
    (H : t.flat e T') (σ : Equiv.Perm (t₀.grade v d)) (z : s.grade v d) : ℂ :=
  J'.mean U i d fun H' τ => ψ (π H') (σ⁻¹ * τ) (hs.pullAction σ⁻¹ z) * u (H' - H)

private theorem shift_integral (a : U.compact.K) (f : rationalPoints Y.C.G → ℂ) :
    (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f (a.val * x)
      ∂(RationalLie.groupHaar Y.base.model)) =
    ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f x
      ∂(RationalLie.groupHaar Y.base.model) := by
  rw [← integral_indicator U.compact.isOpen.measurableSet,
    ← integral_indicator U.compact.isOpen.measurableSet]
  have he : (U.compact.K : Set (rationalPoints Y.C.G)).indicator (fun x => f (a.val * x)) =
      fun x => (U.compact.K : Set (rationalPoints Y.C.G)).indicator f (a.val * x) := by
    funext x
    have hx : a.val * x ∈ U.compact.K ↔ x ∈ U.compact.K := by
      constructor
      · intro h
        simpa using U.compact.K.mul_mem (U.compact.K.inv_mem a.property) h
      exact U.compact.K.mul_mem a.property
    by_cases h : x ∈ U.compact.K
    · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr h),
        Set.indicator_of_mem (SetLike.mem_coe.mpr (hx.mpr h))]
    rw [Set.indicator_of_notMem (by simpa using h),
      Set.indicator_of_notMem (by simpa using mt hx.mp h)]
  rw [he, integral_mul_left_eq_self]

variable (j : U₁.Inclusion U)

/-- The normalized change of variables in §5.3(6), evaluated at a Lie vector. -/
theorem integral_kernelTest [FiniteDimensional ℝ V]
    (hc : Y₀.f.Restricts Y₁.f (j.trans i).sub (j.trans i).j)
    (hp : ∀ x, J.heightVector x = π (J'.heightVector x))
    (y : U₁.compact.K)
    (hy : ∃ l, rationalPoints.map J.l l = (j.map y).val ∧ valuationHeight J.L.G l = 0)
    (X : RationalLie.Space Y₁.C.G) (f : rationalPoints Y.C.G → ℂ)
    (hf : ∀ x : U.compact.K, f x.val =
      Y₁.f.inflate (U₁.compact.range_eq d) (ψ (J.heightVector x.val) (i.action d x))
        (y.val⁻¹ • X) * u (J'.heightVector ((j.map y).val * x.val) - J'.heightVector (j.map y).val)) :
    U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f x
      ∂(RationalLie.groupHaar Y.base.model)) =
    Y₁.f.inflate (U₁.compact.range_eq d)
      (J'.kernelTest U i π u ψ (j.trans i).transport (J'.heightVector (j.map y).val)
        ((j.trans i).action d y)) X := by
  obtain ⟨l, hl, hv⟩ := hy
  have ht (x : U.compact.K) : J.heightVector ((j.map y)⁻¹ * x : U.compact.K).val =
      π (J'.heightVector x.val) := by
    rw [← hp, ← J.heightVector_mul_zero l hv ((j.map y)⁻¹ * x : U.compact.K).val, hl]
    simp
  have hshift (x : U.compact.K) :
      f (((j.map y)⁻¹ : U.compact.K).val * x.val) =
        Y₁.f.inflate (U₁.compact.range_eq d)
          (fun z => ψ (π (J'.heightVector x.val)) (((j.trans i).action d y)⁻¹ * i.action d x)
            ((j.trans i).transport.pullAction ((j.trans i).action d y)⁻¹ z)) X *
              u (J'.heightVector x.val - J'.heightVector (j.map y).val) := by
    rw [show ((j.map y)⁻¹ : U.compact.K).val * x.val = ((j.map y)⁻¹ * x : U.compact.K).val from rfl,
      hf, ht, map_mul, map_inv, ← j.trans_action i, ← Subgroup.coe_inv,
      (j.trans i).inflate_action hc, map_inv]
    simp
  rw [← shift_integral U (j.map y)⁻¹ f]
  by_cases hx : X ∈ Y₁.f.lattice v d
  · unfold Chart.Coordinates.inflate
    rw [dite_eq_left hx]
    apply J'.integral_mean U i d
    intro x
    simpa only [Chart.Coordinates.inflate, dite_eq_left hx] using hshift x
  · have hz : ∀ x : U.compact.K, f (((j.map y)⁻¹ : U.compact.K).val * x.val) = 0 := by
      intro x
      simpa only [Chart.Coordinates.inflate, dite_eq_right hx, zero_mul] using hshift x
    rw [setIntegral_congr_fun U.compact.isOpen.measurableSet
      (g := fun _ => (0 : ℂ)) (fun x h => hz ⟨x, h⟩)]
    simp [Chart.Coordinates.inflate, hx]

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {Y₀' : Inherited t₀ S W v₀ e P'}
  {U₀' : Y₀'.At Z₀} (J'' : Y'.Parabolic T' q') (U' : Y'.At Z) (i' : U'.Inclusion U₀')

theorem kernelTest_eq {h : T ⊆ R₀} (hs : t₀.Restricts s h)
    (hm : ∀ H σ, J'.outerMass U i d H σ = J''.outerMass U' i' d H σ) :
    J'.kernelTest U i π u ψ hs = J''.kernelTest U' i' π u ψ hs := by
  funext H σ z
  exact J'.mean_eq U i d J'' U' i' hm _

end Parabolic
end Langlands.Endoscopy.Weighted.Facet.Inherited
