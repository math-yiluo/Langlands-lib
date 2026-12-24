import Langlands.Endoscopy.Weighted.LeadingTest
import Langlands.Endoscopy.Weighted.GeometricLie

/-! # Proof of the affine pullback on the grade of a leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped Classical CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 100000

/-- The invariant orbit test at `j(h) n k` is the inflation of the translated
grade test `leadingTest τ Z φ` evaluated at `Ad(h⁻¹)b₀`. -/
theorem leadingTestPullback : LeadingTestStatement.{i,x,y,r,u} := by
  intro D R S k _ _ t s v w d M τ Z φ hφ F _ _ _ _ A B P C E f b U hb j n hj z hz hcen b₀ h k₀
    hk₀ X Y
  -- The adjoint action of a rational point is additive.
  have hadd (g : rationalPoints E.G) (a c : RationalLie.Space E.G) : g • (a + c) = g • a + g • c :=
    map_add (GroupScheme.adjoint E.G F (AffineWeil.sectionsCoeffEquiv F E.G g)) a c
  have hsum : h⁻¹ • (z.val + b₀) = z.val + Y := by
    rw [hadd, hcen]
  -- `X` is the conjugate by `k₀⁻¹` of the transport of `z + Y`.
  have hX : X = k₀⁻¹ • (n⁻¹ • Lie.targetMapLinear j F (z.val + Y)) := by
    show (rationalPoints.map j h * n * k₀)⁻¹ • Lie.targetMapLinear j F (z.val + b₀) = _
    rw [← hsum, GeometricLie.target_smul, map_inv, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul]
  let g : U.K := ⟨k₀, hk₀⟩
  have hstable (V : RationalLie.Space C.G) : k₀⁻¹ • V ∈ f.lattice v d ↔ V ∈ f.lattice v d := by
    constructor
    · intro hV
      have hg := U.stable d g ⟨_, hV⟩
      change k₀ • (k₀⁻¹ • V) ∈ f.lattice v d at hg
      rwa [smul_inv_smul] at hg
    · intro hV
      exact U.stable d g⁻¹ ⟨V, hV⟩
  have hmem : X ∈ f.lattice v d ↔ Y ∈ b.lattice w d := by
    rw [hX, hstable, hj.lattice, (b.lattice w d).add_mem_cancel_left z.property]
  refine ⟨hmem, ?_⟩
  by_cases hy : Y ∈ b.lattice w d
  · have hx : X ∈ f.lattice v d := hmem.mpr hy
    rw [dite_eq_left hx, dite_eq_left hy]
    let Y' : b.lattice w d := ⟨Y, hy⟩
    let W : f.lattice v d :=
      ⟨n⁻¹ • Lie.targetMapLinear j F (z + Y').val, (hj.lattice _).mpr (z + Y').property⟩
    have hXW : (⟨X, hx⟩ : f.lattice v d) = ⟨g⁻¹.val • W.val, U.stable d g⁻¹ W⟩ :=
      Subtype.ext hX
    -- The reduction of the transport of `z + Y` is `τ (Z + Ȳ)`.
    have hW : f.reduce v d t (U.range_eq d).le W = τ (Z + b.reduce w d s hb.le Y') := by
      apply Subtype.ext
      refine hj.leading (z + Y') (Z + b.reduce w d s hb.le Y') ?_
      rw [map_add, hz]
      rfl
    rw [hXW, U.equivariant, hφ, hW]
    rfl
  · rw [dite_eq_right (mt hmem.mp hy), dite_eq_right hy]

end Langlands.Endoscopy.Weighted.Facet
