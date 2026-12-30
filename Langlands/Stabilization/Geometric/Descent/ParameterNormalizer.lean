import Langlands.Stabilization.Geometric.Descent.ParameterOuter
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity

/-! # The finite Weyl group on the dual torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof Elliptic.DualRealization

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  (M : DualModel F G L) (a : Choice F G)
local notation "T" => centreRep (Elliptic.torusAction a)

/-- The image of the matrix normalizer on the dual torus in additive coordinates. -/
def matrixWeyl : Subgroup (T ≃ₗ[ℤ] T) where
  carrier := {w | ∃ x, Represents (a := a) M w x}
  one_mem' := ⟨1, L.dual.one_mem, fun z => by rw [one_mul, inv_one, mul_one, one_smul]⟩
  mul_mem' := by
    rintro w v ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨_, hx.mul hy⟩
  inv_mem' := by
    rintro w ⟨x, hx⟩
    exact ⟨_, hx.inv⟩

private theorem normalizer_map {x : ComplexGL L.n}
    (hx : x ∈ Subgroup.normalizer (M.embed a).range) :
    ∃ f : T → T, ∀ z, point M a (f z) = x * point M a z * x⁻¹ := by
  suffices ∀ z : T, ∃ t : T, point M a t = x * point M a z * x⁻¹ by
    exact Classical.axiomOfChoice this
  intro z
  obtain ⟨u, hu⟩ := (Subgroup.mem_normalizer_iff.mp hx (point M a z)).mp ⟨_, rfl⟩
  exact ⟨addPoint a u, hu⟩

/-- Every element normalizing the embedded torus determines an invertible
 additive transformation, with inverse induced by the inverse matrix. -/
theorem matrixWeyl_full : FullWeyl M a (matrixWeyl M a) where
  lift w := w.property
  cover x hx h := by
    obtain ⟨f, hf⟩ := normalizer_map M a h
    have hinv : x⁻¹ ∈ Subgroup.normalizer (M.embed a).range := Subgroup.inv_mem _ h
    obtain ⟨g, hg⟩ := normalizer_map M a hinv
    let e : T ≃+ T := {
      toFun := f
      invFun := g
      left_inv := fun z => by
        apply point_injective M a
        rw [hg, hf]
        group
      right_inv := fun z => by
        apply point_injective M a
        rw [hf, hg]
        group
      map_add' := fun z u => by
        apply point_injective M a
        rw [hf, point_add, point_add, hf, hf]
        group }
    have he : Represents (a := a) M e.toIntLinearEquiv x := ⟨hx, fun z => (hf z).symm⟩
    exact ⟨⟨e.toIntLinearEquiv, x, he⟩, he⟩

/-- Two elements of the matrix Weyl group agreeing on all torus points coincide. -/
theorem matrixWeyl_ext {w v : matrixWeyl M a} (h : ∀ z : T, w • z = v • z) : w = v :=
  Subtype.ext (LinearEquiv.ext h)

private def onCharacters (w : matrixWeyl M a) : TorusDualPoints a →* TorusDualPoints a where
  toFun z := mulPoint a (w • (show T from addPoint a z))
  map_one' := by
    change mulPoint a (w • (0 : T)) = 1
    rw [smul_zero]
    rfl
  map_mul' z u := by
    change mulPoint a (w • ((show T from addPoint a z) + (show T from addPoint a u))) = _
    rw [smul_add]
    rfl

/-- The diagonal weights of the faithful torus embedding give a finite bound
 for the number of transformations, even when the weights have multiplicities. -/
instance matrixWeyl_finite : Finite (matrixWeyl M a) := by
  obtain ⟨p, μ, hp⟩ := (M.isDual a).2.2.1
  have hweight (w : matrixWeyl M a) (i : Fin L.n) : ∃ k, ∀ z,
      onCharacters M a w z (Multiplicative.ofAdd (μ i)) = z (Multiplicative.ofAdd (μ k)) := by
    obtain ⟨x, hx⟩ := (matrixWeyl_full M a).lift w
    exact exists_weight_eq (M.embed a) (M.embed a) p p μ μ hp hp x (onCharacters M a w)
      (fun z => (hx.2 (addPoint a z)).symm) i
  choose index hindex using hweight
  apply Finite.of_injective index
  intro w v h
  apply matrixWeyl_ext M a
  intro t
  apply point_injective M a
  apply mul_left_cancel (a := p)
  apply mul_right_cancel (b := p⁻¹)
  apply Units.ext
  change (p * M.embed a (onCharacters M a w (mulPoint a t)) * p⁻¹).val =
    (p * M.embed a (onCharacters M a v (mulPoint a t)) * p⁻¹).val
  rw [hp, hp]
  congr 1
  funext i
  rw [hindex, hindex, h]

end Langlands.Stabilization.Geometric.Descent.Parameter
