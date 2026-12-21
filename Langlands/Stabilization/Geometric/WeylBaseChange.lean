import Langlands.Stabilization.Geometric.Admissibility
import Langlands.GroupScheme.Dynamic.AdjointDeterminantModelIndependence
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.ScalarExtension
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The generalized Weyl discriminant under localization -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Polynomial

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} {H : GroupScheme (Spec (CommRingCat.of K))}

private theorem affine_of_section_left (g : rationalPoints G) :
    (toUnit ((algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k k))) ≫ g).left =
      g.left := by
  rw [Over.comp_left, show ∀ X : Over (Spec (CommRingCat.of k)), (toUnit X).left = X.hom
    from fun X => by simp]
  change Spec.map (𝟙 (CommRingCat.of k)) ≫ g.left = _
  simp

private theorem affine_rationalExtend (g : rationalPoints G) :
    Lie.affineBaseChangeEquiv k K G K (toUnit _ ≫ rationalExtend k K G g) =
      Lie.affineMap G (Algebra.ofId k K) (toUnit _ ≫ g) := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left]
  erw [affine_of_section_left (rationalExtend k K G g), rationalExtend_fst]
  change _ = baseMap k K ≫ (toUnit ((algSpec (CommRingCat.of k)).obj
    (Opposite.op (CommAlgCat.of k k))) ≫ g).left
  rw [affine_of_section_left]

section Lie

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
  (e : baseChanged k K G ≅ H)

local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- Scalar extension on the Lie algebra followed by the given identification
of the base changed group with the local group. -/
def localizedLieEquiv : K ⊗[k] Additive (lieKernel G k) ≃ₗ[K] Additive (lieKernel H K) :=
  (Lie.kernelScalarExtension G K).trans
    ((Lie.kernelBaseChangeLinearEquiv k K G K).symm.trans (lieKernelLinearEquiv e K))

set_option maxHeartbeats 550000 in
theorem localizedLieEquiv_adjoint (g : rationalPoints G) (a : K)
    (x : Additive (lieKernel G k)) :
    localizedLieEquiv e (a ⊗ₜ[k] adjoint G k (toUnit _ ≫ g) x) =
      adjoint H K (toUnit _ ≫ rationalPoints.map e.hom (rationalExtend k K G g))
        (localizedLieEquiv e (a ⊗ₜ[k] x)) := by
  let y : Lie.AffinePoints (baseChanged k K G) K := toUnit _ ≫ rationalExtend k K G g
  let b := Lie.kernelBaseChangeLinearEquiv k K G K
  have hi : b.symm (lieKernelMapLinear G (Algebra.ofId k K) (adjoint G k (toUnit _ ≫ g) x)) =
      adjoint (baseChanged k K G) K y (b.symm (lieKernelMapLinear G (Algebra.ofId k K) x)) := by
    apply b.injective
    simp only [b, y, LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
      adjoint_naturality]
    erw [affine_rationalExtend (K := K) g]
  simp only [localizedLieEquiv, LinearEquiv.trans_apply, Lie.kernelScalarExtension_tmul,
    map_smul, rationalPoints.map_apply, ← Category.assoc]
  erw [hi]
  exact congrArg (a • ·) (lieKernelHomLinear_adjoint e.hom y _)

end Lie

private theorem charpoly_baseChange_intertwine {M N : Type*} [AddCommGroup M] [Module k M]
    [Module.Finite k M] [AddCommGroup N] [Module K N] [Module.Finite K N]
    (e : K ⊗[k] M ≃ₗ[K] N) (f : Module.End k M) (g : Module.End K N)
    (h : ∀ (a : K) (x : M), e (a ⊗ₜ[k] f x) = g (e (a ⊗ₜ[k] x))) :
    LinearMap.charpoly (g - 1) = (LinearMap.charpoly (f - 1)).map (algebraMap k K) := by
  rw [← LinearMap.charpoly_baseChange, ← e.charpoly_conj]
  congr 1
  ext v
  obtain ⟨v, rfl⟩ := e.surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, LinearMap.sub_apply, LinearMap.sub_apply,
      Module.End.one_apply, Module.End.one_apply, TensorProduct.tmul_sub, map_sub, h]

/-- Polynomial compatibility for a point of a group localized through any
specified isomorphism over the larger field. -/
theorem weylPolynomial_localize (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : baseChanged k K G ≅ H) (g : rationalPoints G) :
    weylPolynomial hH (rationalPoints.map e.hom (rationalExtend k K G g)) =
      (weylPolynomial hG g).map (algebraMap k K) := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ := hH.isAffineHom
  let _ := hH.smooth
  exact charpoly_baseChange_intertwine (localizedLieEquiv e)
    (adjoint G k (toUnit _ ≫ g))
    (adjoint H K (toUnit _ ≫ rationalPoints.map e.hom (rationalExtend k K G g)))
    (localizedLieEquiv_adjoint e g)

theorem weylDiscriminant_localize (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : baseChanged k K G ≅ H) (g : rationalPoints G) :
    weylDiscriminant hH (rationalPoints.map e.hom (rationalExtend k K G g)) =
      algebraMap k K (weylDiscriminant hG g) := by
  rw [weylDiscriminant, weylPolynomial_localize hG, weylDiscriminant]
  let p := weylPolynomial hG g
  let f := algebraMap k K
  have hp : p ≠ 0 := (weylPolynomial_monic hG g).ne_zero
  have hd : (p.map f).natTrailingDegree = p.natTrailingDegree := by
    apply le_antisymm
    · apply natTrailingDegree_le_of_ne_zero
      rw [coeff_map, map_ne_zero_iff f f.injective]
      exact coeff_natTrailingDegree_ne_zero.mpr hp
    · apply le_natTrailingDegree ((weylPolynomial_monic hG g).map f).ne_zero
      intro n hn
      rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hn, map_zero]
  change (p.map f).coeff (p.map f).natTrailingDegree = f (p.coeff p.natTrailingDegree)
  rw [hd, coeff_map]

end Langlands.Stabilization.Geometric
