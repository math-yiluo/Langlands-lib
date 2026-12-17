import Langlands.Ngo.ChevalleyTorus
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.MatrixRepresentation.SplitTorusCharacterDecomposition
import Langlands.GroupScheme.MatrixRepresentation.CharacterSpanEmbedding
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Integrality of toral values over the ring of values on a conjugate -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.MatrixRepresentation
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo.Chevalley

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "R" => CommRingCat.of k
local notation "T" => p.torus.toGrp
local notation "S" => toralAlgebra k (characterLattice p.torus)

/-- The tangent matrices of a faithful representation in a weight basis. -/
private theorem diagonal_representation :
    ∃ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)) (χ : Fin n → characterLattice p.torus),
    Mono ρ.hom.hom ∧ ∀ (L : Type u) [CommRing L] [Algebra k L]
      (ξ : lieKernel T L) (x : S →ₐ[k] L), IsToralTangent ξ x →
      ρ.tangentMatrix L (toralVector p ξ).toMul =
        Matrix.diagonal (fun j => x (toralLinear k (χ j))) := by
  let := p.isConnectedReductive.smooth
  let : IsAffineHom p.torus.X.hom := p.isSplitTorus.isAffineHom
  obtain ⟨n, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := G)
  obtain ⟨b, χ, hb⟩ := exists_characterBasis (ρ.restrict p.inclusion)
    (iSup_characterSpace_eq_top_of_isSplitTorus p.isSplitTorus _)
  let q := basisCoordinatePoint b
  refine ⟨n, ρ.conjugate q, fun j => rationalCharacters.equivCharacterLattice p.torus (χ j), ?_, ?_⟩
  · change Mono (ρ.hom.hom ≫ ((GeneralLinear.groupScheme (Fin n) R).innerIso q).hom.hom.hom)
    infer_instance
  intro L _ _ ξ x hx
  let A := CommAlgCat.of R (DualNumber L)
  have h := conjugate_basisCoordinatePoint_affineMatrix (ρ.restrict p.inclusion) b χ hb A ξ.val
  ext i j
  change ((↑(((ρ.restrict p.inclusion).conjugate q).affineMatrix A ξ.val) :
    Matrix _ _ (DualNumber L)) i j).snd = _
  rw [h, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with h'
  · exact (hx _).symm
  · rfl

/-- An eigenvalue on the diagonal satisfies the characteristic polynomial over the image. -/
private theorem integral_diagonal {B L : Type u} [CommRing B] [Field L] (φ : B →+* L)
    {n : ℕ} (U : Matrix (Fin n) (Fin n) B) (d : Fin n → L)
    (h : (U.map φ).charpoly = (Matrix.diagonal d).charpoly) (i : Fin n) :
    IsIntegral φ.range (d i) := by
  refine ⟨_, (U.map φ.rangeRestrict).charpoly_monic, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map]
  change Polynomial.eval (d i) (U.map φ).charpoly = 0
  rw [h, Matrix.charpoly_diagonal, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Project just the linear generators onto an intermediate algebra. The resulting
map agrees with the original on each generator already taking values in that algebra. -/
private theorem project_linear {L : Type u} [Field L] [Algebra k L]
    (x : S →ₐ[k] L) (E : Subalgebra k L) :
    ∃ y : S →ₐ[k] E, ∀ χ : characterLattice p.torus, x (toralLinear k χ) ∈ E →
      E.val (y (toralLinear k χ)) = x (toralLinear k χ) := by
  obtain ⟨P, hP⟩ := E.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ => Subtype.ext))
  refine ⟨SymmetricAlgebra.lift (P.comp (x.toLinearMap.comp (SymmetricAlgebra.ι k _))), ?_⟩
  intro χ hχ
  rw [toralLinear, SymmetricAlgebra.lift_ι_apply]
  exact congrArg E.val (LinearMap.congr_fun hP ⟨_, hχ⟩)

private def integralValues {B L : Type u} [CommRing B] [Field L] [Algebra k B] [Algebra k L]
    (e : B →ₐ[k] L) : Subalgebra k L where
  carrier := {a | IsIntegral e.toRingHom.range a}
  add_mem' := fun ha hb => IsIntegral.add ha hb
  mul_mem' := fun ha hb => IsIntegral.mul ha hb
  algebraMap_mem' := fun c => @isIntegral_algebraMap e.toRingHom.range L _ _ _
    ⟨algebraMap k L c, algebraMap k B c, e.commutes c⟩

private theorem evaluate_tangent {L : Type u} [Field L] [Algebra k L] {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (v : Additive (lieKernel G L)) :
    (ρ.tangentMatrix (Lie.functionAlgebra G) (Lie.universalVector G).toMul).map
      (Lie.evaluation G L v).toRingHom = ρ.tangentMatrix L v.toMul := by
  have h := congrArg (fun w : Additive (lieKernel G L) => ρ.tangentMatrix L w.toMul)
    (Lie.lieKernelMapLinear_universalVector G L v)
  exact (ρ.tangentMatrix_naturality (Lie.evaluation G L v)
    (Lie.universalVector G).toMul).symm.trans h

/-- All functions of a toral vector are integral over the ring of values of polynomial
functions on the ambient Lie algebra at any conjugate of that vector. -/
theorem integral {L : Type u} [Field L] [Algebra k L] (g : Lie.AffinePoints G L)
    {ξ : lieKernel T L} {x : S →ₐ[k] L} (hx : IsToralTangent ξ x) (f : S) :
    IsIntegral (Lie.evaluation G L (adjoint G L g (toralVector p ξ))).toRingHom.range (x f) := by
  obtain ⟨n, ρ, χ, hρ, hdiag⟩ := diagonal_representation p
  let v := adjoint G L g (toralVector p ξ)
  let e := Lie.evaluation G L v
  let U := ρ.tangentMatrix (Lie.functionAlgebra G) (Lie.universalVector G).toMul
  have hc : (U.map e.toRingHom).charpoly =
      (Matrix.diagonal (fun j => x (toralLinear k (χ j)))).charpoly := by
    have he : U.map e.toRingHom = ρ.tangentMatrix L v.toMul := evaluate_tangent ρ v
    rw [he]
    change (ρ.tangentMatrix L (lieKernelConjugation G g (toralVector p ξ).toMul)).charpoly = _
    rw [ρ.tangentMatrix_conjugation, Matrix.coe_units_inv, Matrix.charpoly_units_conj,
      hdiag L ξ x hx]
  let E := integralValues e
  obtain ⟨y, hy⟩ := project_linear p x E
  obtain ⟨t, ht, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ζ, hζ⟩ := (t L).surjective (E.val.comp y)
  have hz : IsToralTangent ζ (E.val.comp y) := hζ ▸ ht L ζ
  have heq : ζ = ξ := by
    apply lieKernelTarget_injective p.inclusion L p.isMaximalTorus.2.1.mono_overHom
    apply ρ.tangentMatrix_injective hρ L
    change ρ.tangentMatrix L (toralVector p ζ).toMul = ρ.tangentMatrix L (toralVector p ξ).toMul
    rw [hdiag L ζ _ hz, hdiag L ξ x hx]
    exact congrArg Matrix.diagonal (funext fun j => hy _ (integral_diagonal _ _ _ hc j))
  subst ζ
  rw [← hz.unique hx]
  exact (y f).property

end Langlands.Ngo.Chevalley
