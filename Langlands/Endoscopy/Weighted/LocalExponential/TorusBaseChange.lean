import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues
import Langlands.Endoscopy.Weighted.LocalExponential.TorusWeights
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension

/-! # Characteristic roots over a splitting field of a torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LocalExp

open GroupScheme GroupScheme.Lie GroupScheme.MatrixRepresentation

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {E : Type*} [Field E] [Algebra K E]
  {T : CommGroupScheme (Spec (CommRingCat.of K))} {n : ℕ}

local notation "T_L" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap K L)) T

set_option backward.isDefEq.respectTransparency false

private theorem map_twice (A : Matrix (Fin n) (Fin n) K) (f : L →ₐ[K] E) :
    (A.map (algebraMap K L)).map f.toRingHom = A.map (algebraMap K E) := by
  ext i j
  exact f.commutes _

set_option maxHeartbeats 800000 in
theorem root_tangentExtension (hT : IsSplitTorus (T_L).toGrp) (ρ : MatrixRepresentation T.toGrp (Fin n))
    (X : lieKernel T.toGrp K) (f : L →ₐ[K] E) (z : E)
    (hz : ((ρ.tangentMatrix K X).map (algebraMap K E)).charpoly.IsRoot z) :
    ∃ χ : characterLattice T_L, z = f (tangentValue (T := T_L) (tangentExtension K L T X) χ) := by
  let := hT.isAffineHom
  refine root_tangentMatrix hT (ρ.baseChange (algebraBaseMap K L))
    (tangentExtension K L T X) f.toRingHom z ?_
  rw [tangentMatrix_baseChange, tangentExtension, MulEquiv.apply_symm_apply,
    tangentMatrix_naturality]
  change (((ρ.tangentMatrix K X).map (algebraMap K L)).map f.toRingHom).charpoly.IsRoot z
  rwa [map_twice]

set_option maxHeartbeats 800000 in
theorem root_pointExtension (hT : IsSplitTorus (T_L).toGrp) (ρ : MatrixRepresentation T.toGrp (Fin n))
    (t : rationalPoints T.toGrp) (f : L →ₐ[K] E) (z : E)
    (hz : ((ρ.rationalMatrix t).val.map (algebraMap K E)).charpoly.IsRoot z) :
    ∃ χ : characterLattice T_L, z = f ((pointValue (T := T_L)
      (rationalBaseChangePoint K L T (rationalAffinePoint t)) χ).toMul : L) := by
  let := hT.isAffineHom
  refine root_affineMatrix hT (ρ.baseChange (algebraBaseMap K L))
    (rationalBaseChangePoint K L T (rationalAffinePoint t)) f.toRingHom z ?_
  erw [ρ.affineMatrix_baseChange (K := L) L, affineBaseChangeEquiv_rationalBaseChangePoint, affineMap_apply,
    affineMatrix_naturality]
  change ((((ρ.affineMatrix (CommAlgCat.of K K) (rationalAffinePoint t)).val.map (algebraMap K L)).map
    f.toRingHom)).charpoly.IsRoot z
  rwa [map_twice, ← rationalMatrix_eq_affineMatrix]

end Langlands.Endoscopy.Weighted.LocalExp
