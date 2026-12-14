import Langlands.Geometry.FormalGroup.CartierSeriesPairing
import Langlands.Geometry.FormalGroup.CartierSchemeBidual
import Langlands.Geometry.FormalGroup.FiniteDieudonnePoints

/-! # Transposition through the scheme bidual evaluation -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual WittCovector
attribute [local instance] coordinateCharP
variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "F[" T "]" => DieudonneCovectors.frobenius p k A[T]
local notation "V[" T "]" => DieudonneCovectors.verschiebung p k A[T]
local notation "FV[" T "]" => DieudonneCovectors.frobenius_verschiebung p k A[T]
local notation "VF[" T "]" => DieudonneCovectors.verschiebung_frobenius p k A[T]
local notation "M[" T "]" => ofGroupScheme p k (FinitePGroupScheme.G T)
local notation "D[" T "]" => (M[T] →ₗ[WittVector p k] EventuallyZero p k k)

variable (h : PrimitiveAffinePointReconstructionStatement p k)
variable [IsAlgClosed k]
local notation "E[" T "]" => seriesPairing p k h T
local notation "b[" T "]" => primitiveBidual p k T
local notation "W" => WittVector p k

private theorem flip_injective (T : PG) : Function.Injective (E[T]).toLinearMap.flip := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply FiniteDieudonneModule.dual_separates (finiteLength_of_finitePTorsion_groupScheme p k T)
  intro u
  obtain ⟨y,rfl⟩ := (E[T]).surjective u
  exact DFunLike.congr_fun hx y

include h in
theorem primitiveBidual_surjective (T : PG) : Function.Surjective (b[T]) := by
  obtain ⟨_,hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (finiteLength_of_finitePTorsion_groupScheme p k T)
  let g := (E[T.dual]).symm.toLinearMap.comp (E[T]).toLinearMap.flip
  have hg : Function.Injective g := (E[T.dual]).symm.injective.comp (flip_injective p k h T)
  have hs := IsArtinian.surjective_of_injective_endomorphism ((b[T]).comp g)
    ((primitiveBidual_injective p k T).comp hg)
  intro x
  obtain ⟨y,hy⟩ := hs x
  exact ⟨g y,hy⟩

private def invBidual (T : PG) : M[T] ≃ₗ[W] M[T.dual.dual] :=
  (LinearEquiv.ofBijective (b[T])
    ⟨primitiveBidual_injective p k T,primitiveBidual_surjective p k h T⟩).symm

/-- The transpose of the comparison pairing on the Cartier dual, using
inverse biduality on the primal argument. -/
def transposePairing (T : PG) : M[T.dual] →ₗ[W] D[T] :=
  ((E[T.dual]).toLinearMap.comp (invBidual p k h T).toLinearMap).flip

local notation "Q[" T "]" => transposePairing p k h T

theorem transposePairing_apply (T : PG) (y : M[T.dual]) (z : M[T.dual.dual]) :
    Q[T] y (b[T] z) = E[T.dual] z y := by
  change E[T.dual] (invBidual p k h T (b[T] z)) y = _
  rw [show invBidual p k h T (b[T] z) = z from (invBidual p k h T).apply_symm_apply z]

theorem transposePairing_injective (T : PG) : Function.Injective (Q[T]) := by
  intro y y' he
  apply flip_injective p k h T.dual
  apply LinearMap.ext
  intro z
  change E[T.dual] z y = E[T.dual] z y'
  rw [← transposePairing_apply, ← transposePairing_apply, he]

theorem transposePairing_F (T : PG) (y : M[T.dual]) :
    Q[T] (F[T.dual] y) = dualF p k V[T] (Q[T] y) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := primitiveBidual_surjective p k h T x
  rw [dualF_apply, ← primitiveBidual_V, transposePairing_apply, transposePairing_apply,
    seriesPairing_V,dualV_apply, ← fieldFrobenius_apply, LinearEquiv.apply_symm_apply]

theorem transposePairing_V (T : PG) (y : M[T.dual]) :
    Q[T] (V[T.dual] y) = dualV p k F[T] (Q[T] y) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := primitiveBidual_surjective p k h T x
  rw [dualV_apply, ← primitiveBidual_F, transposePairing_apply, transposePairing_apply,
    seriesPairing_F,dualF_apply, ← fieldFrobenius_apply, LinearEquiv.symm_apply_apply]

local notation "d[" T "," U "," f "]" => pullbackCovector p k (G := FinitePGroupScheme.G T)
  (H := FinitePGroupScheme.G U) f
local notation "s[" T "," U "," f "]" => schemeDualMap (G := FinitePGroupScheme.G T)
  (H := FinitePGroupScheme.G U) f

omit [IsAlgClosed k] in
theorem primitiveBidual_natural (T U : PG) (f : T.G ⟶ U.G) (z : M[U.dual.dual]) :
    d[T,U,f] (b[U] z) = b[T] (d[T.dual.dual,U.dual.dual,s[U.dual,T.dual,s[T,U,f]]] z) := by
  have he := congrArg (pullbackCovector p k (G := T.G) (H := U.dual.dual.G))
    (schemeEvaluation_natural T U f)
  rw [pullbackCovector_comp, pullbackCovector_comp, pullback_schemeEvaluation,
    pullback_schemeEvaluation] at he
  exact DFunLike.congr_fun he.symm z

theorem transposePairing_natural (T U : PG) (f : T.G ⟶ U.G) (y : M[T.dual]) :
    Q[U] (d[U.dual,T.dual,s[T,U,f]] y) = (Q[T] y).comp (d[T,U,f]) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := primitiveBidual_surjective p k h U x
  rw [LinearMap.comp_apply, primitiveBidual_natural, transposePairing_apply,
    transposePairing_apply, seriesPairing_natural p k h U.dual T.dual (schemeDualMap f)]
  rfl

theorem transposePairing_bidual (T : PG) (y : M[T.dual]) (z : M[T.dual.dual]) :
    Q[T.dual] z y = E[T] y (b[T] z) := by
  let f := schemeEvaluation T
  let g := s[T,T.dual.dual,f]
  let w := d[T.dual.dual.dual,T.dual,g] y
  have ht := congrArg (pullbackCovector p k (G := T.dual.G) (H := T.dual.G))
    (schemeEvaluation_triangle T)
  rw [pullbackCovector_comp, pullback_schemeEvaluation, pullbackCovector_id] at ht
  have he : b[T.dual] w = y := DFunLike.congr_fun ht y
  have hn := DFunLike.congr_fun (seriesPairing_natural p k h T T.dual.dual f y) z
  rw [LinearMap.comp_apply, show f = schemeEvaluation T from rfl, pullback_schemeEvaluation] at hn
  exact (congrArg (Q[T.dual] z) he.symm).trans ((transposePairing_apply p k h T.dual z w).trans hn)

end Langlands.DieudonneCovectors.CartierDual
