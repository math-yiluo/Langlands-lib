import Langlands.Geometry.FormalGroup.CartierTransposePairing
import Langlands.Geometry.FormalGroup.FiniteDieudonneProjection
import Langlands.Geometry.FormalGroup.DieudonneCovectorReconstructionCotangent

/-! # A perfect pairing compatible with bidual evaluation -/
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
local notation "Q[" T "]" => transposePairing p k h T
local notation "L[" T "]" => finiteModule p k T
private abbrev projection (T : PG) : M[T] →ₗ[W] M[T] := (L[T]).vProjection
local notation "P[" T "]" => projection p k T

private def joined (T : PG) : M[T.dual] →ₗ[W] D[T] :=
  (E[T]).toLinearMap.comp (LinearMap.id - P[T.dual]) + (Q[T]).comp P[T.dual]

local notation "J[" T "]" => joined p k h T

private theorem joined_eq (T : PG) (y : M[T.dual]) :
    J[T] y = E[T] (y - P[T.dual] y) + Q[T] (P[T.dual] y) := rfl

private theorem joined_V (T : PG) (y : M[T.dual]) :
    J[T] (V[T.dual] y) = dualV p k F[T] (J[T] y) := by
  have hp : P[T.dual] (V[T.dual] y) = V[T.dual] (P[T.dual] y) :=
    FiniteDieudonneModule.vProjection_V (M := L[T.dual]) y
  rw [joined_eq, joined_eq, hp, ← map_sub, seriesPairing_V, transposePairing_V, map_add]

private theorem joined_injective (T : PG) : Function.Injective (J[T]) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have hs : Function.Semiconj (J[T]) V[T.dual] (dualV p k F[T]) := joined_V p k h T
  have hp : Function.Semiconj (P[T.dual]) V[T.dual] V[T.dual] :=
    FiniteDieudonneModule.vProjection_V (M := L[T.dual])
  obtain ⟨n,hn⟩ := (L[T.dual]).sub_vProjection_nil y
  let z := (V[T.dual])^[n] y
  have hz : P[T.dual] z = z := by
    have he (m : ℕ) : (V[T.dual])^[m] (y-P[T.dual] y) =
        (V[T.dual])^[m] y - (V[T.dual])^[m] (P[T.dual] y) := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sub]
    exact (hp.iterate_right n y).trans (sub_eq_zero.mp ((he n).symm.trans hn)).symm
  have hj : J[T] z = 0 := (hs.iterate_right n y).trans (by
    rw [hy, Function.iterate_fixed (map_zero (dualV p k F[T]))])
  rw [joined_eq, hz, sub_self, map_zero, zero_add] at hj
  have hzero : z = 0 := (injective_iff_map_eq_zero _).mp (transposePairing_injective p k h T) z hj
  have hnil : P[T.dual] y = 0 := (L[T.dual]).vProjection_of_nil y ⟨n,hzero⟩
  rw [joined_eq, hnil, sub_zero, map_zero, add_zero] at hy
  exact (E[T]).injective (hy.trans (map_zero (E[T])).symm)

private theorem joined_bijective (T : PG) : Function.Bijective (J[T]) := by
  obtain ⟨_,hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (finiteLength_of_finitePTorsion_groupScheme p k T.dual)
  have hi := joined_injective p k h T
  have hs := IsArtinian.surjective_of_injective_endomorphism ((E[T]).symm.toLinearMap.comp (J[T]))
    ((E[T]).symm.injective.comp hi)
  refine ⟨hi,fun u => ?_⟩
  obtain ⟨y,hy⟩ := hs ((E[T]).symm u)
  exact ⟨y,(E[T]).symm.injective hy⟩

/-- Use the series pairing on Verschiebung torsion and the transpose
on the stable image of Verschiebung in the first variable. -/
def coherentPairing (T : PG) : M[T.dual] ≃ₗ[W] D[T] :=
  LinearEquiv.ofBijective (J[T]) (joined_bijective p k h T)

local notation "H[" T "]" => coherentPairing p k h T

theorem coherentPairing_V (T : PG) (y : M[T.dual]) :
    H[T] (V[T.dual] y) = dualV p k F[T] (H[T] y) := joined_V p k h T y

theorem coherentPairing_F (T : PG) (y : M[T.dual]) :
    H[T] (F[T.dual] y) = dualF p k V[T] (H[T] y) := by
  have hp : P[T.dual] (F[T.dual] y) = F[T.dual] (P[T.dual] y) :=
    FiniteDieudonneModule.vProjection_F (M := L[T.dual]) y
  change J[T] (F[T.dual] y) = dualF p k V[T] (J[T] y)
  rw [joined_eq, joined_eq, hp, ← map_sub, seriesPairing_F, transposePairing_F, map_add]

theorem coherentPairing_natural (T U : PG) (f : T.G ⟶ U.G) (y : M[T.dual]) :
    H[U] (pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f) y) =
      (H[T] y).comp (pullbackCovector p k f) := by
  let g := pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f)
  have hp : P[U.dual] (g y) = g (P[T.dual] y) :=
    FiniteDieudonneModule.vProjection_natural (M := L[T.dual]) (N := L[U.dual]) g.toAddMonoidHom
      (pullbackCovector_verschiebung p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f)) y
  change J[U] (g y) = (J[T] y).comp (pullbackCovector p k f)
  rw [joined_eq, joined_eq, hp, ← map_sub]
  dsimp only [g]
  rw [seriesPairing_natural p k h T U f, transposePairing_natural p k h T U f, LinearMap.add_comp]

private theorem projected_zero (T : PG) (y : M[T.dual]) (x : M[T]) :
    E[T] (P[T.dual] y) (P[T] x) = 0 := by
  obtain ⟨n,hn⟩ : ∃ n, (F[T])^[n] (P[T] x) = 0 := (L[T]).vProjection_nilF x
  obtain ⟨u,hu⟩ : ∃ u, (V[T.dual])^[n] u = P[T.dual] y := (L[T.dual]).vProjection_divisible y n
  rw [← hu]
  suffices ∀ (m : ℕ) (v : M[T]), (F[T])^[m] v = 0 → E[T] ((V[T.dual])^[m] u) v = 0 from
    this n _ hn
  intro m
  induction m with
  | zero => intro v hv; rw [Function.iterate_zero_apply] at hv; rw [hv,map_zero]
  | succ m ih =>
    intro v hv
    rw [Function.iterate_succ_apply',seriesPairing_V,dualV_apply,ih _ hv,map_zero]

private theorem torsion_symmetry (T : PG) (y : M[T.dual]) (z : M[T.dual.dual]) :
    E[T] (y-P[T.dual] y) (b[T] (z-P[T.dual.dual] z)) =
      E[T.dual] (z-P[T.dual.dual] z) (y-P[T.dual] y) := by
  obtain ⟨a,ha⟩ : ∃ a, (V[T.dual])^[a] (y-P[T.dual] y) = 0 := (L[T.dual]).sub_vProjection_nil y
  obtain ⟨c,hc⟩ : ∃ c, (V[T.dual.dual])^[c] (z-P[T.dual.dual] z) = 0 :=
    (L[T.dual.dual]).sub_vProjection_nil z
  apply seriesPairing_bidual p k h T _ _ (n := c+a)
  · rw [Function.iterate_add_apply, ha, Function.iterate_fixed (map_zero V[T.dual])]
  · rw [add_comm, Function.iterate_add_apply, hc, Function.iterate_fixed (map_zero V[T.dual.dual])]

/-- The pairing identifies Cartier bidual evaluation with module evaluation. -/
theorem coherentPairing_bidual (T : PG) (z : M[T.dual.dual]) (y : M[T.dual]) :
    H[T.dual] z y = H[T] y (b[T] z) := by
  have hp : b[T] (P[T.dual.dual] z) = P[T] (b[T] z) :=
    (FiniteDieudonneModule.vProjection_natural (M := L[T.dual.dual]) (N := L[T])
      (b[T]).toAddMonoidHom (primitiveBidual_V p k T) z).symm
  have he := torsion_symmetry p k h T y z
  rw [map_sub (b[T]),hp,map_sub,map_sub (E[T]),map_sub (E[T.dual]), LinearMap.sub_apply,
    LinearMap.sub_apply, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    projected_zero, projected_zero] at he
  change J[T.dual] z y = J[T] y (b[T] z)
  rw [joined_eq,joined_eq,LinearMap.add_apply,LinearMap.add_apply,
    transposePairing_bidual,transposePairing_apply,hp,map_sub,map_sub (E[T]),
    LinearMap.sub_apply,LinearMap.sub_apply]
  apply sub_eq_zero.mp
  rw [← sub_self (E[T] y (b[T] z) - E[T] (P[T.dual] y) (b[T] z) -
    (E[T] y (P[T] (b[T] z)) - 0))]
  conv_rhs => lhs; rw [he]
  abel

end Langlands.DieudonneCovectors.CartierDual
