import Langlands.Geometry.FormalGroup.PrimitiveExpansionComparison
import Langlands.Geometry.FormalGroup.PrimitiveBaseChangeMap
import Langlands.Geometry.FormalGroup.PrimitivePerfectBaseChangeStatement

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Langlands.DieudonneCovectors
open GroupScheme.HomScheme GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates
open GroupScheme.BorelFieldExtension FiniteDieudonneRealization
attribute [local instance] coordinateCharP
variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
local notation "W" => WittVector p k
local notation "PG" => FinitePGroupScheme p k
local instance comparisonAlgebra : Algebra W (WittVector p K) :=
  (WittVector.map (algebraMap k K)).toAlgebra

private theorem primitives_killed (T : PG) :
    ∃ n : ℕ, ∀ x : ofGroupScheme p k T.G, p ^ n • x = 0 := by
  obtain ⟨n,hn⟩ := T.killed
  have he := congrArg (pullbackHom p k (G := T.G) (H := T.G)) hn
  rw [map_nsmul, map_zero, pullbackHom_apply, pullbackCovector_id] at he
  exact ⟨n, fun x => DFunLike.congr_fun he x⟩

private theorem comparison_bijective (T : PG)
    (f : WittVector p K ⊗[W] ↥(ofGroupScheme p k T.G) →ₗ[WittVector p K]
      ↥(ofGroupScheme p K (T.baseChange K).G))
    (hf : ∀ (x : ofGroupScheme p k T.G) (j : ℕ),
      (f (1 ⊗ₜ[W] x)).val.coeff j = primitiveCoordinateEquiv p k K T (1 ⊗ₜ[k] x.val.coeff j)) :
    Function.Bijective f := by
  let : Module.Finite k (hopfAlgebra T.G.toGrp) := hopfAlgebra_finite T.G.toGrp
  let : Coalgebra.IsCocomm k (hopfAlgebra T.G.toGrp) := affineCoordinates_isCocomm T.G
  obtain ⟨n,hn⟩ := primitives_killed p k T
  exact primitiveExpansion_bijective p k K (hopfAlgebra T.G.toGrp)
    (hopfAlgebra (T.baseChange K).G.toGrp) (primitiveCoordinateEquiv p k K T) f hf n hn


/-- Extension of primitive Witt covectors on the actual pullback group. -/
def primitiveBaseChangeEquiv (T : PG) :
    (WittVector p K ⊗[W] ↥(ofGroupScheme p k T.G)) ≃ₗ[WittVector p K]
      ↥(ofGroupScheme p K (T.baseChange K).G) :=
  LinearEquiv.ofBijective (primitiveBaseChangeMap p k K T)
    (comparison_bijective p k K T _ (primitiveBaseChangeMap_one_tmul_coeff p k K T))

theorem primitiveBaseChangeEquiv_one_tmul_coeff (T : PG) (x : ofGroupScheme p k T.G) (j : ℕ) :
    (primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] x)).val.coeff j =
      primitiveCoordinateEquiv p k K T (1 ⊗ₜ[k] x.val.coeff j) :=
  primitiveBaseChangeMap_one_tmul_coeff p k K T x j

theorem primitiveBaseChangeEquiv_one_tmul_appTop (T : PG) (x : ofGroupScheme p k T.G) (j : ℕ) :
    (primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] x)).val.coeff j =
      coordEquiv (T.baseChange K).G.toGrp
        ((pullback.fst T.G.X.hom (specBase k K)).appTop ((coordEquiv T.G.toGrp).symm (x.val.coeff j))) := by
  rw [primitiveBaseChangeEquiv_one_tmul_coeff, primitiveCoordinateEquiv_one_tmul]

theorem primitiveBaseChangeEquiv_frobenius (T : PG) (x : ofGroupScheme p k T.G) :
    primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] frobenius p k (hopfAlgebra T.G.toGrp) x) =
      frobenius p K (hopfAlgebra (T.baseChange K).G.toGrp)
        (primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] x)) := by
  apply Subtype.ext
  apply WittCovector.Full.ext
  intro j
  change _ = (primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] x)).val.coeff j ^ p
  rw [primitiveBaseChangeEquiv_one_tmul_coeff, primitiveBaseChangeEquiv_one_tmul_coeff,
    ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

theorem primitiveBaseChangeEquiv_verschiebung (T : PG) (x : ofGroupScheme p k T.G) :
    primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] verschiebung p k (hopfAlgebra T.G.toGrp) x) =
      verschiebung p K (hopfAlgebra (T.baseChange K).G.toGrp)
        (primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] x)) := by
  apply Subtype.ext
  apply WittCovector.Full.ext
  intro j
  change _ = (primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] x)).val.coeff (j + 1)
  rw [primitiveBaseChangeEquiv_one_tmul_coeff, primitiveBaseChangeEquiv_one_tmul_coeff]
  rfl

theorem primitiveBaseChangeEquiv_naturality (T U : PG) (f : T.G ⟶ U.G) (x : ofGroupScheme p k U.G) :
    primitiveBaseChangeEquiv p k K T (1 ⊗ₜ[W] pullbackCovector p k f x) =
      pullbackCovector p K (G := (T.baseChange K).G) (H := (U.baseChange K).G)
        ((CommGroupScheme.baseChange (specBase k K)).map f)
        (primitiveBaseChangeEquiv p k K U (1 ⊗ₜ[W] x)) := by
  apply Subtype.ext
  apply WittCovector.Full.ext
  intro j
  rw [primitiveBaseChangeEquiv_one_tmul_coeff]
  simp only [pullbackCovector, map_val, WittCovector.Full.map_coeff,
    primitiveBaseChangeEquiv_one_tmul_coeff]
  exact (primitiveCoordinateEquiv_naturality p k K T U f (x.val.coeff j)).symm

theorem primitivePerfectBaseChange : PrimitivePerfectBaseChangeStatement p k K :=
  ⟨primitiveBaseChangeEquiv p k K, fun T x =>
    ⟨primitiveBaseChangeEquiv_frobenius p k K T x,
      primitiveBaseChangeEquiv_verschiebung p k K T x⟩,
    primitiveBaseChangeEquiv_naturality p k K⟩

end Langlands.DieudonneCovectors
