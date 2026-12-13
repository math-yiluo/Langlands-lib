import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement
import Langlands.Geometry.FormalGroup.DieudonneCovectorGroupScheme

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
namespace Langlands.DieudonneCovectors
open GroupScheme.HomScheme GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates
open FiniteDieudonneRealization
attribute [local instance] coordinateCharP
variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "PG" => FinitePGroupScheme p k

def PrimitivePerfectBaseChangeStatement (K : Type u) [Field K] [CharP K p]
    [PerfectRing K p] [Algebra k K] : Prop :=
  letI : Algebra W (WittVector p K) := (WittVector.map (algebraMap k K)).toAlgebra
  ∃ e : ∀ T : PG, (WittVector p K ⊗[W] ↥(ofGroupScheme p k T.G)) ≃ₗ[WittVector p K]
      ↥(ofGroupScheme p K (T.baseChange K).G),
    (∀ (T : PG) (x : ofGroupScheme p k T.G),
      e T (1 ⊗ₜ[W] (frobenius p k (hopfAlgebra T.G.toGrp) x)) =
        frobenius p K (hopfAlgebra (T.baseChange K).G.toGrp) (e T (1 ⊗ₜ[W] x)) ∧
      e T (1 ⊗ₜ[W] (verschiebung p k (hopfAlgebra T.G.toGrp) x)) =
        verschiebung p K (hopfAlgebra (T.baseChange K).G.toGrp) (e T (1 ⊗ₜ[W] x))) ∧
    ∀ (T U : PG) (f : T.G ⟶ U.G) (x : ofGroupScheme p k U.G),
      e T (1 ⊗ₜ[W] pullbackCovector p k f x) =
        pullbackCovector p K (G := (T.baseChange K).G) (H := (U.baseChange K).G)
          ((CommGroupScheme.baseChange (specBase k K)).map f)
          (e U (1 ⊗ₜ[W] x))
end Langlands.DieudonneCovectors
end
