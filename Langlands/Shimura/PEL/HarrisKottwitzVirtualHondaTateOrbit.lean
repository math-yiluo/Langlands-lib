import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum

/-! # The unramified Frobenius orbit in the Witt fraction field -/

set_option autoImplicit false
open scoped Padic
open Langlands.DieudonneModule
namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal

/-- The two lists of embeddings agree up to permutation, so their products
on any commutative scalar extension agree. -/
def VirtualWittOrbitStatement {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k] : Prop :=
  let K := FractionRing (WittVector p k)
  letI : Algebra ℚ_[p] K := (padicToWittFraction p k).toAlgebra
  ∃ (ι : U.field.Carrier →ₐ[ℚ_[p]] K) (e : Equiv.Perm (Fin r)),
    ∀ (i : Fin r) x, (WittVector.FractionRing.frobenius p k)^[i.val] (ι x) =
      ι ((U.frobenius ^ (e i).val) x)


end Langlands.Shimura.PEL.KottwitzPointCount
