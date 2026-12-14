import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePeriodic

/-! # Descent along a periodic Witt lattice -/

set_option autoImplicit false
open scoped Padic
open Langlands.DieudonneModule
namespace Langlands.Shimura.PEL.KottwitzPointCount

local notation "W" p:max k:max => WittVector p k
local notation "QW" p:max k:max => FractionRing (WittVector p k)

/-- Faithful commuting actions descend over the p-adic field whenever the
semilinear operator admits a periodic spanning lattice. -/
def VirtualWittDescentStatement (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] [IsAlgClosed k] {V : Type} [AddCommGroup V] [Module (W p k) V]
    [Module (QW p k) V] [IsScalarTower (W p k) (QW p k) V] [FiniteDimensional (QW p k) V]
    {C : Type} [Ring C] [Algebra ℚ_[p] C] (D : AddMonoid.End V)
    (L : Submodule (W p k) V) (r : ℕ) : Prop :=
  letI : Algebra ℚ_[p] (QW p k) := (padicToWittFraction p k).toAlgebra
  letI := Algebra.restrictScalars ℚ_[p] (QW p k) (Module.End (QW p k) V)
  letI := Module.compHom V (padicToWittFraction p k)
  ∀ F : C →ₐ[ℚ_[p]] Module.End (QW p k) V,
  0 < r → Function.Injective D → L.FG → Submodule.span (QW p k) (L : Set V) = ⊤ →
  D^[r] '' (L : Set V) = L →
  (∀ a x, D (a • x) = WittVector.FractionRing.frobenius p k a • D x) →
  Function.Injective F → (∀ c x, D (F c x) = F c (D x)) →
  ∃ S : Submodule ℚ_[p] V, (∀ x, x ∈ S ↔ D x = x) ∧ FiniteDimensional ℚ_[p] S ∧
    Module.finrank ℚ_[p] S = Module.finrank (QW p k) V ∧
      ∃ G : C →ₐ[ℚ_[p]] Module.End ℚ_[p] S, Function.Injective G ∧ ∀ c x, (G c x).val = F c x.val

end Langlands.Shimura.PEL.KottwitzPointCount
