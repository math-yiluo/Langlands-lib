import Langlands.Stabilization.Local.Weighted.Expansions.Rho
import Langlands.Stabilization.Local.Weighted.RationalCharacter

/-! # The logarithmic spaces and orbital coefficients for scaled roots -/

noncomputable section
open Filter Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s

variable (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I] (N : ℕ)

/-- One factor of the product, with the rational root written as `m / N`. -/
def rationalLog (m : I → ℤ) (t : Torus F I) : ℂ :=
  Real.log (rationalBase F (fun i => (m i : ℚ) / N) t)

/-- The space of logarithmic germs for a lattice class of scaled roots.
`S` and `J` are in numerator coordinates for the same positive denominator `N`. -/
def rationalU (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    Submodule ℂ (Germ (atOne F I) ℂ) :=
  Submodule.span ℂ {g | ∃ m : Fin n → I → ℤ, Permitted S m ∧ lattice m = J ∧
    g = germ F I (fun t => ∏ i, rationalLog F N (m i) t)}

/-- The sum over unordered bases with a specified lattice of numerators. -/
def rationalClassSum (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (b : Finset (I → ℤ) → ℝ) : Torus F I → ℂ :=
  ∑ D ∈ basesIn S n J, (b D : ℂ) • (fun t => ∏ m ∈ D, rationalLog F N m t)

/-- The scaled orbital coefficient on a semisimple fibre, defined by linear
extension of the class sum on each normalized orbital generator. -/
def rationalRhoJ {A : Tests.{u,v}} (p : Filter A.Index) {T : Type w}
    [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q) {ι : Type z}
    (B : Module.Basis ι ℂ (geometricAt A p)) (S : Finset (I → ℤ))
    (n : ℕ) (J : Submodule ℤ (I → ℤ)) (b : ι → Finset (I → ℤ) → ℝ)
    (hb : ∀ i, germ F I (rationalClassSum F N S n J (b i)) ∈ rationalU F N S n J) :
    (geometricAt A p) →ₗ[ℂ] rationalU F N S n J ⊗[ℂ] ((geometricAt A p) ⧸ orbitalAnn p r) :=
  B.constr ℂ fun i =>
    (⟨germ F I (rationalClassSum F N S n J (b i)), hb i⟩ : rationalU F N S n J) ⊗ₜ[ℂ]
      ((orbitalAnn p r).mkQ (B i))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.rationalU
#check Langlands.Stabilization.Local.Weighted.Expansions.rationalRhoJ
