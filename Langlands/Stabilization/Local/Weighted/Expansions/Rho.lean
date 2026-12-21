import Langlands.Stabilization.Local.Weighted.Expansions.Coefficient
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSum
import Langlands.Endoscopy.Weighted.OrbitalGerm
import Mathlib.LinearAlgebra.Basis.Defs

/-! # The orbital coefficient of a lattice class -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s

variable {A : Tests.{u,v}} (L : Filter A.Index)
  {T : Type w} [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)

/-- Pairing a test with an induced distribution by restriction of the test. -/
def orbitalTest : T →ₗ[ℂ] Module.Dual ℂ (geometricAt A L) :=
  (geometricAt A L).subtype.flip.comp r

/-- The kernel of induction on one semisimple fibre, with Haar measures fixed. -/
def orbitalAnn : Submodule ℂ (geometricAt A L) :=
  testAnnihilator (orbitalTest L r)

variable {ι : Type z} (B : Module.Basis ι ℂ (geometricAt A L))
  (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
  (b : ι → Finset (I → ℤ) → ℝ)
  (hb : ∀ i, germ F I (classSum F S n J (b i)) ∈ U F S n J)

/-- Linear extension of II.3.2(5) from the normalized orbital basis.
`b i` supplies the signed volume weights for the orbit `i`. -/
def rhoJ : (geometricAt A L) →ₗ[ℂ]
    U F S n J ⊗[ℂ] ((geometricAt A L) ⧸ orbitalAnn L r) :=
  B.constr ℂ fun i => (⟨germ F I (classSum F S n J (b i)), hb i⟩ : U F S n J) ⊗ₜ[ℂ]
    ((orbitalAnn L r).mkQ (B i))

/-- The coefficient with the sign of the inverse expansion in II.3.2(3). -/
def inverseRhoJ : (geometricAt A L) →ₗ[ℂ]
    U F S n J ⊗[ℂ] ((geometricAt A L) ⧸ orbitalAnn L r) :=
  ((-1 : ℂ) ^ n) • rhoJ L r B F S n J b hb

end Langlands.Stabilization.Local.Weighted.Expansions
