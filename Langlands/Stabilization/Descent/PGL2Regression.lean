import Langlands.Stabilization.Descent.PGL2Scalar
import Langlands.Stabilization.Descent.PGL2Tamagawa
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Component factors on the nonzero projective involution germ -/

noncomputable section
namespace Langlands.Stabilization.Descent

open MeasureTheory Filter Matrix Coefficient
open scoped Topology

namespace PGL2Involution

abbrev L := AlgebraicClosure ℚ

/-- Galois-fixed geometric components in the explicit field coordinates. -/
abbrev FixedCosets := {c : Components L // ∀ g : full L, QuotientGroup.mk g = c →
  ∀ σ : Γ, g.val * (ProjGenLinGroup.map σ.toRingEquiv.toRingHom g.val)⁻¹ ∈ torus L}

abbrev Signs := {c : ℚˣ // IsConj (M ℚ) (lift ℚ c)}

/-- Character actions on the dual centres of G, T, the scalar group and the
commutant upstairs. The scalar and GL₂ actions coincide. -/
structure Centres where
  a : Representation ℤ Γ (ZMod 2)
  t : Representation ℤ Γ ℤ
  c : Representation ℤ Γ ℤ
  u : Representation ℤ Γ (ℤ × ℤ)
  ha : AmbientCharacters a
  ht : TorusCharacters t
  hc : c = Representation.trivial ℤ Γ ℤ
  hu : InducedCharacters u
  oa : IsOpen (a.ker : Set Γ)
  ot : IsOpen (t.ker : Set Γ)
  oc : IsOpen (c.ker : Set Γ)
  ou : IsOpen (u.ker : Set Γ)

/-- Height lattice covolume in the scalar coordinate for exponent `d`. -/
def heightVolume (d : ℝ) : ℝ := volume.real (Set.Ioc (0 : ℝ) d⁻¹)

variable (C : Centres)

def tauG : ℝ := tauOne C.a C.oa
def tauT : ℝ := tauOne C.t C.ot
def volScalar : ℝ := (tauOne C.c C.oc : ℝ) / heightVolume 1
def volGL : ℝ := (tauOne C.c C.oc : ℝ) / heightVolume 2
def volUpstairs : ℝ := (tauOne C.u C.ou : ℝ) / heightVolume 2

/-- All coordinates strongly regular and in the torus chart. -/
def punctured (S : Finset Primes) : Filter (Chart S) :=
  𝓝[{t : Chart S | (t.1 ≠ 0 ∧ t.1 ^ 2 + 1 ≠ 0) ∧
    ∀ p, t.2 p ≠ 0 ∧ (t.2 p) ^ 2 + 1 ≠ 0}] 0

variable {S : Finset Primes} (h : PGL2GermStatement) (m : ProductMeasures S)

def atIdentity : ℝ := limUnder (punctured S) (regular h m)

/-- VI.2.3(7) with the torus coefficient of VI.2.2. -/
def rationalValue : ℝ := (Nat.card (Components ℚ) : ℝ)⁻¹ * (tauT C * orbital h m)

/-- VII.1.11 after evaluating the lifted torus coefficient. -/
def viaFibre : ℝ := (volScalar C)⁻¹ * (volUpstairs C * fibreIntegral h m)

/-- Common part of the two stable expressions in neutral quotient coordinates. -/
def common : ℝ := tauG C * (tauT C)⁻¹ * (tauT C * atIdentity h m)

def page789 : ℝ := Nat.card FixedCosets * common C h m

def page828 : ℝ := (volScalar C)⁻¹ * (Nat.card Signs : ℝ)⁻¹ *
  volGL C * (volUpstairs C)⁻¹ * (volUpstairs C * unfolded h m)

def page830 : ℝ := (Nat.card FixedCosets : ℝ)⁻¹ * common C h m

end PGL2Involution

open PGL2Involution

/-- Independent evaluations before interpreting the formulas in a coefficient system. -/
def PGL2RegressionStatement : Prop :=
  PGL2InvolutionStatement → PGL2TamagawaStatement → PGL2ProductStatement →
  PGL2ScalarStatement →
  Nat.card (Components ℚ) = 2 ∧ Nat.card FixedCosets = 2 ∧ Nat.card Signs = 2 ∧
  (∀ c : ℝˣ, (GeneralLinearGroup.scalar (Fin 2) c).det = c ^ 2 ∧
    Real.log |c.val ^ 2| = 2 * Real.log |c.val|) ∧
  (∀ d : ℝ, 0 < d →
    (∀ x : ℝ, d * x ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ x ∈ AddSubgroup.zmultiples d⁻¹) ∧
    IsAddFundamentalDomain (AddSubgroup.zmultiples d⁻¹) (Set.Ioc 0 d⁻¹) volume ∧
    heightVolume d = d⁻¹) ∧
  Nonempty Centres ∧
  ∀ (C : Centres) (h : PGL2GermStatement) (S : Finset Primes),
    (⟨2, Nat.prime_two⟩ : Primes) ∈ S →
    tauG C = 2 ∧ tauT C = 2 ∧ volScalar C = 1 ∧ volGL C = 2 ∧ volUpstairs C = 2 ∧
    (punctured S).NeBot ∧ Nonempty (ProductMeasures S) ∧
    ∀ m : ProductMeasures S,
      0 < orbital h m ∧ atIdentity h m = orbital h m ∧
      rationalValue C h m = orbital h m ∧ viaFibre C h m = orbital h m ∧
      common C h m = 2 * orbital h m ∧ page789 C h m = 4 * orbital h m ∧
      page828 C h m = orbital h m ∧ page830 C h m = orbital h m ∧
      page789 C h m ≠ rationalValue C h m ∧
      ∀ b : ℝ, b * common C h m = rationalValue C h m ↔ b = (2 : ℝ)⁻¹

end Langlands.Stabilization.Descent
