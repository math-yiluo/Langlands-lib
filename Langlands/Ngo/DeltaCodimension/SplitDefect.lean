import Langlands.Ngo.DeltaCodimension.GeneratorExtension
import Langlands.Ngo.Local.CameralArc
import Langlands.AlgebraicGeometry.AffineArc
import Langlands.Algebra.RootValuation.Coefficients

/-! # The numerical local defect in split invariant coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

open scoped Langlands.Ngo.Local
open AffineJet RootValuation

variable {K Ω : Type*} [Field K] [Field Ω]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y}

/-- Arc of the split quotient in the given invariant coordinates. -/
def invariantArc (G : ToralGenerators Ω P) (a : Fin (Module.finrank ℤ X) → PowerSeries Ω) :
    toralInvariants Ω P →ₐ[Ω] PowerSeries Ω :=
  (MvPolynomial.aeval a).comp G.equiv.symm.toAlgHom

/-- Generic regularity and the local discriminant-conductor identity, witnessed
by a geometric lift in the free toral fibre. -/
def HasSplitDefect [Finite ι] (φ : K →+* Ω) (F : ToralGenerators K P)
    (a : Fin (Module.finrank ℤ X) → PowerSeries Ω) (i : ℕ) : Prop :=
  ∃ G : ToralGenerators Ω P, CompatibleGenerators φ F G ∧
    invariantArc G a (rootDiscriminant Ω P) ≠ 0 ∧
    ∃ x : toralAlgebra Ω X →ₐ[Ω] Local.GeometricClosure Ω,
      Local.IsCameralLift (invariantArc G a) x ∧
      ∃ h : Local.HasFreeOrbit (LaurentSeries Ω) (toralAction Ω P) x,
        2 * i + Local.cameralConductor P x h = Local.discriminantOrder (invariantArc G a)

/-- The extra local codimension at one level uniform in the defect bound. -/
def LocalBoundStatement : Prop :=
  ∀ (K Ω : Type*) [Field K] [IsAlgClosed K] [Field Ω] [IsAlgClosed Ω] (φ : K →+* Ω)
    (ι : Type*) [Finite ι] (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (F : ToralGenerators K P) (a : Fin (Module.finrank ℤ X) → PowerSeries Ω)
      (d i : ℕ), HasSplitDefect φ F a i → 0 < i → i ≤ d →
      ↑(i + 1) ≤ Order.coheight (point φ (truncate (uniformLevel (Module.finrank ℤ X) d) a))

end Langlands.Ngo.DeltaCodimension
