import Langlands.Ngo.Local.DiscArc
import Langlands.Ngo.Local.LieDefect

/-! # Extension of constants on a geometric disc -/

universe u v w
namespace Langlands.Ngo.Local

/-- The cameral conductor and the Lie defect dimension are unchanged by
extension between algebraically closed coefficient fields. -/
def DiscDefectExtensionStatement : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [IsAlgClosed L]
    {ι : Type v} [Finite ι] {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K)
      (a' : toralInvariants L P →ₐ[L] PowerSeries L),
      a (rootDiscriminant K P) ≠ 0 →
      (∀ f, a' (invariantScalarMap K L P f) = PowerSeries.map (algebraMap K L) (a f)) →
      ∀ [Module.Finite (PowerSeries K) (cameralAlgebra a)],
      ∃ _ : Module.Finite (PowerSeries L) (cameralAlgebra a'),
      discriminantOrder a' = discriminantOrder a ∧
      lieDefectDimension a' = lieDefectDimension a ∧
      ∀ (x : toralAlgebra K X →ₐ[K] GeometricClosure K), IsCameralLift a x →
        ∀ (hx : HasFreeOrbit (LaurentSeries K) (toralAction K P) x)
          (y : toralAlgebra L X →ₐ[L] GeometricClosure L), IsCameralLift a' y →
          ∀ hy : HasFreeOrbit (LaurentSeries L) (toralAction L P) y,
            cameralConductor P y hy = cameralConductor P x hx

end Langlands.Ngo.Local
