import Langlands.Ngo.Local.CameralNormalization
import Langlands.LocalField.TameLaurent

/-! # Splitting the generic cameral algebra over the monodromy field -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent

universe u v z

/-- Extend the branch on the integral closure to a point of the generic cover. -/
def genericBranch {R F C : Type u} [CommRing R] [Field F] [Algebra R F] [CommRing C]
    [Algebra R C] [Module.Finite R C] {L : Type v} [Field L] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] (r : algebra R F C →ₐ[R] integralClosure R L) :
    F ⊗[R] C →ₐ[F] L :=
  Algebra.TensorProduct.lift (Algebra.ofId F L)
    ((integralClosure R L).val.comp (r.comp (pullback R F C))) (fun _ _ => Commute.all _ _)

/-- Restriction of inertia to the finite Galois field cut out by monodromy. -/
abbrev branchGalois {K : Type u} [Field K] {W : Type v} [Group W] (π : Inertia K →* W)
    [IsGalois (LaurentSeries K) (monodromyField π)] :
    Inertia K →* Gal(monodromyField π/LaurentSeries K) :=
  AlgEquiv.restrictNormalHom (monodromyField π)

/-- The monodromy field of a free cameral lift is a tame splitting field, and the
branch evaluation gives the full orbit with the prescribed Galois action. -/
def CameralSplittingStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {ι : Type v} [Finite ι]
    {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (x : toralAlgebra K X →ₐ[K] GeometricClosure K)
      (h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x),
    let π := cameralMonodromy P x h
    ∃ _ : FiniteDimensional (LaurentSeries K) (monodromyField π),
    ∃ _ : IsGalois (LaurentSeries K) (monodromyField π),
      Function.Surjective (branchGalois π) ∧
      (∃ (c : Coordinates K (monodromyField π)) (ζ : Kˣ) (g : Inertia K),
        IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) (monodromyField π)) ∧
          IsGenerator c ζ (branchGalois π g)) ∧
      ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K) [Module.Finite (PowerSeries K) (cameralAlgebra a)]
        (r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers π), IsCameralBranch a x h r →
        Function.Injective (generic (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)) →
        let y := genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r
        let ρ := genericAction (LaurentSeries K) (cameralAction a)
        (∀ z, (r z : monodromyField π) = y z) ∧
        Function.Injective (fun w => y.comp (ρ w)) ∧
        ∀ i z, branchGalois π i (y z) = y (ρ (π i) z)

end Langlands.Ngo.Local
