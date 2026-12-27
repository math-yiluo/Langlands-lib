import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.Endoscopy.Weighted.TorusExponential
import Langlands.Endoscopy.LieKernel.Analysis

/-! # Root factors and continuous characters on a local torus -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie TransferFactor Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- A torus exponential kills each fixed continuous character locally and
admits the root comparison for a fixed system of continuous χ-data. -/
def ToralFactorsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
    [LocallyOfFiniteType T.toGrp.X.hom], IsTorus T.toGrp →
    (∀ ψ : rationalPoints T.toGrp →* ℂˣ, Continuous ψ →
      ∀ᶠ X in 𝓝 (0 : Space T.toGrp), ∀ t, IsLieExponential T.toGrp X t → ψ t = 1) ∧
    ∀ (K : Type) [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
      [IsSepClosure F K], Continuous (algebraMap F K) →
      let pts := fun t => pointValues F K T (rationalCoeffEquiv F T.toGrp t)
      let act := characterLattice.galoisRepresentation F K T
      (∀ X t, IsLieExponential T.toGrp X t ↔ ∀ α,
        HasSum (fun n : ℕ => torusDifferential K T α X ^ n / (n.factorial : K))
          (rootValue (pts t) α)) ∧
      ∀ (R : Finset (splitCharacters F K T)) (χ : splitCharacters F K T → Kˣ → ℂˣ),
        IsChiDatum act R χ → IsContinuousChiDatum act R χ →
        ∀ᶠ X in 𝓝 (0 : Space T.toGrp), ∀ t, IsLieExponential T.toGrp X t →
          ∀ a, IsADatum act R a → (∀ α ∈ R, (a α : K) = torusDifferential K T α X) →
            (∀ α ∈ R, ‖rootValue (pts t) α - 1‖ = ‖torusDifferential K T α X‖) ∧
            ∀ RH, deltaII act R RH a χ (pts t) = 1

end Langlands.Endoscopy.Tempered
