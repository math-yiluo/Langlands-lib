import Langlands.Stabilization.Ordinary.Local.IndividualGermExpansion
import Langlands.Stabilization.Local.Weighted.TransferFibres

/-! # Expansion of the stable integral by subtraction and Levi projection -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M}
  {S : StableInputs t L} {P : StabilityDomain} {Q : StableGermDomain} {H : Type} [Fintype H]

/-- Project the nonidentity terms together with the identity column.
The diagonal contribution at the original Levi is displayed separately. -/
def StableProperGermFibres (Z : LocalSystemB X) (m : H → StableGermTerm P Q S D)
    (C : ∀ l, ComparisonInputsB t (m l).levi.upper)
    (k : ∀ l, Dist M.tests →ₗ[ℂ] Dist (m l).levi.Y.tests)
    (R : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests) : Prop :=
  ∃ (V : H → Type) (_ : ∀ l, Fintype (V l)) (π : LeviProjection H (Option S.E.K) V),
    (π.ambientElliptic none ∧ π.ambientIndex none = 1 ∧
      ∀ l, π.leviElliptic l (π.project l none)) ∧
    (∀ j, π.ambientElliptic (some j) ∧
      π.ambientIndex (some j) = matrixCenterIndex (S.E.entry j).datum) ∧
    (∀ l v, π.leviElliptic l v → π.leviIndex l v ≠ 0) ∧
    ∀ᶠ δ in D.near (stableEquisingularSupport L S.levi),
      ∃ Y : Option S.E.K → H → Dist X.tests,
        (∀ l, Y none l = (m l).rows.integral Z ((m l).g δ)) ∧
        (∀ j, (S.E.entry j).transfer.dualMap (R j δ) =
          (S.E.entry j).transfer.dualMap ((S.lower Z j).exists_extend.choose (D.ordinary δ)) +
          ∑ l, if π.leviElliptic l (π.project l (some j)) then Y (some j) l else 0) ∧
        ∀ l, ∃ u : V l → Dist (m l).levi.Y.tests,
          (∀ v, π.leviElliptic l v → u v ∈ sourceGeom (m l).levi.Y ∧
            π.fiber Y l v = (C l).E.integral ((C l).variant Z) (u v)) ∧
          π.lower 1 l u = k l δ

end

/-- MW II.2.4–5, using comparison only at strictly larger Levis.
The assertion concerns the expansion before stability of the top term. -/
def StableGermExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (S : StableInputs t L) (Z : LocalSystemB X) (A : SystemDomain)
    (P : StabilityDomain) (Q : StableGermDomain) (H : Type) [Fintype H]
    (m : H → StableGermTerm P Q S D) (C : ∀ l, ComparisonInputsB t (m l).levi.upper)
    (k : ∀ l, Dist M.tests →ₗ[ℂ] Dist (m l).levi.Y.tests)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (R h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests),
    LocalInductionHypotheses A.assertion t L →
    (∀ l, A (C l) ∧ (C l).inner = (m l).rows) →
    let N := stableEquisingularSupport L S.levi
    let I := (S.invariant Z).integral
    let J := ∑ l, ((m l).rows.invariant Z).integral.comp (k l)
    let T := ∑ l, ((m l).rows.integral Z).comp (m l).g
    let s := stableWeighted (fun j => (S.E.entry j).entry) g h
    D.Expansion U (equisingularSupport L) I J g →
    TargetGermCharts U S.E.entry (D.near N) (fun j => (S.lower Z j).exists_extend.choose) R h →
    StableProperGermFibres Z m C k R →
    D.Expansion U N (S.integral Z) T s ∧
    ∀ s', D.Expansion U N (S.integral Z) T s' → s' =ᶠ[D.near N] s

end Langlands.Stabilization.Ordinary.Local
