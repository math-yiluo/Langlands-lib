import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockDouble
import Langlands.GroupScheme.Rational.RootHeisenbergChartLie

/-! # The specified comparisons on the unramified Moy–Prasad root blocks -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace ValuedUnitaryHeisenbergCoordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B : MaximalUnramified.BuildingData F H} {a : B.IndivisibleRoot}
  (Q : ValuedUnitaryHeisenbergCoordinates B a.1)

/-- Weight coordinates for the quotient and the doubled root group in the unitary chart. -/
def IsMoyPrasadChart : Prop :=
  Q.coords.IsDoubleRootCentral ∧ Q.IsChart ∧
    IsWeightVectorCoordinates Q.pairing.action (a.1 : characterLattice B.S) Q.e ∧
    IsWeightVectorCoordinates (subgroupAction B.i (2 • (a.1 : characterLattice B.S)) Q.j₂ Q.hj₂)
      (2 • (a.1 : characterLattice B.S)) Q.e'

/-- The tangent value of the Appendix C coordinate `(u, v - λ u σ(u))`, transported into
the Lie algebra of the ambient group. Here `λ` is a trace-one element of maximal valuation. -/
def moyPrasadLieValue (hQ : Q.IsMoyPrasadChart)
    (p : SU3Root.rationalParameters Q.coords.base Q.coords.extension) :
    GenericLie (fixedFieldIntegers F) H :=
  let z := Q.normalForm.lieOf Q.he Q.he'
      (Q.normalForm.isBilinearVectorPairing_cocycle B.isMaximalSplitTorus.1.1
        (mem_relativeRoots.mp a.1.2).1 hQ.2.2.1 hQ.2.2.2)
      (fixedFieldIntegers F) (Q.chartData.A p.first)
      (Q.chartData.B (p.second - Q.coords.normalizedValuation_isRamified.traceOneMax * p.first *
        SU3Root.conjugation Q.coords.base Q.coords.extension p.first))
  Additive.ofMul (Lie.targetMap Q.jU (inertiaFixedField F) (Additive.toMul z))

end ValuedUnitaryHeisenbergCoordinates

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- The root-space part of the unramified depth lattice for an indivisible root. -/
abbrev moyPrasadRootBlockLie (a : B.IndivisibleRoot) (t : ℝ≥0) :
    Submodule O (GenericLie O H) :=
  B.moyPrasadDepthLie hT x t ⊓ B.rootLieSpace a.1

/-- A comparison on the root block of `a`, with values in the quotient of its
parts of the ambient Lie lattices. -/
abbrev MoyPrasadRootHom (a : B.IndivisibleRoot) (r s : ℝ≥0) :=
  MoyPrasadHom (B.rootBlockSubgroup x r a.1)
    (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup
    (B.moyPrasadRootBlockLie hT x a s).toAddSubgroup

/-- Smooth root-block models to which Proposition A.5.19 applies at levels `n` and `2n`.
The starting depths are real, as in KP Appendix C. -/
structure MoyPrasadRootCongruenceData (a : B.IndivisibleRoot) (r s : ℝ≥0)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] (j : U ⟶ H) where
  n : ℕ+
  upper_bound : (s : ℝ) ≤ (r : ℝ) + (n : ℕ)
  source : IntegralModel O K U
  denominator : IntegralModel O K U
  source_smooth : source.IsSmooth
  denominator_smooth : denominator.IsSmooth
  source_points : (source.integralPoints.map (rationalPoints.map j) : Set (rationalPoints H)) =
    B.apartment.filtrationBlock x (fun _ => (r : ℝ) - (n : ℕ)) a.1
  denominator_points :
    (denominator.integralPoints.map (rationalPoints.map j) : Set (rationalPoints H)) =
      B.apartment.filtrationBlock x (fun _ => (s : ℝ) - (n : ℕ)) a.1
  source_congruence :
    (source.congruenceSubgroupAt n).map (rationalPoints.map j) = B.rootBlockSubgroup x r a.1
  denominator_congruence :
    (denominator.congruenceSubgroupAt n).map (rationalPoints.map j) = B.rootBlockSubgroup x s a.1
  lattice_bound : source.lieLatticeAt (n + n) ≤ denominator.lieLatticeAt n

/-- The projected comparison of the two models of the root group. -/
def MoyPrasadRootCongruenceData.hom {a : B.IndivisibleRoot} {r s : ℝ≥0}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j) :
    MoyPrasadHom (D.source.congruenceSubgroupAt D.n)
      (D.source.lieLatticeAt D.n).toAddSubgroup (D.denominator.lieLatticeAt D.n).toAddSubgroup :=
  IntegralModel.truncatedCongruenceLieHom D.source_smooth
    (by change (D.n : ℕ) ≤ ((D.n + D.n : ℕ+) : ℕ)
        rw [PNat.add_coe]
        exact Nat.le_add_right _ _)
    (by rw [PNat.add_coe, two_mul]) D.lattice_bound

/-- The specified root map agrees with all admissible congruence models and, for a
multipliable root, has the corrected unitary-coordinate formula. -/
def IsMoyPrasadRootHom (a : B.IndivisibleRoot) {r s : ℝ≥0}
    (φ : B.MoyPrasadRootHom hT x a r s) : Prop :=
  (∀ (U : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom U.X.hom] (j : U ⟶ H),
    (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j →
    ∀ D : B.MoyPrasadRootCongruenceData x a r s j,
      (D.source.lieLatticeAt D.n).map (GenericLie.map O j) = B.moyPrasadRootBlockLie hT x a r ∧
      (D.denominator.lieLatticeAt D.n).map (GenericLie.map O j) =
        B.moyPrasadRootBlockLie hT x a s ∧
      MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
        (D.hom B x) φ) ∧
  (2 • (a.1 : characterLattice B.S) ∈ relativeRoots B.i →
    ∀ (Q : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ : Q.IsMoyPrasadChart)
      (p : SU3Root.rationalParameters Q.coords.base Q.coords.extension)
      (g : B.rootBlockSubgroup x r a.1),
      (g : rationalPoints H) = rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) →
      ∃ X : B.moyPrasadRootBlockLie hT x a r,
        (X : GenericLie O H) = Q.moyPrasadLieValue hQ p ∧
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X))

end MaximalUnramified.BuildingData

/-- Existence and uniqueness of the specified comparison on every indivisible root block. -/
def UnramifiedMoyPrasadRootComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0), 0 < r → r ≤ s → s ≤ 2 * r →
    ∀ a : B.IndivisibleRoot,
    ∃ φ : B.MoyPrasadRootHom hT x a r s,
      B.IsMoyPrasadRootHom hT x a φ ∧ Function.Surjective φ ∧
      φ.ker = (B.rootBlockSubgroup x s a.1).subgroupOf (B.rootBlockSubgroup x r a.1) ∧
      ∀ ψ : B.MoyPrasadRootHom hT x a r s, B.IsMoyPrasadRootHom hT x a ψ → ψ = φ

end Langlands.Geometry.Building
