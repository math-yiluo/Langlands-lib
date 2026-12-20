import Langlands.Endoscopy.Weighted.FinitePinnedChart
import Langlands.Endoscopy.Weighted.PinnedModel
import Langlands.Endoscopy.Weighted.CentralizerModel
import Langlands.LocalField.FiniteExtensionModuleTopology

/-! # Jordan factors for a twisted hyperspecial Levi model -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel SemidirectProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
  Langlands.AlgebraicGeometry.PointTopology

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
attribute [local instance] twistedLeviTopology
variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m}

namespace PinnedField

variable (P : PinnedField T)

/-- The overgroup for the choice of finite unramified field. -/
abbrev Overgroup := rationalPoints (baseChanged F P.E G) ⋊[chartAction P.E T.pinning.θ]
  Subgroup.zpowers T.pinning.θ

/-- The product of the affine point topology over the finite extension and
  the discrete topology on the component group. -/
@[instance_reducible] def topology : TopologicalSpace P.Overgroup :=
  letI : TopologicalSpace P.E := moduleTopology F P.E
  letI : IsAffine (baseChanged F P.E G).X.left := isAffine_of_isAffineHom (baseChanged F P.E G).X.hom
  letI : TopologicalSpace (rationalPoints (baseChanged F P.E G)) :=
    rationalPointTopology P.E (baseChanged F P.E G).X
  letI : TopologicalSpace (Subgroup.zpowers T.pinning.θ) := ⊥
  SemidirectProduct.productTopology (chartAction P.E T.pinning.θ)

/-- Ordinary points act in the identity component of the chart. -/
abbrev incl : rationalPoints G →* P.Overgroup := chartInclusion P.E G (chartAction P.E T.pinning.θ)

/-- The chosen chart sends the twisted point with rational coordinate `x` to
  `(x t⁻¹, θ)` after extending scalars. -/
abbrev chart : X → P.Overgroup :=
  twistedChart P.E G (chartAction P.E T.pinning.θ) B U.origin P.t (chartGenerator T.pinning.θ)

end PinnedField

/-- Rational decomposition, conjugation, restriction to the Levi, and the
  fixed subgroup attached to a prime-to-`p` point of the twisted Levi unit. -/
structure IsLeviDecomposition (T : TwistedLeviModel B U m) {H : Type w} [Group H]
    [TopologicalSpace H] (i : rationalPoints G →* H) (j : X → H) : Prop where
  topological : IsTopologicalGroup H
  separated : T2Space H
  realization : TwistedRealization B i j
  exists_factors : ∀ δ, IsCompactElement (j δ) → ∃ ξ g, IsTwistedJordan (residueChar F) B j δ ξ g
  factors : ∀ δ ξ g, IsTwistedJordan (residueChar F) B j δ ξ g →
    (∀ ξ' g', IsTwistedJordan (residueChar F) B j δ ξ' g' → ξ = ξ' ∧ g = g') ∧
    (∀ x, IsTwistedJordan (residueChar F) B j (B.conj x δ) (B.conj x ξ) (x⁻¹ * g * x)) ∧
    (∀ x, x ∈ B.centralizer δ ↔ x ∈ B.centralizer ξ ∧ Commute x g) ∧
    ((B.chart U.origin).symm δ ∈ (rationalPoints.map m).range →
      g ∈ (rationalPoints.map m).range ∧ (B.chart U.origin).symm ξ ∈ (rationalPoints.map m).range)
  unit : ∀ δ, U.test B δ ≠ 0 → IsCompactElement (j δ) ∧
    ∀ ξ g, IsTwistedJordan (residueChar F) B j δ ξ g → g ∈ U.K ∧ U.test B ξ ≠ 0
  action : ∀ ξ, let α := chartAutomorphism B U.origin (Aut.of T.δ) ξ
                (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) ∧
                (U.test B ξ ≠ 0 → ∃ f : T.ambient.Hom T.ambient α.asIso.hom, IsIso f.hom)
  centralizer : ∀ ξ, U.test B ξ ≠ 0 → (B.chart U.origin).symm ξ ∈ (rationalPoints.map m).range →
    (∃ n : ℕ, 0 < n ∧ (residueChar F).Coprime n ∧ j ξ ^ n = 1) →
    ∃ Q : CentralizerPoint T i j, Q.point = ξ

/-- Every field of definition of the correction yields the decomposition
  for the actual twisted hyperspecial Levi model under the order bounds. -/
def PinnedDecompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) (b : ℕ), ChartOrderBound T b → ∀ P : PinnedField T,
      letI := P.topology
      IsLeviDecomposition T P.incl P.chart

end Langlands.Endoscopy.Weighted
