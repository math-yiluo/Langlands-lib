import Langlands.Endoscopy.TwistedTransferFactor.GeometricDatum
import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRoots

/-! # Restricted roots of the connected twisted centralizer in the relative terms

The diagram itself is independent of `TransferFactor.Toral.IsTorusCorrespondence`.
`Diagram.Realizes`, `Terms` and `GeometricTermsStatement` use a geometric datum with this
correspondence, and the root comparison uses its dual chart.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer
open TransferFactor hiding rootArgument

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  {N : NormData α θ} {E : Auxiliary θ φ}

local notation "Fb" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "cb" => CommGroupScheme.baseChange (toAlgebraicClosure F)

namespace GeometricDatum

variable (M : GeometricDatum N E)

/-- Representatives of the match and the restriction to the neutral twisted centralizer.
The conjugator in the square is the one in the source matching equation. -/
structure Diagram (N : NormData α θ) (E : Auxiliary θ φ) (p : N.Pairs E) where
  t : rationalPoints N.chart.P.torus.toGrp
  x : rationalPoints ((bc).obj G)
  y : rationalPoints ((bc).obj H)
  source : (rationalTwist ((bc).mapIso α)).conj x (N.chart.sourceT t * N.chart.e) =
    baseChangeBasePoint (toAlgebraicClosure F) G p.val.2
  target : (rationalTwist ((bc).mapIso θ)).conj y
    (N.chart.targetT (N.chart.ξPoints t) * N.chart.e') =
    baseChangeBasePoint (toAlgebraicClosure F) H (E.project p.val.1.val)
  model : RegularModel α p.val.2
  T : CommGroupScheme (Spec (CommRingCat.of F))
  e : T.toGrp ≅ identityComponent model.Z
  j : (cb).obj T ⟶ N.chart.P.torus
  square : (bc).map (e.hom ≫ identityComponentι model.Z ≫ model.i) ≫ (((bc).obj G).innerIso x).hom =
    CommGroupScheme.groupHom j ≫ N.chart.P.inclusion
  roots : RestrictedRoots F
  fieldIso : roots.K ≃ₐ[F] Fb
  lattice : splitCharacters F Fb T ≃+ roots.X
  action : ∀ σ r, lattice (characterLattice.galoisRepresentation F Fb T σ r) =
    roots.ρ ((fieldIso.trans σ).trans fieldIso.symm) (lattice r)

namespace Diagram

variable {p : N.Pairs E} (A : Diagram N E p)

/-- The actual restriction of an absolute root to the connected centralizer torus. -/
def restrict (i : N.chart.P.rootIndex) : A.roots.X :=
  A.lattice (A.j ≫ N.chart.P.rootDatum.root i)

def Indivisible (r : A.roots.X) : Prop :=
  r ∈ Set.range A.restrict ∧ ¬ ∃ s ∈ Set.range A.restrict, s + s = r

/-- Evaluate in the coordinate field of the restricted roots. -/
def norm (t : rationalPoints N.chart.P.torus.toGrp) (i : N.chart.P.rootIndex) : A.roots.Kˣ :=
  Units.map A.fieldIso.symm.toAlgHom.toMonoidHom (rootNorm N.chart t i)

/-- Each flag and norm comes from the same absolute root as the character restriction. -/
structure Realizes (M : GeometricDatum N E) : Prop where
  roots : ∀ r, r ∈ A.roots.R ↔ A.Indivisible r
  doubled : ∀ r ∈ A.roots.R, A.roots.b r = true ↔ r + r ∈ Set.range A.restrict
  norm_eq : ∀ i, A.restrict i ∈ A.roots.R → A.roots.z (A.restrict i) = A.norm A.t i
  dual_eq : ∀ i, A.restrict i ∈ A.roots.R → A.roots.s (A.restrict i) = corootNorm N.chart M.chart.s i

/-- The geometric KS argument using the two torus coordinates and an absolute root. -/
def argument (t : rationalPoints N.chart.P.torus.toGrp) (s : DualPoints N.chart.P.torus)
    (i : N.chart.P.rootIndex) : A.roots.K :=
  rootArgument (A.roots.b (A.restrict i)) (corootNorm N.chart s i) (A.norm t i)
    (A.roots.a (A.restrict i))

end Diagram

/-- Root diagrams on matches, together with splitting terms and relative pairing cycles. -/
structure Terms where
  diagram : ∀ p : N.Pairs E, Diagram N E p
  realizes : ∀ p, (diagram p).Realizes M
  χ : ∀ p, (diagram p).roots.X → (diagram p).roots.Kˣ → ℂˣ
  chiDatum : ∀ p, IsChiDatum (diagram p).roots.ρ (diagram p).roots.R (χ p)
  splitting : N.Pairs E → SplittingTerm F
  cycles : N.Pairs E → N.Pairs E → PairingTerm F

variable {M}

/-- The root products are formed on the Galois orbits of the indivisible restrictions. -/
def Terms.relativeTerms (X : M.Terms) : RelativeTerms F (N.Pairs E) where
  splitting := X.splitting
  data := ⟨fun p => RestrictedRoots.product (D := (X.diagram p).roots) (X.chiDatum p), X.cycles⟩

end GeometricDatum

/-- Compute the second factor by choosing absolute roots over orbit representatives.
Changing the torus lift or conjugating the dual representative by the dual torus is allowed. -/
def GeometricTermsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
    {N : NormData α θ} {E : Auxiliary θ φ} (M : GeometricDatum N E) (X : M.Terms) (p : N.Pairs E),
    let A := X.diagram p
    let C := M.chart
    (∃ i : A.roots.Orbit → N.chart.P.rootIndex, ∀ O, A.restrict (i O) = A.roots.rep O) ∧
    ∀ i : A.roots.Orbit → N.chart.P.rootIndex, (∀ O, A.restrict (i O) = A.roots.rep O) →
    ∀ t, N.chart.ξPoints t = N.chart.ξPoints A.t →
    ∀ v s, C.jG v * (C.g * M.datum.s * C.g⁻¹) * (C.jG v)⁻¹ = C.jG s * M.L.twist →
      ∃ z : A.roots.Orbit → A.roots.Kˣ, (∀ O, (z O : A.roots.K) = A.argument t s (i O)) ∧
        X.relativeTerms.II p = ∏ O, X.χ p (A.roots.rep O) (z O)

end Langlands.Endoscopy.TwistedTransferFactor
