import Langlands.Endoscopy.TwistedTransferFactor.SourcePairing

/-! # The two simultaneous changes of the third term

The datum indexing `SourceData` in `OrbitChangeStatement` carries the
torus correspondence. The normalization test uses its pairing family, and
the kernel pairing in `OrbitChange` uses the torus structure of the induced kernel.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Principal SourceTorus CentralPairing

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An adjoint pair of maps into the complexes used for a relative third term. -/
structure ComponentMap (r : PairingTerm F) {U V D A : Type*} [CommGroup U] [CommGroup V]
    [CommGroup D] [CommGroup A] {X : TorusComplex (GaloisSide F) U V}
    {Y : TorusComplex (WeilSide F) D A} (P : X.Pairing Y) where
  geometric : X.Map r.X
  dual : r.Y.Map Y
  adjoint : TorusComplex.Natural geometric dual P r.pairing

variable [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  {N : NormData α θ} {E : Auxiliary θ φ} {p : rationalPoints G}

namespace GeometricDatum

variable (M : GeometricDatum N E)

/-- The group, pairing and dual representative at the initial source point. -/
structure SourceData (p : rationalPoints G) where
  B : SourceTorus α p
  Q : B.twisted.Pairing B.dualTwisted
  s : B.dualT
  b : WeilSide F → B.dualV
  compatible : B.Compatible M.aPrime s b
  regular : B.dualTwisted.regular b

variable {M} (A : M.SourceData p)

abbrev SourceData.invType := (GaloisSide F → A.B.Tsc) × A.B.V

/-- The pairing in the source law before applying either convention. -/
def SourceData.value (z : A.invType) : ℂˣ := A.Q.pair z (A.B.kappa A.s A.b)

/-- The abelian comparison is only needed to evaluate at a rational conjugator. -/
def SourceData.Normalized : Prop :=
  ∃ P, TorusComplex.Natural A.B.project A.B.pullback P A.Q ∧ A.B.Tested P M.pairing M.aPrime

/-- Comparison of the old and new pairing representatives with both variations.
The kernel restriction is specified by the component of the L-embedding on lifts. -/
structure SourceData.OrbitChange (d r : PairingTerm F) (c : rationalPoints E.C.toGrp)
    (z : A.invType) where
  kernelPair : (torusPointsComplex E.C).Pairing (torusDualComplex E.C E.induced.isTorus)
  base : ComponentMap r d.pairing
  source : ComponentMap r A.Q
  kernel : ComponentMap r kernelPair
  base_dual : ∃ t, base.dual.push r.dual = d.dual * d.Y.boundary t
  source_dual : ∃ t, source.dual.push r.dual = A.B.kappa A.s A.b * A.B.dualTwisted.boundary t
  kernel_dual : ∃ a : Cochain (AlgebraicClosure F) (WeilSide F)
      E.induced.isTorus.isConnectedReductive_of_fieldSplitting,
    M.zPair.Induces a ∧ ∃ t, kernel.dual.push r.dual =
    (a, (1 : PUnit.{1})) * (torusDualComplex E.C E.induced.isTorus).boundary t
  classical : ∀ t : rationalPoints E.C.toGrp,
    kernelPair.pair (1, barPoint t) (M.zPair.parameter, 1) =
      torus M.pairing E.induced.isTorus M.zPair.parameter t
  first : r.X.IsCycle (base.geometric.push d.geometric * source.geometric.push z)
  both : r.X.IsCycle (base.geometric.push d.geometric * source.geometric.push z *
    kernel.geometric.push (1, barPoint c))
  geometric : ∃ u, r.geometric = (base.geometric.push d.geometric * source.geometric.push z *
    kernel.geometric.push (1, barPoint c)) * r.X.boundary u

end GeometricDatum

/-- The change of the third term separates into the source pairing and the
auxiliary character. In the rational case it yields the full multiplier. -/
def OrbitChangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
    {N : NormData α θ} {E : Auxiliary θ φ} {M : GeometricDatum N E}
    {p : rationalPoints G} (A : M.SourceData p),
    (∀ q z z', A.B.IsInv q z → A.B.IsInv q z' → A.value z = A.value z') ∧
    (∀ q z, A.B.IsInv q z → ∀ (d r : PairingTerm F) c, Nonempty (A.OrbitChange d r c z) →
      r.pairing.pair r.geometric r.dual =
        d.pairing.pair d.geometric d.dual * A.value z * M.lambda .prime c) ∧
    (∀ n : Convention, ∀ c z, n.thirdMultiplier (A.value z * M.lambda .prime c) =
      (M.lambda n c)⁻¹ * n.thirdMultiplier (A.value z)) ∧
    (A.Normalized → ∀ h z, A.B.IsInv ((rationalTwist α).conj h p) z → ∀ n c,
      (M.lambda n c)⁻¹ * n.thirdMultiplier (A.value z) = M.multiplier n c h)

end Langlands.Endoscopy.TwistedTransferFactor
