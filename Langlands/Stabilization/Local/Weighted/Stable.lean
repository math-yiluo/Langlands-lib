import Langlands.Stabilization.Local.Weighted.LocalRows

/-! # Effective central parameters and the stable weighted integral -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Data Endoscopy.Parameter Weil.Local.SepClosed

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

abbrev WeilAt (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] :=
  localWeilGroup F (AlgebraicClosure F)

/-- The full Weil and twist fixed center, including disconnected components. -/
def parameterCenter {W : Type} [Group W] (D : TwistedMatrixLGroup W) :
    Subgroup (ComplexGL D.n) :=
  Coefficient.fixedG D ⊓ Subgroup.centralizer {D.twist}

/-- A common faithful matrix realization of the standard Levi L-group
in the ambient one. The coordinates on the matrices may differ. -/
structure DualLeviPlacement {W : Type} [Group W] (D G : TwistedMatrixLGroup W) where
  identify : ComplexGL D.n ≃* ComplexGL G.n
  group : ∀ x ∈ D.group, (identify x.1, x.2) ∈ G.group
  twist : identify D.twist = G.twist
  centers : parameterCenter G ≤ (parameterCenter D).map identify.toMonoidHom

/-- Matching and transfer for the given ambient endoscopic datum. -/
structure MatchedTarget (X : SourceSpace F) {G : TwistedMatrixLGroup (WeilAt F)}
    {a : WeilAt F → ComplexGL G.n} (d : EndoscopicDatum G a) where
  Y : StableSpace F
  pair : LocalMatching X Y
  transfer : X.tests.Q →ₗ[ℂ] Y.tests.Q
  matchesTests : pair.rows.IsTransfer transfer

/-- Representatives of the elliptic part of the central quotient in
II.1.12. In II.1.10 the unit coset must also be removed. -/
structure CentralParameters (X : SourceSpace F) (D : TwistedMatrixLGroup (WeilAt F))
    (b : WeilAt F → ComplexGL D.n) (ζ : ComplexGL D.n) (omitUnit : Bool) where
  G : TwistedMatrixLGroup (WeilAt F)
  placement : DualLeviPlacement D G
  central : IsCocycle G.toMatrixLGroup (placement.identify ∘ b)
  attached : parameterCenter D → EndoscopicDatum G (placement.identify ∘ b)
  parameter : ∀ z, (attached z).s = placement.identify (ζ * z.val)
  K : Type
  [finite : Fintype K]
  rep : K → parameterCenter D
  elliptic : ∀ i, (attached (rep i)).IsElliptic
  nonzero : ∀ i, matrixCenterIndex (attached (rep i)) ≠ 0
  nonidentity : omitUnit = true → ∀ i, placement.identify (rep i).val ∉ parameterCenter G
  covers : ∀ z, (attached z).IsElliptic →
    (omitUnit = true → placement.identify z.val ∉ parameterCenter G) →
    ∃! i, placement.identify (z.val * (rep i).val⁻¹) ∈ parameterCenter G
  target : ∀ i, MatchedTarget X (attached (rep i))

attribute [instance] CentralParameters.finite

variable {X M : SourceSpace F}

/-- The actual transfer and matrix datum at a chosen central parameter. -/
def CentralParameters.entry {D : TwistedMatrixLGroup (WeilAt F)}
    {b : WeilAt F → ComplexGL D.n} {ζ : ComplexGL D.n} {omitUnit : Bool}
    (E : CentralParameters X D b ζ omitUnit) (i : E.K) : LocalWeightedDatum X (WeilAt F) where
  dual := E.G
  cocycle := E.placement.identify ∘ b
  datum := E.attached (E.rep i)
  Y := (E.target i).Y
  pair := (E.target i).pair
  transfer := (E.target i).transfer
  matchesTests := (E.target i).matchesTests

/-- A dimension bound for a smaller quasi-split target on its underlying
group, before passing to an auxiliary extension. -/
structure SmallerTarget (Y : StableSpace F) (n : ℕ) where
  quasiSplit : IsQuasiSplit Y.H
  der : GroupScheme (Spec (CommRingCat.of F))
  incl : der ⟶ Y.H
  derived : IsDerivedSubgroup incl
  smaller : letI := derived.1.isAffineHom
            Lie.dimension der < n

/-- Nonidentity transfers and smaller stable integrals for II.1.10.
The invariant and smaller rows are both indexed by the same system. -/
structure StableInputs (t : LocalTriplet X) (L : SourceLevi X M) where
  inner : t.Inner
  ambient : StableSource X
  levi : StableSource M
  D : TwistedMatrixLGroup (WeilAt F)
  untwisted : D.twist = 1
  E : CentralParameters X D (fun _ => 1) 1 true
  smaller : ∀ i, SmallerTarget (E.target i).Y t.dimSC
  invariant : LocalSystemB X → InvariantInputs L
  lower : LocalSystemB X → ∀ i,
    stableSourceGeom M levi →ₗ[ℂ] Dist (E.target i).Y.tests

/-- MW II.1.10(8). Only the restriction to stable geometric inputs is used. -/
def StableInputs.integral {t : LocalTriplet X} {L : SourceLevi X M}
    (S : StableInputs t L) (B : LocalSystemB X) : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  stableWeighted (fun i => (S.E.entry i).entry) (S.invariant B).integral
    (fun i => (S.lower B i).exists_extend.choose)

end Langlands.Stabilization.Local.Weighted
