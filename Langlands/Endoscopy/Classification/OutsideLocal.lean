import Langlands.Endoscopy.Classification.OutsideCharacter
import Langlands.Endoscopy.Classification.OutsideSymmetry
import Langlands.Endoscopy.Classification.LateOrbitalTransfer
import Langlands.Endoscopy.Classification.ResidualDescent

/-! # Local distributions at the additional finite places -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter PrincipalCuts PacketTable PacketTable.PositivePresentation MeasureTheory HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o b a

/-- Use the selected linear form on tests supported in the identity subgroup. -/
def LocalGroup.outside (L : LocalGroup.{g}) (U : OpenSubgroup L.X)
    (Z : Distribution L.X) : OutsidePlace.{g} := ⟨L, U, fun t => Z t.val⟩

/-- The normalized packet sum at the shifted origin, with the actual subgroup
index even when the residual group has degree zero. -/
def PacketTable.outsideOrigin {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Distribution (B.group x).X :=
  (B.pointIndex (B.P x).group : ℂ)⁻¹ • ∑ j : (B.packet x).Occ, (B.group x).theta ((B.packet x).label j)

namespace PacketTable.PositivePresentation
variable {W : Type u} [Group W] [TopologicalSpace W]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {T : B.GeneralLinear}
    {x : G.PlusParam} {p : PositivePresentation B ν x}
    (E : T.FieldCharts F) (P : p.PositiveParabolic T)
    [NonarchimedeanGroup (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.group p.residual)).X]
    [∀ k, SecondCountableTopology (T.group (p.gl k).dim).X]
    {dg : Measure (p.linearGroup T)} [dg.IsHaarMeasure]
    (C : P.P.Coordinates (dg.prod (connected (B.group p.residual)).haar))

/-- Take the normalized constant term, contract by the entire general linear
inducing character and extend the remaining test by zero before evaluation. -/
def descendedOrigin (ha : IsAdmissible (p.linearRep E)) :
    Distribution (connected (B.Y.group P.target)).X :=
  (B.outsideOrigin p.residual).comp ((SchwartzBruhat.extendZero (B.group p.residual).identity.isOpen).comp
    (C.descend (L := connected (B.Y.group P.target)) (H := connected (B.group p.residual))
      (Character.distribution dg (p.linearRep E) ha)))

end PacketTable.PositivePresentation

/-- Construct the three local sources with any nonzero common normalization
at the given place. The enlarged case also identifies every Levi expansion. -/
def OutsideLocalStatement : Prop :=
  LateOrbitalTransferStatement.{u,v,w,i,g,r,o,a} →
  (∀ (L : LocalGroup.{g}) (U : OpenSubgroup L.X) (π : L.Irr.{g,r}) (s : ℂ), s ≠ 0 →
    (L.outside U (s • L.theta π)).Source.{u,v,w,i,g,r,o,b,a}) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K),
    D.PrincipalCoverage x → D.PointECR1 x → D.PointECR2 x → D.OrbitalMatch x (B.P x).sArthur →
    ∀ (U : OpenSubgroup (B.group x).X) (s : ℂ), s ≠ 0 →
      ((B.group x).outside U (s • B.outsideOrigin x)).Source.{u,v,w,i,g,r,o,b,a}) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {T : B.GeneralLinear}
    {x : G.PlusParam} (p : PositivePresentation B ν x)
    {H : Type b} [AddCommGroup H] (q : H →+ (B.P p.residual).family.Full)
    (E : T.FieldCharts F) (P : p.PositiveParabolic T)
    [NonarchimedeanGroup (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.group p.residual)).X]
    [∀ k, SecondCountableTopology (T.group (p.gl k).dim).X]
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) {dg : Measure (p.linearGroup T)} [dg.IsHaarMeasure]
    (C : P.P.Coordinates (dg.prod (connected (B.group p.residual)).haar)),
    Generic.PresentsConnected (B.P p.residual) q → p.ExtensionRange E →
    D.PrincipalCoverage p.residual → D.PointECR1 p.residual → D.PointECR2 p.residual →
    D.OrbitalMatch p.residual (B.P p.residual).sArthur →
    let M := B.group p.residual
    let L := connected (B.Y.group P.target)
    ∀ (c : (connected M).X → (connected M).X) (σ : L.X ≃ₜ* L.X),
      p.ResidualSymmetry c → C.Symmetry (L := L) σ (fun y => (y.1,c y.2)) →
      ∃ ha : IsAdmissible (p.linearRep E),
        (∀ (R : B.InducingRow p.residual q) f z, LeviValue R E P D C ha f z →
          z = descendedOrigin E P C ha f.val) ∧
        ∀ (U : OpenSubgroup L.X) (s : ℂ), s ≠ 0 →
          (L.outside U (s • descendedOrigin E P C ha)).Source.{u,v,w,i,g,r,o,b,a}

end Langlands.Endoscopy.Classification
