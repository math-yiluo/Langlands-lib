import Langlands.Endoscopy.CoTempered.StarInducingField
import Langlands.Endoscopy.CoTempered.StarCentralField
import Langlands.Endoscopy.CoTempered.SegmentFormula

/-! # Ordinary parameters and the source of the scalar calculation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne NonabelianSystem.DeligneHenniart
open Langlands.VirtualRepresentation.Weil
universe u g r i o t v k l

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} {Λ : Type l}
    {S : StandardModules.{g,r,l} Λ}

/-- Common supercuspidal labels and segment parameters on the chosen field. -/
structure StarSegmentData (P : StarPlace.{u,t} V) (S : StandardModules.{g,r,l} Λ) where
  weil : ∀ b : Λ, weilSubgroup P.F P.E →* ComplexGL (S.deg b)
  simple : ∀ b, (matrixObject (weil b)).IsIrreducible
  continuous : ∀ b, (matrixObject (weil b)).IsContinuous
  segment : ∀ s : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size s)
  coord : SegmentCoordinates S P.lift weil segment

/-- Langlands classification data of an inducing occurrence before constructing
its ordinary parameter or selecting an ambient summand. -/
structure StarStandardRow (M : StarFieldModels P B) (E : StarSegmentData P S)
    {x : Key K} (p : B.Presentation x) (j : Fin p.t) (d : (B.packet p.residual).Occ) where
  ρ : Λ
  marked : matrixConstituents (E.weil ρ) =
    matrixConstituents (wdWeil (artinNorm P.F P.E) (M.first (p.gl j)))
  m : HalfMultisegment Λ
  y : Key K
  same : p.residual.G.SameFamily y.G
  temp : y.G.Tempered y.ψ
  c : (B.packet y).Occ
  standard : S.IsStandardModule ((B.packet p.residual).label d) m ((B.packet y).label c)
  degree : y.G.degree + 2 * (m.map S.size).sum = p.residual.G.degree
  central : Odd (B.C.arthurDim (p.gl j)) → Nonempty (StarCentralModel M S ρ x (p.gl j) y c)

/-- Construct the inducing and ordinary parameters of the scalar calculation
at the prescribed residual occurrence, retaining the segment realization. -/
def StarSourceFieldStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B) (_ : PacketCoordinates B) (C : BlockParameters B P.lift),
    C.rep = M.rep → (K = none ↔ P.lift = none) → (P.lift = none → P.E = baseExtension P.F) →
    ∀ (ψF : AdditiveCharacter P.F (baseExtension P.F)) (μ : HaarMeasure P.F P.E),
      CommonClosureSpectral.IsSelfDual P.F P.E
        (traceCharacter P.F (baseExtension P.F) P.E bot_le ψF) μ →
      ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} (E : StarSegmentData P S)
        {x : Key K} (p : B.Presentation x), B.Presents x → x.G.CoTempered x.ψ → p.t = 1 →
      ∀ (j : Fin p.t) (d : (B.packet p.residual).Occ) (X : StarStandardRow M E p j d),
      ∃ (A : StarInducing.{u,g,r,i,o,t,v,k} p) (Q : StarSource A S d),
        A.j = j ∧ A.F.place A.base = P ∧ A.F.a = 1 ∧ HEq A.F.ψF ψF ∧ HEq A.F.μ μ ∧
        Q.ρ = X.ρ ∧ Q.m₀ = X.m ∧ Q.key = X.y ∧ HEq Q.occ X.c ∧
        HEq Q.weil E.weil ∧ HEq Q.segment E.segment

end Langlands.Endoscopy.CoTempered
