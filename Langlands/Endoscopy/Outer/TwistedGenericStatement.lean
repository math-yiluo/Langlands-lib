import Langlands.Endoscopy.Outer.RodierCoefficientStatement
import Langlands.Endoscopy.Outer.RodierRestrictionStatement
import Langlands.Endoscopy.Outer.PacketDetectionStatement
import Langlands.Endoscopy.Outer.EvenWhittakerStatement
import Langlands.Endoscopy.Outer.OddFactorsStatement
import Langlands.Endoscopy.Outer.CosetTraceStatement
import Langlands.Weil.Local.Assembly

/-! # Twisted generic tests for the odd determinant split of a tempered parameter -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Packet Tempered Whittaker
open Langlands.Weil.Local.SepClosed

universe u v w i g r o a

variable {F : Type g} [NontriviallyNormedField F] {p q : ℕ} {d : Fˣ}
  {L H K : LocalGroup.{g}} {W : Type u} [Group W] [TopologicalSpace W]

namespace Matrices
variable (M : Matrices p q d L H K)

def radical : Subgroup L.X :=
  (EvenOrthogonal.unipotent (p+q) d).comap M.src.toMonoidHom

def character (ψ : AddChar F ℂ) : M.radical →* ℂˣ :=
  (EvenOrthogonal.whittaker (p+q) d ψ).comp (M.src.toMonoidHom.subgroupComap _)

/-- No coefficient in the source expansion is specified. -/
def CompactApproximation (P : M.Descent) (ψ : AddChar F ℂ) : Prop :=
  ∃ R : RodierSequence L M.epsilon (BC .oddSO (p+q) F),
    R.Compatible P.D P.A.nil ∧
    IsOpen ((M.character ψ).ker : Set M.radical) ∧
    (∀ n, IsOpen ((R.η n).ker : Set (R.K n))) ∧
    Nonempty (RodierFiltration M.radical (M.character ψ) R.K R.η R.t) ∧
    ∀ π : LocalGroup.Irr.{g,r} L, L.Tempered π →
      AtMostOne M.radical (M.character ψ) (L.model π).representation →
      ∃ c, P.D.LocalExpansion P.A.nil π c

end Matrices

def symplecticGeneric {n : ℕ} (ι : H.X ≃* SplitBC.points .sp n F)
    (ψ : AddChar F ℂ) (π : LocalGroup.Irr.{g,r} H) : Prop :=
  Nontrivial (functionals ((SplitBC.unipotent .sp n F).comap ι.toMonoidHom)
    ((SplitBC.whittaker .sp n ψ).comp (ι.toMonoidHom.subgroupComap _))
    (H.model π).representation)

def indicator {n : ℕ} (ι : H.X ≃* SplitBC.points .sp n F)
    (ψ : AddChar F ℂ) (π : LocalGroup.Irr.{g,r} H) : ℂ := by
  classical
  exact if symplecticGeneric (H := H) ι ψ π then 1 else 0

/-- The discriminant character of the index is the action on a square
root of the specified square class via the actual local Weil group. -/
def EvenIndex [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (G : Index (Quadratic W)) (n : ℕ) (d : Fˣ) : Prop :=
  ∃ (e : W ≃ₜ* localWeilGroup F (AlgebraicClosure F)) (z : AlgebraicClosure F)
    (η : Option (Quadratic W)) (h : n + 1 = 0 → η = none),
    z ^ 2 = algebraMap F (AlgebraicClosure F) d.val ∧ G = .evenO (n+1) η h ∧
    ∀ w, (η.elim (1 : W →* ℂˣ) Subtype.val) w = 1 ↔
      localProjection F (AlgebraicClosure F) (e w) z = z

variable (B : PacketTable.{u,v,w,i,g,r,o} (none : Option (Quadratic W)))
  (x : Key (none : Option (Quadratic W))) (D : B.Transfers.{u,v,w,i,g,r,o,a})
  (s : A (B.P x).I)

abbrev positiveGroup := B.Y.group (D.E x s).split.pos.param.group
abbrev negativeGroup := B.Y.group (D.E x s).split.neg.param.group

abbrev Realization (p q : ℕ) (d : Fˣ) :=
  Matrices p q d (B.group x) (positiveGroup B x D s) (negativeGroup B x D s)

variable {B x D s}

/-- Compatibility is required on all supported source tests and all pairs,
for the precise embedding chosen in the packet table. -/
def RealizesMatching {M : Realization B x D s p q d} (O : M.OrbitalData) : Prop :=
  ∀ (f : B.S.Test (B.P x).group) (y : (D.E x s).Tests),
    B.S.Support (B.P x) s f →
    ((D.E x s).Matches f y ↔ O.Matches f.val y.1.val.val y.2.val.val)

def OrdinaryCoefficients {M : Realization B x D s p q d} (P : M.Descent)
    (ψ : AddChar F ℂ) : Prop :=
  let E := D.E x s
  let H := positiveGroup B x D s
  let K := negativeGroup B x D s
  (∃! j, symplecticGeneric (H := H) M.pos ψ (E.posPacket.label j)) ∧
  (∃! j, symplecticGeneric (H := K) M.neg ψ (E.negPacket.label j)) ∧
  P.E.Expands P.B.nil (evaluates (L := H) E.posPacket.label)
    (fun j => indicator (H := H) M.pos ψ (E.posPacket.label j)) ∧
  P.G.Expands P.C.nil (evaluates (L := K) E.negPacket.label)
    (fun j => indicator (H := K) M.neg ψ (E.negPacket.label j))

/-- Simultaneous finite-family detection and its residual packet specialization. -/
def TwistedGenericStatement : Prop :=
  ∀ {F : Type g} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [IsUltrametricDist F] [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W]
    (B : PacketTable.{u,v,w,i,g,r,o} (none : Option (Quadratic W)))
    (x : Key (none : Option (Quadratic W))) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (s : A (B.P x).I) [MeasureTheory.Measure.IsMulRightInvariant (B.group x).haar]
    {p q : ℕ} {d : Fˣ}
    (M : Realization B x D s p q d) (O : M.OrbitalData) (P : M.Descent)
    (ψ : AddChar F ℂ) (ϖ : Fˣ),
    Normalized F → Continuous ψ → ψ ≠ 1 → ‖ϖ.val‖ < 1 →
    EvenIndex x.G (p+q) d → B.Presents x → x.G.Tempered x.ψ →
    s ∉ (B.P x).family.plus →
    B.index (D.E x s).split.pos.param.group = .sp p →
    B.index (D.E x s).split.neg.param.group = .sp q →
    RealizesMatching (B := B) (x := x) (D := D) (s := s) O →
    P.Geometric ϖ → P.SplitComparison O → P.LieTransfer ϖ → P.LocalLifts O ψ ϖ →
    OrdinaryCoefficients (B := B) (x := x) (D := D) (s := s) P ψ →
    M.CompactApproximation.{g,r} P ψ →
    (∀ {J : Type o} [Finite J] (π : J → LocalGroup.Irr.{g,r} (B.group x)),
      (∀ j, (B.group x).Tempered (π j)) →
      (∀ j, AtMostOne M.radical (M.character ψ) ((B.group x).model (π j)).representation) →
      ∃ (φ : HarmonicAnalysis.SchwartzBruhat (B.group x).identity.toSubgroup)
        (y : (D.E x s).Tests),
        let f := outerTest (B.group x) M.epsilon φ
        B.S.Support (B.P x) s f ∧ (D.E x s).Matches f y ∧ (D.E x s).value y = 1 ∧
        B.S.distribution (B.P x) (B.packet x) s f =
          (2 : ℂ)⁻¹ * ∑ j, B.sign x j s *
            cosetTrace (B.group x) M.epsilon ((B.packet x).label j) φ ∧
        ∀ j, B.S.theta (B.P x).group (π j) f = cosetTrace (B.group x) M.epsilon (π j) φ ∧
          ActsBy M.epsilon M.radical (M.character ψ) ((B.group x).model (π j)).representation
            (B.S.theta (B.P x).group (π j) f)) ∧
    (B.TemperedMembers x →
      (∃ j k : (B.packet x).Occ, j ≠ k ∧ ∀ l,
        let V := functionals M.radical (M.character ψ) (packetRep B x l)
        (l = j ∨ l = k → Module.finrank ℂ V = 1) ∧
        (l ≠ j → l ≠ k → Subsingleton V)) →
      DetectsOuterGeneric B x D s M.epsilon M.radical (M.character ψ))

end Langlands.Endoscopy.Outer
