import Langlands.Endoscopy.Weighted.FaceLatticeSpectrum
import Langlands.Endoscopy.Weighted.LeviSpectra
import Langlands.Endoscopy.Weighted.PlaceChamberCells
import Langlands.Endoscopy.Weighted.TruncationPosition
import Langlands.Endoscopy.Weighted.TwistedCellCounts

/-! # Traces from twisted point counts in general position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory Nonstandard
open scoped Classical
universe z s w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000

namespace InvariantCut
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T}

/-- At every parameter in general position there are twisted point counts on
these cells, with the prescribed property of the chosen character trace. -/
def GeneralCounts (A : B.Cells) (N : h.Interval) (c : ℂ) (q r n : ℕ) (H : ℂ → Prop) : Prop :=
  ∃ Q ∈ faces T.R ((h.fixedSpaces e).flat ⊥),
    faceSpace T.R ((h.fixedSpaces e).flat ⊥) Q = (h.fixedSpaces e).flat N ∧
    ∃ (S : Type x) (_ : AddCommGroup S) (_ : Fintype S) (i : B.block.C → S)
      (χ : AddChar S ℂ) (b : ℂ), b / (ZLattice.covolume (faceLattice e N) volume : ℂ) = c ∧
      Nat.card S = n ∧ ∀ η, InGeneralPosition e T N η →
        ∃ D : HeightBlock.ChamberCells.TwistedPoints.{z,s} A ((h.fixedSpaces e).flat N) Q
          (faceLattice e N).toAddSubgroup i χ b q r
          (((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat N)ᗮ).orthogonalProjectionOnto η),
          H (D.trace χ)

variable {A : B.Cells} {N : h.Interval} {c : ℂ} {q r n : ℕ} {H : ℂ → Prop}

theorem GeneralCounts.latticeSpectrum (hc : GeneralCounts A N c q r n H)
    (he : InvariantFrame σ e) (hB : IntegralRow B) :
    B.LatticeSpectrum N (faceLattice e N) c q r n H := by
  obtain ⟨Q, hQ, hspace, S, g, f, i, χ, b, hb, hn, hs⟩ := hc
  refine ⟨Q, hQ, hspace, S, g, f, i, χ, b, hb, hn, ?_⟩
  obtain ⟨p, hp, -⟩ := mem_faces_iff.mp hQ
  obtain ⟨P, hP, -⟩ := exists_parabolic_posSet_subset T.root hp
  have hi := IntegralHeights.integralBase hB (R := T.R) ⟨P, hP⟩ (inside e σ N.roots)
  let : DiscreteTopology (faceLattice e N).toAddSubgroup :=
    (faceVector_hasLatticeBasis he N.contains).discrete
  filter_upwards [ae_lift_inGeneralPosition e T N] with ξ hξ
  obtain ⟨η, hη, rfl⟩ := hξ
  obtain ⟨D, hD⟩ := hs η hη
  exact ⟨D.trace χ, D.spectrum (Γ := (faceLattice e N).toAddSubgroup) hi, hD⟩

theorem GeneralCounts.genericSpectrum (hc : GeneralCounts A N c q r n H)
    (he : InvariantFrame σ e) (hB : IntegralRow B) : B.GenericSpectrum N c q r n H :=
  hB.genericSpectrum he (hc.latticeSpectrum he hB)

end InvariantCut

open Langlands.Henniart.Laumon CentralProjection EndoscopicLifts WeilTrace InvariantCut
open scoped ValuativeRel
attribute [local instance] CorootSystem.ellipticFintype
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
universe u v a b c t

namespace LeviCoset.TraceData
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : LeviSpaces ι E}
  {I T : Type*} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} {C : LeviCoset X} {L : ι} {A : C.TraceData L} (B : A.NodeTraces)
variable [Finite I] {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Γ : Type*} [Group Γ] {D' : BasedDatum} {σ : Γ →* D'.datum.Aut} {M' : Set D'.I}
  {e : V ≃ₗ[ℝ] RealCocharacters D'} {h : InvariantCut σ M'}
  {R : LeviRootRow (h.fixedSpaces e) ⊤} {U : LeviBlock.{w,x,y} R} (F : U.Cells) (N : h.Interval)
  (k : Type t) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ)

/-- Twisted points and open comparison for the original group. -/
def OriginalPoints (A : C.TraceData L) : Prop :=
  ∀ z : (C.lifts L).M,
    GeneralCounts.{z,s} F N A.c (Nat.card k) (d * (X.face L).roots.val.ncard) (A.Z.U.relIndex A.Z.W)
      (fun r => OpenRealization k ℓ φ r
        (fun s : {s : A.R.Fine // A.AtTwist z s} =>
          d * ((X.face L).roots.val.ncard - (C.node L s.val.1.val).val.ncard))
        (fun s => A.fine s.val))

/-- Twisted points and open comparison for a node with the trivial datum. -/
def NodeTraces.PointsAt (P : Node M) (h : A.Eligible P) : Prop :=
  ∀ z : D.center M,
    GeneralCounts.{z,s} F N A.c (Nat.card k) (d * P.val.ncard) (A.Z.V.relIndex A.Z.W)
      (fun r => OpenRealization k ℓ φ r
        (fun s : {s : (A.nodeRefinement P h).Fine // ∃ u : A.Z.V,
          QuotientGroup.mk (z.val * u.val) = s.2.val.val} =>
          d * (P.val.ncard - (D.child P s.val.1.val).val.ncard))
        (fun s => B.fine (D.child P s.val.1.val)))
end LeviCoset.TraceData

namespace RootInduction.LocalData.PeelBlocks
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} {L : E.LocalData A π e}
  {hd : LeviDirections σ M} {hc : E.HasChamber} {he : InvariantFrame σ e}
  {T : L.PeelBlocks.{u,x,y} hd hc he} {b : RegularParameter π ρ S}
  (F₀ : T.Cells b)
  (k : Type t) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ)

/-- All original and induced counts use the same table of fine traces at a Levi. -/
def Cells.OpenCounts : Prop :=
  ∀ N, ∃ (Y : (hd.cut.centers hd hc he).coset.TraceData N) (B : Y.NodeTraces),
    Y.OriginalPoints.{z,s} F₀.original N k ℓ φ d ∧
      ∀ R (hr : Y.Eligible R), B.PointsAt.{z,s} (F₀.induced N R hr.1) ⊤ k ℓ φ d R hr

variable {F₀ k ℓ φ d}

theorem Cells.OpenCounts.openSpectra (hp : F₀.OpenCounts k ℓ φ d) (hi : T.IntegralProducts b) :
    T.OpenSpectra b k ℓ φ d := by
  intro N
  obtain ⟨Y, B, hY, hB⟩ := hp N
  refine ⟨Y, B, fun z => (hY z).genericSpectrum he hi.original, ?_⟩
  intro R hr z
  exact (hB R hr z).genericSpectrum ((T.family b).row N R hr.1).invariant (hi.induced N R hr.1)

end RootInduction.LocalData.PeelBlocks

namespace RootInduction.LocalData.LocalFactor
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {he : InvariantFrame σ e}

theorem openSpectra_of_counts {k : Type t} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {φ : PadicAlgCl ℓ →+* ℂ} {d : ℕ}
    {Ws : List (L.LocalFactor.{u,x,y} hw hg hc)} {h : L.U.Normalized}
    {hi : ∀ i, (L.Ui i).Normalized} {b : RegularParameter π ρ S}
    (hp : (cellsProducts he Ws h hi b).OpenCounts k ℓ φ d) :
    ((product he Ws).blocks h hi).OpenSpectra b k ℓ φ d :=
  hp.openSpectra (integralProducts he Ws h hi b)

end RootInduction.LocalData.LocalFactor
end Langlands.Endoscopy.Weighted
