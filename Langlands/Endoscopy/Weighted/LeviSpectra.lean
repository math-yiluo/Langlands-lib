import Langlands.Endoscopy.Weighted.GenericTruncatedTrace
import Langlands.Endoscopy.Weighted.WholeLeviBlocks
import Langlands.Endoscopy.Weighted.DiagonalTraceComparison

/-! # Comparing the original and induced products by generic twisted spectra -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.Henniart.Laumon Nonstandard CentralProjection EndoscopicLifts WeilTrace
open scoped Classical ValuativeRel
attribute [local instance] CorootSystem.ellipticFintype
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000
universe u v w x y a b c t

namespace LeviCoset.TraceData
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : LeviSpaces ι E}
  {I T : Type*} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} {C : LeviCoset X} {L : ι} (A : C.TraceData L)

/-- Fill in the original coarse coefficients from the measured product. -/
def withCount (q d : ℕ) (J : ℂ) : C.TraceData L :=
  { A with coarse := fun _ => A.c * (q : ℂ) ^ (d * (X.face L).roots.val.ncard) /
      A.Z.U.relIndex A.Z.W * J }

variable {A} (B : A.NodeTraces)

/-- Keep the fine traces at each node and fill the trivial-datum coarse coefficients. -/
def NodeTraces.withCounts (q d : ℕ) (J : ℂ) (K : Node M → ℂ) : (A.withCount q d J).NodeTraces where
  refines := B.refines
  fine := B.fine
  initial := B.initial
  coarse P _ := A.c * (q : ℂ) ^ (d * P.val.ncard) / A.Z.V.relIndex A.Z.W * K P

variable [Finite I] {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {κ : Type*} [Fintype κ] [PartialOrder κ] [OrderBot κ] [OrderTop κ] {G' : LeviSpaces κ V}
  {R : LeviRootRow G' ⊤} (U : LeviBlock.{w,x,y} R) (N : κ)
  (k : Type t) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ)

/-- Generic Fourier equations and open comparison at every original twist. -/
def OriginalSpectra (A : C.TraceData L) : Prop :=
  ∀ z : (C.lifts L).M,
    U.GenericSpectrum N A.c (Nat.card k) (d * (X.face L).roots.val.ncard) (A.Z.U.relIndex A.Z.W)
      (fun r => OpenRealization k ℓ φ r
        (fun s : {s : A.R.Fine // A.AtTwist z s} =>
          d * ((X.face L).roots.val.ncard - (C.node L s.val.1.val).val.ncard))
        (fun s => A.fine s.val))

/-- The analogous conditions on the product of an eligible subsystem, now using
its trivial datum and the index of the endoscopic Levi. -/
def NodeTraces.SpectraAt (P : Node M) (h : A.Eligible P) : Prop :=
  ∀ z : D.center M,
    U.GenericSpectrum N A.c (Nat.card k) (d * P.val.ncard) (A.Z.V.relIndex A.Z.W)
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
  {hd : LeviDirections σ M} {hc : E.HasChamber} {he : InvariantFrame σ e} {Place : Type*}
  (T : L.PeelBlocks.{u,x,y} hd hc he) (b : RegularParameter π ρ S)
  (k : Type t) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ)

/-- The fine traces are shared by original and induced comparisons. The coarse
slots in the witnesses are unused. -/
def OpenSpectra : Prop :=
  ∀ N, ∃ (Y : (hd.cut.centers hd hc he).coset.TraceData N) (B : Y.NodeTraces),
    Y.OriginalSpectra (T.originalBlock b) N k ℓ φ d ∧
      ∀ R (hr : Y.Eligible R), B.SpectraAt ((T.family b).row N R hr.1).wholeBlock ⊤ k ℓ φ d R hr

variable {T b k ℓ φ d}

theorem OpenSpectra.traceCounts (h : T.OpenSpectra b k ℓ φ d) (hm : T.MeasurableProducts b)
    (P : PlacePartition Place) : T.TraceCounts b P (Nat.card k) d := by
  intro N
  obtain ⟨Y, B, hY, hB⟩ := h N
  let J := T.original b P P.whole N
  let K := (T.family b).values P P.whole
  refine ⟨Y.withCount (Nat.card k) d J, B.withCounts (Nat.card k) d J K,
    fun _ => rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · intro z
    have ht := (hY z).of_open hm.original
    rw [← T.original_whole b P N] at ht
    exact ht
  · intro R hr z
    have ht := (hB R hr z).of_open (hm.induced N R hr.1)
    rw [← (T.family b).values_whole he P hr.1] at ht
    exact ht

end RootInduction.LocalData.PeelBlocks
end Langlands.Endoscopy.Weighted
