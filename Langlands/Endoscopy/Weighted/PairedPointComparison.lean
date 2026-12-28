import Langlands.Endoscopy.Weighted.BasedPointSpectra
import Langlands.Endoscopy.Weighted.InducedTruncationLattice
import Langlands.Endoscopy.Weighted.PairedBranchCells
import Langlands.Endoscopy.Weighted.PairedCharacterInflation

/-! # Paired product comparison by counts on the two induced lattices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.Henniart.Laumon CentralProjection EndoscopicLifts WeilTrace InvariantCut
open Nonstandard RootInduction MeasureTheory
open scoped Classical ValuativeRel
attribute [local instance] CorootSystem.ellipticFintype
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 17000
universe z s a u v w x y t

namespace LeviCoset.TraceData.NodeTraces
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : LeviSpaces ι E}
  {I T : Type*} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} {C : LeviCoset X} {L : ι} {A : C.TraceData L} (B : A.NodeTraces)
  [Finite I] {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Γ : Type*} [Group Γ] {D' : BasedDatum} {σ : Γ →* D'.datum.Aut}
  {M' : Set D'.I} {e : V ≃ₗ[ℝ] RealCocharacters D'} {h : InvariantCut σ M'}
  {R : LeviRootRow (h.fixedSpaces e) ⊤} {U : LeviBlock.{w,x,y} R} (F : U.Cells)
  (Λ : Submodule ℤ ((h.fixedSpaces e).relative ⊤)) (b : ℂ)
  (k : Type t) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ) (P : Node M) (hp : A.Eligible P)

/-- Twisted point counts and their open comparison at the top of an induced row. -/
def BasedPointsAt : Prop :=
  ∀ z : D.center M,
    BasedCounts.{z,s} F ⊤ Λ b (Nat.card k) (d * P.val.ncard) (A.Z.V.relIndex A.Z.W)
      (fun r => OpenRealization k ℓ φ r
        (fun s : {s : (A.nodeRefinement P hp).Fine // ∃ u : A.Z.V,
          QuotientGroup.mk (z.val * u.val) = s.2.val.val} =>
          d * (P.val.ncard - (D.child P s.val.1.val).val.ncard))
        (fun s => B.fine (D.child P s.val.1.val)))

variable {B F Λ b k ℓ φ d P hp} [MeasurableSpace V] [BorelSpace V]

theorem BasedPointsAt.spectra (hc : B.BasedPointsAt F Λ b k ℓ φ d P hp)
    (hΛ : HasLatticeBasis Λ) (hb : b / (ZLattice.covolume Λ : ℂ) = A.c) :
    B.SpectraAt U ⊤ k ℓ φ d P hp :=
  fun z => (hc z).genericSpectrum hΛ hb

end LeviCoset.TraceData.NodeTraces

namespace PairedCut
variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {e : V ≃ₗ[ℝ] RealCocharacters A} (hd : LeviDirections ρ.first M.first)
  (he : InvariantFrame ρ.first e)

local notation "I" => interval M hd
local notation "R₀" => latticeFrame (M := M) hd he

/-- The common reference volume on the relative space at `L`. -/
def referenceVolume (L : hd.cut.Interval) : ℝ :=
  ZLattice.covolume ((R₀).inFace L ((I).commonLattice L))

namespace ProductRows.Partition
variable {X Y : Table M} {P : ProductRows.{u} hd e X Y} (T : P.Partition hd)
  (U : TracePair (M := M) hd he) (k : Type u) [Field k] [Fintype k]
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ)
  (c : hd.cut.Interval → ℂˣ)

/-- Use a common nonzero scalar at each Levi. The two group orders may differ. -/
def Points (n₁ n₂ : ℕ) : Prop := ∀ L,
  (∀ R (hr : (U.left L).data.Eligible R),
    let ha := ((U.left L).eligible_iff R).mp hr
    let f := (P.left.row L R ha).topIsometry he ha
    (U.left L).nodes.BasedPointsAt.{z,s} (T.left.cells L R ha)
      ((R₀).inRow L f ((I).first.saturatedImage L))
      ((c L).val * n₁ * referenceVolume (M := M) hd he L) k ℓ φ d R hr) ∧
  (∀ R (hr : (U.right L).data.Eligible R),
    let ha := ((U.right L).eligible_iff R).mp hr
    let f := secondIsometry hd he (P.right.row (iso M hd.cut L) R ha) ha
    (U.right L).nodes.BasedPointsAt.{z,s} (T.right.cells (iso M hd.cut L) R ha)
      ((R₀).inRow L f ((I).second.saturatedImage L))
      ((c L).val * n₂ * referenceVolume (M := M) hd he L) k ℓ φ d R hr) ∧
  SupportedPair.{u,a} k ℓ φ (U.left L).value (U.right L).value

variable {hd he T k ℓ φ d c}

theorem Points.matches {E : (I).first.EllipticRelations} {F : (I).second.EllipticRelations}
    {fine : hd.cut.Interval → Table M}
    (hc : T.Points hd he (TracePair.normalized hd he E F c (Nat.card k) d (X.product Y hd e) fine)
      k ℓ φ d c E.order F.order) : (X.product Y hd e).Matches hd := by
  apply Comparison.matches (P := P) (k := k) (ℓ := ℓ) (φ := φ) (d := d) _
    (TracePair.normalized_compatible hd he E F c (Nat.card k) d (X.product Y hd e) fine)
  intro L
  obtain ⟨h₁, h₂, hs⟩ := hc L
  refine ⟨fun R hr => ?_, fun R hr => ?_, hs⟩
  · have := (I).first.finite_saturatedImage L
    have ha := (I).first.saturatedImage_commensurable L
    exact (h₁ R hr).spectra ((R₀).inRow_basis L _ ha)
      ((R₀).inRow_scale L _ ((I).common_commensurable L) ha
        (le_trans inf_le_left ((I).first.lattice_le_saturatedImage L)) ((c L).val * E.order))
  · have := (I).second.finite_saturatedImage L
    have ha := ((I).second.saturatedImage_commensurable L).trans ((I).commensurable L)
    exact (h₂ R hr).spectra ((R₀).inRow_basis L _ ha)
      ((R₀).inRow_scale L _ ((I).common_commensurable L) ha
        (le_trans inf_le_right ((I).second.lattice_le_saturatedImage L)) ((c L).val * F.order))

end ProductRows.Partition

namespace JointLift
open CharacterCohomology
variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
  {r : ℕ} [NeZero r] {D : (trivial M.levi₁).DiagonalModel π r}
  {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair} (G : JointLift D x)
  {X Y : Table M} {P : ProductRows.{u} hd e X Y} {T : P.Partition hd}
  {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {φ : PadicAlgCl ℓ →+* ℂ} {d : ℕ} {c : hd.cut.Interval → ℂˣ}
  {fine : hd.cut.Interval → Table M}

/-- At a joint generic lift both coefficients before covolume normalization can
be given using the orders of the continuous character cohomology groups. -/
theorem matches_of_points (hp : ψ.LatticeCompatible p)
    (j : G.first.T →ₐ[G.fields.F] SeparableClosure G.fields.F)
    (hc : T.Points hd he (TracePair.normalized hd he (G.relations₁ hd he)
      (G.relations₂ hd he hp) c (Nat.card k) d (X.product Y hd e) fine) k ℓ φ d c
      (Nat.card (ContinuousClasses (absolute G.first.lift.descent.datumAction j)))
      (Nat.card (ContinuousClasses (absolute G.second.descent.datumAction j)))) :
    (X.product Y hd e).Matches hd := by
  obtain ⟨h₁, h₂⟩ := G.character_orders hd he hp j
  rw [h₁, h₂] at hc
  exact hc.matches

end JointLift
end PairedCut
end Langlands.Endoscopy.Weighted
