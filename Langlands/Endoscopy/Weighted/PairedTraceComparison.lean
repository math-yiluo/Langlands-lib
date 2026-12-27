import Langlands.Endoscopy.Weighted.PairedFineReconstruction
import Langlands.Endoscopy.Weighted.LeviSpectra
import Langlands.Ngo.Nonstandard.SupportedProduct

/-! # From generic twisted counts and supported fine complexes to paired matching -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Langlands.Henniart.Laumon
open scoped Classical
attribute [local instance] CorootSystem.ellipticFintype

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 16000

universe u v w s
variable {Γ : Type v} [Group Γ]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (φ : PadicAlgCl ℓ →+* ℂ)

namespace RootInduction.Cuts.Centers.FaceTraces
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι] {G : LeviSpaces ι V}
  {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I} {h : IsLevi D σ M}
  {C : (trivial h).Cuts ι} {H : C.Centers G} {L : ι} (T : H.FaceTraces L)
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- For each eligible subsystem use a measured product whose top value is
the specified ordinary entry. Its generic truncated counts must have the
open comparison with the prescribed fine summands at every twist. -/
def Spectra (e : V ≃ₗ[ℝ] RealCocharacters D) (k : Type u) [Field k] [Fintype k]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ)
    (d : ℕ) (J : Node M → ℂ) : Prop :=
  ∀ R (hr : T.data.Eligible R), ∃ I : InducedBlocks.{u,u,u} σ R e,
    I.WholeMeasurable ∧ I.wholeBlock.value ⊤ = J R ∧
      T.nodes.SpectraAt I.wholeBlock ⊤ k ℓ φ d R hr

/-- Replace the coarse traces by the expressions from the ordinary products. -/
def withCounts (q d : ℕ) (J : Node M → ℂ) : H.FaceTraces L where
  data := T.data.withCount q d (J (C.face L).roots)
  nodes := T.nodes.withCounts q d (J (C.face L).roots) J
  bottom := T.bottom
  upper := T.upper

variable {T φ}

theorem Spectra.decomposition {d : ℕ} {J : Node M → ℂ} (hs : T.Spectra e k ℓ φ d J) :
    (T.withCounts (Nat.card k) d J).nodes.Decomposition (Nat.card k) d := by
  intro R hr z
  obtain ⟨I, hm, hi, hI⟩ := hs R hr
  have he := (hI z).of_open hm
  rw [hi] at he
  exact he

end RootInduction.Cuts.Centers.FaceTraces

namespace WeilTrace
open Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse
attribute [local instance 30000] adicDerived
attribute [local instance] GoodOpenData.lft GoodOpenData.qc GoodOpenData.sep

/-- Both fine coefficients are arithmetic traces at the same rational point
of a base carrying the supported comparison on a smooth open. -/
def SupportedPair (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ) (a b : ℂ) : Prop :=
  ∃ (S : GoodOpenData.{u,s} ℓ k) (y : S.X.hom.fieldPoints (FiniteField.galoisExtension k 1)),
    φ (arithmeticTrace ℓ S.X 1 y S.C) = a ∧ φ (arithmeticTrace ℓ S.X 1 y S.F) = b

variable {φ}

theorem SupportedPair.eq {a b : ℂ} (h : SupportedPair k ℓ φ a b) : a = b := by
  obtain ⟨S, y, rfl, rfl⟩ := h
  exact congrArg φ (S.comparison.arithmeticTrace_eq S.X 1 y)

end WeilTrace

namespace PairedCut.TracePair
variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {e : V ≃ₗ[ℝ] RealCocharacters A} {hd : LeviDirections ρ.first M.first}
  {he : InvariantFrame ρ.first e} (U : TracePair (M := M) hd he)

def withCounts (q d : ℕ) (T : Table M) : TracePair (M := M) hd he where
  left L := (U.left L).withCounts q d T.left
  right L := (U.right L).withCounts q d T.right

/-- Generic comparisons at all nodes on each side, and a supported pair at
the original root set for every intermediate Levi. -/
def OpenSpectra (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ) (T : Table M) : Prop :=
  ∀ L, (U.left L).Spectra e k ℓ φ d T.left ∧
    (U.right L).Spectra (e.trans (realPush ψ)) k ℓ φ d T.right ∧
    WeilTrace.SupportedPair.{u,s} k ℓ φ (U.left L).value (U.right L).value

variable {U φ}

theorem OpenSpectra.matches_of_compatible {d : ℕ} {T : Table M}
    (h : U.OpenSpectra k ℓ φ d T) (hc : U.Compatible) : T.Matches hd := by
  refine (U.withCounts (Nat.card k) d T).matches_of_counts (d := d)
    (Nat.card_pos (α := k)).ne' ?_ ?_ hc ?_
  · exact fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact fun L => ⟨(h L).1.decomposition, (h L).2.1.decomposition⟩
  · exact fun L => (h L).2.2.eq

end PairedCut.TracePair
end Langlands.Endoscopy.Weighted
