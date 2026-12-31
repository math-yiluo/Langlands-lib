import Langlands.Endoscopy.Weighted.ScaledArc
import Langlands.Endoscopy.Weighted.InducedArc

/-! # Constant terms at intermediate fixed centers -/

noncomputable section
open Classical Module Langlands.LocalField Langlands.CharZeroLocalField
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open LogGerm
universe t u v x y w
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An admissible sequence on the center in arbitrary integral root coordinates.
Only the number of roots before restriction enters the prime bound. -/
def LeviRootCoordinates.shiftArc {ι I : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
    [OrderTop ι] [Fintype I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : LeviSpaces ι E} (C : LeviRootCoordinates D I)
    [CharZero F] (hc : C.row.R.card < residueChar F) : ShiftArc F C.characters := by
  let _ : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  have existsLine : Nonempty (LogLine (residueChar F) C.characters) := by
    obtain ⟨w, d, hd, hu⟩ := C.exists_direction hc
    exact ⟨⟨w, d, hd, hu⟩⟩
  exact (Classical.choice existsLine).scaledArc

namespace InvariantCut
open Nonstandard GMFamily Characters Unramified OrbitalGerm BasisRestriction
open Langlands.Endoscopy.SimultaneousTransfer
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ))

/-- The exponential bound for the ambient group suffices on every cut. -/
theorem separates_of_bound [CharZero F] {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
    (hdim : Nat.card D.I ≤ dim) : SeparatesConstants F (h.rootCoordinates e b hr).characters := by
  refine ((h.rootCoordinates e b hr).shiftArc (F := F) ?_).separates
  let := Fintype.ofFinite D.I
  have hc : (relativeRoots e σ Set.univ).card ≤ Nat.card D.I := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans (Finset.card_le_univ _)
  exact (hc.trans hdim).trans_lt ((Nat.lt_succ_self _).trans hexp.dim_add_one_lt)

namespace CenterInduction
variable {e b hr} {A : Tests.{u,v}} {P : (h.rootCoordinates e b hr).Row A}
  {shift : Torus F I → Module.End ℂ (Dist A)} {γ : Dist A} {L : h.Interval}
  {K : Type} [Fintype K] {c : Basis K ℤ (lattice e σ L.roots)}
  (J : CenterInduction e b hr P shift γ L c)
  (hs : SeparatesConstants F (L.cut.rootCoordinates e c hr).characters)

/-- Induction along the restriction matrix using separation on the smaller center. -/
def arcFamily : WeightedDescent.InducedFamily (W := P.descent) shift γ L where
  K := K
  roots := (L.cut.rootCoordinates e c hr).characters
  separates := hs
  t := torusMap (matrix e L b c)
  cont := continuous_pi fun i => continuous_finsetProd _ fun k _ =>
    (continuous_apply k).zpow (matrix e L b c i k)
  translate := J.translate
  up := J.up
  transit R hR a := by
    change P.induce R (shift (torusMap (matrix e L b c) a) γ) =
      J.up R (J.translate a (P.induce L γ))
    rw [← J.commute, up, dite_eq_left hR, ← J.transitive R hR, LinearMap.comp_apply]
  n := J.n
  η := J.η
  scalar := J.scalar
  induction := J.decompose

/-- Group the roots by their restrictions, retaining a possible zero fiber. -/
def arcImages (d : (K → ℤ) → ℝ) (R : h.Interval) : P.Images (J.arcFamily hs) R :=
  images e b hr P (J.arcFamily hs) c rfl rfl R d

theorem arc_coefficient_eq (d : (K → ℤ) → ℝ) (R : h.Interval) :
    (J.arcImages hs d R).induced.value (F := F) = smallerCoefficient e b hr P L c γ R d := by
  let T := J.arcImages hs d R
  exact funext (signedBasis _ T.Ω' K _ T.y T.d T.ψ _ T.permitted F)

end CenterInduction
end InvariantCut
end Langlands.Endoscopy.Weighted
