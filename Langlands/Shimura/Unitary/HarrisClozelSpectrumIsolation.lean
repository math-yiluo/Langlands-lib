import Langlands.Shimura.Unitary.HarrisClozelSpectrumOccurrence
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityTheorem
import Langlands.Representation.Hecke.CornerDetermination

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global.RestrictionSplitCentre
section Occurrence
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure] (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (S : Finset (Global.FinitePlace F))

open Langlands.Global.AdelicFunctoriality Langlands.Automorphic.Unramified.WeakInduction
variable {hG U hU μp μinf S} [μinf.IsHaarMeasure] {R : TraceSpectrum hG U hU μp μinf S}
  (X : SpectrumTest R) (i j : R.parts) (hi : X.coeff i ≠ 0) (hj : X.coeff j ≠ 0)

private theorem SpectrumTest.corner_zero_iff (w : AwayPlaces F S) :
    letI := (R.irr i).2.1.completeSpace_coe
    ∀ x : fixedVectors ((R.factor i).ρ w.1) (U w.1).toSubgroup,
    (x : (R.factor i).V w.1) ≠ 0 → ∀ a : HeckeAlgebra.Corner (μp w.1) (U w.1) (hU w.1),
    cornerAction (μp w.1) _ ((R.factor i).admissible w.1).1 (U w.1) (hU w.1) a x = 0 ↔
      X.eigenvalue i hi w a = 0 := by
  have := (R.irr i).2.1.completeSpace_coe
  intro x hx a
  have h : x ≠ 0 := fun h => hx (congrArg Subtype.val h)
  rw [(R.factor i).cornerAction_local _ (X.line i hi w), smul_eq_zero, or_iff_left h]
  rfl

/-- Agreement of the two characters gives equivalent local representations. -/
theorem SpectrumTest.localEquiv (w : AwayPlaces F S)
    (he : X.eigenvalue i hi w = X.eigenvalue j hj w) :
    letI := (R.irr i).2.1.completeSpace_coe
    letI := (R.irr j).2.1.completeSpace_coe
    Nonempty (((R.factor i).ρ w.1).Equiv ((R.factor j).ρ w.1)) := by
  have := (R.irr i).2.1.completeSpace_coe
  have := (R.irr j).2.1.completeSpace_coe
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (X.fixed_ne_bot i hi w)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (X.fixed_ne_bot j hj w)
  refine Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff (μp w.1) (U w.1) (hU w.1)
    ((R.factor i).admissible w.1).1 ((R.factor i).irreducible w.1)
    ((R.factor j).admissible w.1).1 ((R.factor j).irreducible w.1) ⟨x, hx⟩ ⟨y, hy⟩ hx0 hy0 ?_
  intro a
  exact (X.corner_zero_iff i hi w ⟨x, hx⟩ hx0 a).trans
    ((iff_of_eq (congrArg (fun χ => χ a = 0) he)).trans (X.corner_zero_iff j hj w ⟨y, hy⟩ hy0 a).symm)

/-- A common character outside the support gives a common constituent in the
canonical quotient realizations. -/
theorem SpectrumTest.commonConstituent (hCST : CentralSplitTorusCharacterStatement.{0})
    (w : AwayPlaces F S) (he : X.eigenvalue i hi w = X.eigenvalue j hj w) :
    ∃ (V : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints F G (.inr w.1)) V),
      IsFiniteConstituent (R.subrep hCST i).toRepresentation w.1 V τ ∧
      IsFiniteConstituent (R.subrep hCST j).toRepresentation w.1 V τ := by
  have := (R.irr i).2.1.completeSpace_coe
  have := (R.irr j).2.1.completeSpace_coe
  obtain ⟨e⟩ := X.localEquiv i j hi hj w he
  obtain ⟨f, hf⟩ := R.localEmbedding hCST j w.1
  refine ⟨ModuleCat.of ℂ ((R.factor i).V w.1), (R.factor i).ρ w.1,
    ⟨(R.factor i).irreducible _, (R.factor i).admissible _, R.localEmbedding hCST i _⟩,
    (R.factor i).irreducible _, (R.factor i).admissible _,
    f.comp e.toIntertwiningMap, hf.comp e.toLinearEquiv.injective⟩
end Occurrence

section Division
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [FiniteDimensional F A]
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
variable {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {J : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F Gd (.inr w))}
  {hJ : ∀ w, IsCompact (J w : Set (PlaceGroupPoints F Gd (.inr w)))}
  {mD : ∀ w : Global.FinitePlace F, Measure (PlaceGroupPoints F Gd (.inr w))}
  [∀ w, (mD w).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints F Gd)}
  [μinf.IsHaarMeasure] {S : Finset (Global.FinitePlace F)} {R : TraceSpectrum hG J hJ mD μinf S}
  (X : SpectrumTest R) (hCST : CentralSplitTorusCharacterStatement.{0})
  (r : ℕ) (v₀ : Global.FinitePlace F)

/-- Every term with nonzero weight has a supercuspidal transfer at the given place. -/
def SpectrumTest.SupercuspidalSupport : Prop :=
  ∀ i : R.parts, X.coeff i ≠ 0 → IsSupercuspidalDivisionSummand A r v₀ (R.subrep hCST i)

theorem SpectrumTest.isolated_of_supercuspidalSupport [Algebra.IsCentral F A]
    (hd : Module.finrank F A = (r + 1) ^ 2) (v₁ : Global.FinitePlace F)
    (hv : IsTwoPlaceDivisionDatum A r v₀ v₁) (hsc : X.SupercuspidalSupport hCST r v₀)
    (i : R.parts) (hi : X.coeff i ≠ 0) : X.Isolated i hi := by
  intro j hj he
  have h := divisionAlgebraSupercuspidalRigidity F A r inferInstance (fun _ ha => isUnit_iff_ne_zero.mpr ha)
    hd v₀ v₁ hv hCST hG _ _ (R.closedIrreducible hCST j) (hsc j hj)
      (R.closedIrreducible hCST i) (hsc i hi)
      ⟨S, fun p hp => X.commonConstituent j i hj hi hCST ⟨p, hp⟩ (he _)⟩
  exact Subtype.ext (congrArg Subrepresentation.toSubmodule h)
end Division
end Langlands.Shimura.HarrisClozel
