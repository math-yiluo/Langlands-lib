import Langlands.Shimura.Unitary.HarrisClozelSpectrumIsolation
import Langlands.Shimura.Unitary.HarrisClozelDivisionSelectionTests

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
  (X : SpectrumTest R) (i : R.parts) (p : Global.FinitePlace F)

/-- The exceptional factor at `p` acts nontrivially on the local representation. -/
def SpectrumTest.NonzeroLocalAction : Prop :=
  letI := (R.irr i).2.1.completeSpace_coe
  integratedAction (μp p) ((R.factor i).ρ p) ((R.factor i).admissible p).1 (X.fin p) ≠ 0

/-- A nonzero compression trace detects nonzero local action throughout the exceptional set. -/
theorem SpectrumTest.nonzeroLocalAction (hi : X.coeff i ≠ 0) (hp : p ∈ S) :
    X.NonzeroLocalAction i p := by
  have := (R.irr i).2.1.completeSpace_coe
  intro hz
  have h := operatorTrace_summandCompression_restrictedTest U hG hU R.integral R.eventual μp μinf
    S R.vol i.val (R.irr i).2.2.1 S {p} (Finset.Subset.refl S) (Finset.singleton_subset_iff.mpr hp)
    X.inf X.int_inf X.fin X.fin (fun _ _ => rfl) (fun _ => 0) (by
      intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      apply placeHeckeOperator_smul_of_integrated (R.factor i) (R.irr i) q
      rw [zero_smul]
      exact hz) X.int X.int X.twist
  rw [Finset.prod_singleton, zero_mul] at h
  exact hi h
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

local notation "Gp" => PlaceGroupPoints F Gd (.inr v₀)

theorem SpectrumTest.supercuspidalSupport_of_selection (hp : v₀ ∈ S)
    {m : Measure Gp} [m.IsHaarMeasure] {Y : ModuleCat.{0} ℂ}
    {τ : Representation ℂ Gp Y} {hτ : IsAdmissible τ}
    (b : DivisionSelectionTests v₀ r m τ hτ) (hb : X.fin v₀ = b.factors 0) :
    X.SupercuspidalSupport hCST r v₀ := by
  intro i hi
  have := (R.irr i).2.1.completeSpace_coe
  have h := X.nonzeroLocalAction i v₀ hi hp
  unfold NonzeroLocalAction at h
  rw [hb] at h
  obtain ⟨W, σ, hs, hj⟩ := b.selects (mD v₀) (ModuleCat.of ℂ ((R.factor i).V v₀))
    ((R.factor i).ρ v₀) ((R.factor i).admissible v₀) ((R.factor i).irreducible v₀) h
  exact ⟨W, ModuleCat.of ℂ ((R.factor i).V v₀), σ, (R.factor i).ρ v₀, hs,
    ⟨(R.factor i).irreducible v₀, (R.factor i).admissible v₀, R.localEmbedding hCST i v₀⟩, hj⟩

end Division
end Langlands.Shimura.HarrisClozel
