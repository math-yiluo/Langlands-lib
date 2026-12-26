import Langlands.Stabilization.Spectral.CanonicalSeparation
import Langlands.Stabilization.Spectral.UniformSeparationProof
import Langlands.Stabilization.Spectral.TraceCriterionProof
import Langlands.Stabilization.Spectral.FullSeparationProof
import Langlands.Stabilization.Spectral.CharacterSpectrumProof
import Langlands.Stabilization.Spectral.OrdinarySeparationProof
import Langlands.TraceFormula.TwistedDiscrete.InducingTraceProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof

/-! # Separation for all twists on a fixed list of Levi groups

The canonical discrete trace hypotheses on the group and on the Levi groups of a
proper family give both conclusions of `ProperFamily.Separates`. The twisted
families of `UniformSeparationStatement` have the same Levi groups, so the same
hypotheses serve for them. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u v w z

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A}

set_option maxHeartbeats 10000000 in
/-- Apply the trace and counting criteria to an arbitrary proper family. The
summands use precisely the terms assembled at each selected label. -/
theorem separates_of_traces [MeasurableSpace A] [BorelSpace A]
    {κ : Type w} (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [m₀ : Fintype κ] [n₀ : ∀ l, Fintype (RegularClass (R.levi l))]
    (ht : R.HasCanonicalTraces) : R.Separates.{u,w,z} h := by
  classical
  have hi (l : κ) := InducingParabolic.inducingTrace (R.P l) (R.source h l).right (ht.2 l)
  constructor
  · obtain ⟨_, m, n, H⟩ := traceCriterion.{u,w,z} R
    have em : m = m₀ := Subsingleton.elim _ _
    have en : n = n₀ := Subsingleton.elim _ _
    subst m n
    exact H ht.1 (fun l => (hi l).1)
  obtain ⟨⟨S⟩, _, m, n, H⟩ := fullSeparation.{u,w,0} R
  have em : m = m₀ := Subsingleton.elim _ _
  have en : n = n₀ := Subsingleton.elim _ _
  subst m n
  obtain ⟨R₀⟩ := (nonempty_countedSpectrum_iff_canonicalTraceClass D.hsmooth).mpr ht.1
  let Q₀ : CountedDiscreteSpectrum D.hsmooth B.action :=
    ((characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2 R₀).choose
  let Q₁ : ∀ l, CountedDiscreteSpectrum D.hsmooth (characterTwist (R.source h l).ρ B.ξ) :=
    fun l => ((characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2
      (hi l).2.1.some).choose
  intro C L V K hθ hω f htest hf b label pairs radius term
  let labels := label '' Set.univ
  by_cases ha : labels.Nonempty
  · obtain ⟨j, hj⟩ := ha
    obtain ⟨-, -, _, _, hsum, -⟩ := H S C Q₀ Q₁ L V hθ hω (fun _ : Unit => f)
      (fun _ => htest) ⟨j, hj⟩
    have hb := (hsum ()).2.2.2 b
    have he : (fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
        coefficient (label i.val) L.L V B (R.terms h j L.L V) hf 0) = term := by
      funext i
      exact R.coefficient_independent standardAtZero h L.L V j (label i.val) hf
    rw [← he]
    refine ⟨hb.1, fun s => ?_⟩
    have heq : atRadius L.L V B (R.terms h s L.L V) hf labels radius b =
        atRadius L.L V B (R.terms h j L.L V) hf labels radius b := by
      apply tsum_congr
      intro i
      exact (R.coefficient_independent standardAtZero h L.L V s i.val hf).trans
        (R.coefficient_independent standardAtZero h L.L V j i.val hf).symm
    rw [heq]
    exact hb.2
  · let : IsEmpty {a // a ∈ pairs ∧ radius a.1 = b} :=
      ⟨fun i => ha ⟨label i.val, i.val, Set.mem_univ _, rfl⟩⟩
    let : IsEmpty {s : Label F G D.hsmooth // s ∈ labels ∧ radius s.ν = b} :=
      ⟨fun i => ha ⟨i.val, i.property.1⟩⟩
    refine ⟨⟨0, hasSum_empty⟩, fun s => ?_⟩
    unfold atRadius
    rw [tsum_empty]
    exact hasSum_empty

private theorem trace_of_eq {M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {hM : IsConnectedReductive M} {hN : IsConnectedReductive N} (e : M = N)
    (ht : CanonicalDiscreteTraceClass hM) : CanonicalDiscreteTraceClass hN := by
  subst N
  exact ht

/-- The canonical trace hypotheses concern only the Levi groups, which a family
from `SameSourceSeparation` shares with the ordinary one. -/
theorem separatesTwist_of_traces {κ : Type} [Fintype κ] (R : ProperFamily D B κ)
    (h : ProperInputs.{0}) (ht : R.HasCanonicalTraces)
    {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    [MeasurableSpace C] [BorelSpace C] (B' : Datum D.hG C)
    (hs : SameSourceSeparation.{u,v,z} R h B') : R.SeparatesTwist.{u,v,z} h B' := by
  obtain ⟨T, n, hM, hP, hρ, -⟩ := hs
  refine ⟨T, n, hM, hP, hρ, T.separates_of_traces h ⟨ht.1, fun l => ?_⟩⟩
  exact trace_of_eq (congrFun hM.symm l) (ht.2 l)

end ProperFamily

theorem canonicalSeparation : CanonicalSeparationStatement.{u,v,z} := by
  obtain ⟨hu, hp⟩ := uniformSeparation.{u,v,z}
  constructor
  · intro F _ _ G _ _ _ hG d hs A _ _ _ _ _ e
    obtain ⟨D, κ, R, h, m, n, hd, hK, -, hall⟩ := hu hG hs e
    refine ⟨D, κ, R, h, m, n, hd, hK, fun ht => ⟨R.separates_of_traces h ht, ?_⟩⟩
    intro C _ _ _ _ _ B σ hθ hc hr
    exact R.separatesTwist_of_traces h ht B (hall B σ hθ hc hr)
  · intro F _ _ n hn G
    obtain ⟨D, e, κ, R, h, m, r, hd, hK, -, hpin⟩ := hp F n hn
    exact ⟨D, e, κ, R, h, m, r, hd, hK, fun ht => ⟨R.separates_of_traces h ht,
      R.separatesTwist_of_traces h ht _ hpin⟩⟩

end Langlands.Stabilization.Spectral
