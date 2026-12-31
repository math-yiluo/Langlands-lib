import Langlands.Endoscopy.CoTempered.FlagAssembly
import Langlands.Endoscopy.CoTempered.FlagPathVolume
import Langlands.Endoscopy.GenericIntertwining.EmptyStep
import Langlands.Endoscopy.GenericIntertwining.ReturnWall

/-! # Compact orbit masses and diagonal entries of a flag diagram -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open scoped NNReal ENNReal Classical
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration Mixed
universe g r
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} {M : Subgroup G}
  {V : Type r} [AddCommGroup V] [Module ℂ V] {b : ℕ+} {k : ℕ}
  {π : Parameters b k → Representation ℂ M V}

attribute [local instance] pairMeasurable
local notation "Λ" => Parameters b k

namespace FlagLiftProducts
attribute [local instance] domainMeasurable domainBorel

variable (hK : IsCompact (K : Set G)) (m : LeviParabolic M → LeviParabolic M → ℝ≥0)

/-- Choose the quotient measures by a single function of the ordered pair.
The value outside the covered pairs is a placeholder. -/
def volumes (P Q : LeviParabolic M) : Measure (WeylQuotient P.N Q.N 1) :=
  if h : CoveredPair P Q then pairVolume hK P Q h (m P Q) else 0

theorem volumes_eq {P Q : LeviParabolic M} (h : CoveredPair P Q) :
    volumes hK m P Q = pairVolume hK P Q h (m P Q) := dite_eq_left h

/-- The compact orbit in the diagonal quotient is the whole space. -/
theorem volumes_diagonal (P : LeviParabolic M) (h : CoveredPair P P) (hm : m P P = 1) :
    IsProbabilityMeasure (volumes hK m P P) := by
  let J := compactOpenPreimage K P.N.subtype P.closed.isClosedEmbedding_subtypeVal
  have hsub : Subsingleton (WeylQuotient P.N P.N 1) :=
    (P.direct_transports P).conjugator.subsingleton_domain
  have hu : compactOpenQuotientOrbit (P.N.subgroupOf P.N) J = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨1,J.one_mem,(pairChart P.N P.N).injective (hsub.elim _ _)⟩
  refine ⟨?_⟩
  rw [volumes_eq hK m h, pairVolume, Measure.map_apply (pairChart _ _).measurable
    MeasurableSet.univ, Set.preimage_univ, ← hu]
  rw [flagVolume_orbit, hm, ENNReal.coe_one]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem invariant (P : LeviParabolic M) (h : CoveredPair P P)
    (τ : Representation ℂ M V) (f : P.toParabolic.sections τ) (n : P.N) (x : G) :
    P.toParabolic.eval τ f ((n : G) * x) = P.toParabolic.eval τ f x := by
  let i := Subgroup.inclusion P.split.unipotent_le
  have hn : P.toParabolic.half.toMonoidHom (i n) = 1 := by
    obtain ⟨U,hU,hn⟩ := h.1 n
    let : CompactSpace U := isCompact_iff_compactSpace.mp hU
    exact closedHalfCharacter_eq_one_of_compact P.N P.P P.closed P.split.le_normalizer
      (i.comp U.toSubgroup.subtype)
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) ⟨n,hn⟩
  have hp : P.split.projection (i n) = 1 := P.split.projection_unipotent n
  have he : P.toParabolic.eval τ f ((n : G) * x) =
      (P.toParabolic.half.toMonoidHom (i n) : ℂ) • τ (P.split.projection (i n))
        (P.toParabolic.eval τ f x) := f.1.2 (i n) x
  rw [he,hn,hp,map_one,Units.val_one,one_smul]
  rfl

/-- A unit compact orbit mass on the diagonal gives the identity operator
on all parameters, with a single constant coefficient on every flat input. -/
theorem diagonal (P : LeviParabolic M) (h : CoveredPair P P) (hm : m P P = 1) :
    ∃ T, MeromorphicPair K.toSubgroup P P π T ∧
      ∀ z, P.Realizes P (π z) (volumes hK m P P) (T z) := by
  refine ⟨fun z => Representation.IntertwiningMap.id (P.toParabolic.ind (π z)),?_,?_⟩
  · refine ⟨1,analyticOnNhd_const,⟨0,one_ne_zero⟩,?_⟩
    intro f hf
    refine ⟨1,fun _ _ => 1,fun _ => f,fun _ => analyticOnNhd_const,fun _ => hf,?_⟩
    intro z _
    simp
  · let _ := volumes_diagonal hK m P h hm
    intro z f g
    refine ⟨fun _ => P.toParabolic.eval (π z) f g,?_,?_⟩
    · intro n
      rw [inv_one,one_mul,invariant P h]
    · intro ℓ
      refine ⟨integrable_const _,?_⟩
      rw [integral_const,probReal_univ,one_smul]
      rfl

end FlagLiftProducts

namespace Mixed.InitialPair
omit [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable {K₀ : Subgroup G} {ι : Type*}
  (E : ι → InitialPair K₀ π) (S : Set (LeviParabolic M))
  (μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1))

/-- Only repetitions of a non-diagonal pair need a comparison of
convergence domains. -/
def OverlapsAway : Prop :=
  ∀ i, (E i).src ≠ (E i).tgt →
    ∃ j, (E j).src = (E i).src ∧ (E j).tgt = (E i).tgt ∧
      ∀ l, (E l).src = (E i).src → (E l).tgt = (E i).tgt →
        (interior ((E j).U ∩ (E l).U)).Nonempty

/-- If each non-diagonal pair occurs at most once, its own chamber suffices. -/
theorem overlaps_of_unique
    (uniq : ∀ i j, (E i).src ≠ (E i).tgt → (E j).src = (E i).src →
      (E j).tgt = (E i).tgt → j = i) : OverlapsAway E := by
  intro i hi
  refine ⟨i,rfl,rfl,?_⟩
  intro j hj hj'
  rw [uniq i j hi hj hj']
  exact ⟨_,mem_interior_iff_mem_nhds.mpr (inter_mem (E i).chamber (E i).chamber)⟩

/-- Unlisted pairs require independent continuation only off the diagonal. -/
def RemainingAway : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → (¬ ∃ i, (E i).src = P ∧ (E i).tgt = Q) →
    ∃ T, MeromorphicPair K₀ P Q π T ∧ ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, P.Realizes Q (π p) (μ P Q) (T p)

/-- Enlarge every listed diagonal domain to the whole parameter space.
This permits repetitions even with disjoint original diagonal domains. -/
theorem assembleAway [Finite ι]
    (closed : IsClosed (M : Set G)) (smooth : ∀ p, IsSmooth (π p))
    (flat : ∀ i, (E i).src.HasFlatExtensions K₀ π)
    (iw : ∀ i, ∀ g : G, ∃ a ∈ (E i).tgt.P, ∃ t ∈ K₀, g = a * t)
    (src : ∀ i, (E i).src ∈ S)
    (meas : ∀ i, (E i).volume = μ (E i).src (E i).tgt)
    (diag : ∀ P ∈ S, ∃ T, MeromorphicPair K₀ P P π T ∧
      ∀ z, P.Realizes P (π z) (μ P P) (T z))
    (overlap : OverlapsAway E) (rest : RemainingAway E S μ) :
    ∃ J : ∀ p, SameLeviFamily M (π p), SameLeviFamily.MeromorphicOn K₀ S π J ∧
      SameLeviFamily.RealizesOn S π μ J ∧ ∀ i, (E i).Fits J := by
  let U (i : ι) := if (E i).src = (E i).tgt then Set.univ else (E i).U
  have sub (i : ι) : (E i).U ⊆ U i := by
    unfold U
    split
    · exact Set.subset_univ _
    · exact Set.Subset.rfl
  let F (i : ι) : InitialPair K₀ π := { E i with
    U := U i
    chamber := Filter.mem_of_superset (E i).chamber (sub i)
    initial := by
      unfold U
      split
      · next hi =>
          rw [meas i, ← hi]
          obtain ⟨T,hT,h⟩ := diag _ (src i)
          exact ⟨T,hT,fun z _ => h z⟩
      · exact (E i).initial }
  have ov : Overlaps F := by
    intro i
    by_cases hi : (E i).src = (E i).tgt
    · refine ⟨i,rfl,rfl,?_⟩
      intro l _ _
      change (interior (U i ∩ U l)).Nonempty
      rw [show U i = Set.univ from ite_eq_left hi, Set.univ_inter]
      exact ⟨_,mem_interior_iff_mem_nhds.mpr (F l).chamber⟩
    · obtain ⟨j,hj,hj',h⟩ := overlap i hi
      refine ⟨j,hj,hj',fun l hl hl' => ?_⟩
      exact (h l hl hl').mono (interior_mono (Set.inter_subset_inter (sub j) (sub l)))
  have rem : Remaining F S μ := by
    intro P hP Q hQ miss
    by_cases h : P = Q
    · subst Q
      obtain ⟨T,hT,hr⟩ := diag P hP
      exact ⟨T,hT,Set.univ,isOpen_univ,Set.univ_nonempty,fun z _ => hr z⟩
    · exact rest P hP Q hQ h miss
  obtain ⟨J,hJ,hr,hf⟩ := assemble F S μ closed smooth flat iw meas ov rem
  exact ⟨J,hJ,hr,fun i z hz => hf i z (sub i hz)⟩

end Mixed.InitialPair
end Langlands.Endoscopy.CoTempered.MainDiagram
