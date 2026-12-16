import Langlands.Representation.RealReductive.CayleyRefinement
import Langlands.Representation.RealReductive.CayleyRankOneCriterion
import Langlands.Representation.RealReductive.CuspidalStagesConstruction

/-! # Removing the central split exponent in discrete series induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P S : ParabolicPair R)

/-- Coarsening at the origin gives precisely the ambient split center. -/
theorem hasCentralSplitPart_coarseningAt_zero : (S.coarseningAt 0).HasCentralSplitPart := by
  refine le_antisymm ?_ (S.coarseningAt 0).lieSplitComponent_le_splitLiePart
  intro X hX
  have hx := (S.coarseningAt 0).mem_splitLiePart.mp hX
  exact R.mem_lieSplitComponent_iff_commute.mpr
    ⟨(S.coarseningAt 0).dagger_eq _ hx,fun Y => hx.2 Y Y.prop (Commute.zero_left _)⟩

/-- Cuspidality passes to the parabolic pair in the zero Levi. -/
theorem isCuspidal_zeroLeviParabolic (hle : P.splitPart ≤ S.splitPart) (hc : S.IsCuspidal) :
    (P.zeroLeviParabolic S hle).IsCuspidal :=
  S.isCuspidal_toUnitsEquiv _ (P.zeroLeviParabolicCoefficientEquiv S hle).symm
    (fun _ => rfl) P.zeroLevi_dagger.symm hc

theorem connectedSpace_zeroLeviSubgroup_of_centralSplitPart [ConnectedSpace G]
    (h : P.HasCentralSplitPart) : ConnectedSpace P.zeroLeviSubgroup := by
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨e,_⟩ := ((splitComponentProduct A G R).2.2 hI).1.2
  have : ConnectedSpace (R.zeroGroup × R.splitComponent) :=
    e.toHomeomorph.connectedSpace_iff.mpr inferInstance
  have : ConnectedSpace R.zeroGroup := Function.Surjective.connectedSpace
    (f := Prod.fst (β := R.splitComponent)) (fun x => ⟨(x,1),rfl⟩) continuous_fst
  have hP := P.leviSubgroup_eq_top_of_splitLiePart_eq hI h
  exact (P.fullLeviZeroGroupEquiv hP).toHomeomorph.connectedSpace_iff.mp inferInstance

variable (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

/-- An irreducible induction of discrete series gives a fine singleton even
when the ambient group is only assumed of inner type. -/
theorem hasFineInductionSum_one (hI : R.IsInnerType) (hc : S.IsCuspidal)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hi : (S.normalizedInduction σ ν).IsIrreducible) : S.HasFineInductionSum σ ν 1 := by
  have hb : S.IsBasicData σ ν := ⟨hc,.inl hd⟩
  exact ⟨fun _ => S,fun _ => σ,fun _ => ν,S.isUnitary_normalizedInduction σ ν hI hb.isUnitary hν,
    ⟨fun _ => LinearIsometry.id,fun _ => ⟨hi,fun _ _ => rfl⟩,
      fun _ _ h => (h (Subsingleton.elim _ _)).elim,fun x => ⟨fun _ => x,Fin.sum_univ_one _⟩⟩,
    fun _ => ⟨⟨hb,.inl hd⟩,hν⟩⟩

set_option maxHeartbeats 1000000 in
/-- The single-wall criterion gives a fine sum of length two. -/
theorem hasFineInductionSum_two_of_isReducing [ConnectedSpace G]
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (ht : ∃ D : S.RankOneCayleyChart, D.IsReducing σ ν) : S.HasFineInductionSum σ ν 2 := by
  obtain ⟨rfl,hw⟩ := (S.exists_isReducing_iff σ ν hd).mp ht
  obtain ⟨hb,τ,hs,hf⟩ := HasOnePairWallSeries.exists_fine_limits.{u,v,w,w} S σ hw hR hd
  have hI := R.isInnerType_of_connectedSpace
  have hσ : S.IsBasicData σ 0 := ⟨(S.nonempty_rankOneCayleyChart_iff.mp ⟨ht.choose⟩).1,.inl hd⟩
  obtain ⟨h₀,Q,hc,_,hQ⟩ := hb.exists_cuspidal_fullLevi hI
  let δ (a : Bool) := Q.fullLeviCoefficient hQ h₀ (τ a)
  have hδ (a : Bool) : (δ a).IsUnitary := Q.isUnitary_fullLeviCoefficient hQ h₀ (hf a).2
  let e : Fin 2 ≃ Bool := (Fintype.equivFin Bool).symm
  refine ⟨fun _ => Q,fun a => δ (e a),fun _ => 0,
    S.isUnitary_normalizedInduction σ 0 hI hσ.isUnitary (fun _ => rfl),?_,?_⟩
  · refine (hs.reindex e).of_summandIsometries
      (fun a => (Q.fullLeviInductionEquiv (δ (e a)) 0 hQ (hδ (e a))).symm) ?_
    intro a g x
    exact Q.fullLeviInductionEquiv_symm_action (δ (e a)) 0 hQ (hδ (e a)) ((R.fullSliceEquiv h₀).symm g) x
  · intro a
    have hl := Q.isFineLimit_fullLeviCoefficient hQ h₀ (hf (e a)).1
    exact ⟨⟨⟨hc,.inr ⟨hl.1,hδ (e a)⟩⟩,.inr hl⟩,fun _ => rfl⟩

theorem splitRank_pos_of_reducible (hc : S.IsCuspidal)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hr : ¬ (S.normalizedInduction σ ν).IsIrreducible) : 0 < Module.finrank ℝ S.splitPart := by
  refine Nat.pos_of_ne_zero fun he => hr ?_
  have hb : S.IsBasicData σ ν := ⟨hc,.inl hd⟩
  refine S.isIrreducible_normalizedInduction_of_fullLevi ?_ σ ν hb.isUnitary hd.1
  refine eq_top_iff.mpr fun g _ => S.mem_leviSubgroup.mpr fun H hH => ?_
  rw [Submodule.finrank_eq_zero.mp he, Submodule.mem_bot] at hH
  simp [hH]

section Central
variable (h : P.HasCentralSplitPart)

/-- The length of the fine sum is unchanged on adjoining the central character. -/
theorem hasFineInductionSum_of_centralSplitPart (hI : R.IsInnerType)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0) {n : ℕ}
    (hf : (P.zeroLeviParabolic S (h.le S)).HasFineInductionSum
      (P.zeroLeviParabolicCoefficient S (h.le S) σ) (P.zeroLeviParabolicInnerParameter S (h.le S) ν) n) :
    S.HasFineInductionSum σ ν n :=
  P.hasFineInductionSum_of_zeroLeviParabolic S (h.le S) σ ν hI hi hu hν
    (fun _ ha => (h.root_eq_zero S ha.1 P.regularElement).ge) hf
    (.inl (P.leviSubgroup_eq_top_of_splitLiePart_eq hI h))

set_option maxHeartbeats 1000000 in
/-- On a connected group the rank-one test in the norm-one group suffices
also in the presence of a central split exponent. -/
theorem reducible_and_fineInductionSum_two_of_centralSplitTest [ConnectedSpace G]
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (ht : ∃ D : (P.zeroLeviParabolic S (h.le S)).RankOneCayleyChart,
      D.IsReducing (P.zeroLeviParabolicCoefficient S (h.le S) σ)
        (P.zeroLeviParabolicInnerParameter S (h.le S) ν)) :
    ¬ (S.normalizedInduction σ ν).IsIrreducible ∧ S.HasFineInductionSum σ ν 2 ∧
      S.HasCayleyDecomposition σ ν := by
  have := P.connectedSpace_zeroLeviSubgroup_of_centralSplitPart h
  have h₂ := (P.zeroLeviParabolic S (h.le S)).hasFineInductionSum_two_of_isReducing _ _
    (P.zeroLevi_isConnectedRealPoints_of_connectedSpace hR)
    (P.zeroLeviParabolicCoefficient_discreteSeries S _ σ hd) ht
  have hf := P.hasFineInductionSum_of_centralSplitPart S σ ν h R.isInnerType_of_connectedSpace
    hd.1 hu hν h₂
  refine ⟨?_,hf,(S.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr ⟨2,hf⟩⟩
  obtain ⟨_,_,_,_,hs,_⟩ := hf
  exact hs.not_isIrreducible
end Central
end ParabolicPair

namespace RealReductiveGroup

/-- The fine induction problem on a norm-one group, restricted to reducible
inductions of positive split rank. On a connected group the single-wall case
recognized by the rank-one test is excluded. -/
def HasFineSumsAwayFromSingleWalls (R : RealReductiveGroup A G) : Prop :=
  R.zeroGroup = ⊤ → R.IsInnerType → R.toUnits.range = R.hull →
  ∀ (S : ParabolicPair R) (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual),
    S.IsCuspidal → S.zeroLevi.IsIrreducibleDiscreteSeries σ → (∀ X, (ν X).re = 0) →
    0 < Module.finrank ℝ S.splitPart → ¬ (S.normalizedInduction σ ν).IsIrreducible →
    (ConnectedSpace G → ¬ ∃ D : S.RankOneCayleyChart, D.IsReducing σ ν) →
    ∃ n, S.HasFineInductionSum σ ν n

end RealReductiveGroup

namespace ParabolicPair
variable (P S : ParabolicPair R) (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
  (ν : S.ComplexDual)

/-- For a full Levi, the norm-one group is sufficient for the whole decomposition. -/
theorem hasCayleyDecomposition_of_fineSumsAwayFromSingleWalls (h : P.HasCentralSplitPart)
    (hR : R.IsConnectedRealPoints) (hc : S.IsCuspidal)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary)
    (hν : ∀ X, (ν X).re = 0) (hf : P.zeroLevi.HasFineSumsAwayFromSingleWalls.{u,v,w}) :
    S.HasCayleyDecomposition σ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hJ := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  let Q := P.zeroLeviParabolic S (h.le S)
  let δ := P.zeroLeviParabolicCoefficient S (h.le S) σ
  let η := P.zeroLeviParabolicInnerParameter S (h.le S) ν
  have hQ : Q.IsCuspidal := P.isCuspidal_zeroLeviParabolic S _ hc
  have hδ : Q.zeroLevi.IsIrreducibleDiscreteSeries δ := P.zeroLeviParabolicCoefficient_discreteSeries S _ σ hd
  have hη : ∀ X, (η X).re = 0 := fun X => hν (Submodule.inclusion inf_le_left X)
  suffices hsum : ∃ n, Q.HasFineInductionSum δ η n by
    obtain ⟨n,hn⟩ := hsum
    exact (S.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
      ⟨n,P.hasFineInductionSum_of_centralSplitPart S σ ν h hI hd.1 hu hν hn⟩
  by_cases hi : (Q.normalizedInduction δ η).IsIrreducible
  · exact ⟨1,Q.hasFineInductionSum_one δ η hJ hQ hδ hη hi⟩
  by_cases ht : ConnectedSpace P.zeroLeviSubgroup ∧ ∃ D : Q.RankOneCayleyChart, D.IsReducing δ η
  · have := ht.1
    exact ⟨2,Q.hasFineInductionSum_two_of_isReducing δ η
      (P.zeroLevi_isConnectedRealPoints_of_connectedSpace hR) hδ ht.2⟩
  exact hf P.zeroLevi_zeroGroup_eq_top hJ (P.zeroLevi_range_eq_hull hR) Q δ η hQ hδ hη
    (Q.splitRank_pos_of_reducible δ η hQ hδ hi) hi (fun hconn htest => ht ⟨hconn,htest⟩)

end ParabolicPair

/-- Reduction to norm-one groups of full real points. No algebraic connectedness
of the character-square hull is required. -/
theorem discreteSeriesInductionCayleyDecomposition_of_normOne
    (hf : ∀ (B : Type u) [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
      [TopologicalSpace B] [IsModuleTopology ℝ B] (H : Type v) [Group H]
      [TopologicalSpace H] [IsTopologicalGroup H] (T : RealReductiveGroup B H) (P : ParabolicPair T),
      T.IsConnectedRealPoints → P.HasCentralSplitPart → P.zeroLevi.HasFineSumsAwayFromSingleWalls.{u,v,w}) :
    DiscreteSeriesInductionCayleyDecompositionStatement.{u,v,w} := by
  intro B _ _ _ _ _ H _ _ _ T S σ ν hR hc hd hu hν
  have h := S.hasCentralSplitPart_coarseningAt_zero
  exact (S.coarseningAt 0).hasCayleyDecomposition_of_fineSumsAwayFromSingleWalls S σ ν h hR hc hd hu hν
    (hf B H T _ hR h)

end Langlands.RealReductive
