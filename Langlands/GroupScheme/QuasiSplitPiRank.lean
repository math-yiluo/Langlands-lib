import Langlands.GroupScheme.QuasiSplitPiRankStatement
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Reductive.QuasiSplitProduct
import Langlands.GroupScheme.Torus.Products

/-! # Adding split ranks in finite products -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k]
variable {G H A B : GroupScheme (Spec (CommRingCat.of k))}

namespace ProductRank

/-- The product of two closed subgroup embeddings is closed. -/
theorem closed {i : A ⟶ G} {j : B ⟶ H} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j) :
    IsClosedSubgroup (i ⊗ₘ j) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsClosedImmersion j.hom.hom.left := hj
  change IsClosedImmersion (i.hom.hom ⊗ₘ j.hom.hom).left
  exact ImageGeneration.isClosedImmersion_tensorHom_left _ _

/-- For split tori, concatenate the two splitting index sets. -/
theorem tori (hA : IsSplitTorus A) (hB : IsSplitTorus B) :
    splitRank (A ⊗ B) = splitRank A + splitRank B := by
  obtain ⟨I, _, ⟨e⟩⟩ := hA
  obtain ⟨J, _, ⟨f⟩⟩ := hB
  rw [splitRank_eq_of_splitIso (I ⊕ J) ((e ⊗ᵢ f) ≪≫ splitTorus.prodIso I J),
    splitRank_eq_of_splitIso I e, splitRank_eq_of_splitIso J f, Nat.card_sum, Nat.cast_add]

/-- A split torus in the product embeds into the product of the split
    subtori obtained from its projections. -/
theorem upper [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] :
    splitRank (G ⊗ H) ≤ splitRank G + splitRank H := by
  refine iSup_le fun I => iSup_le fun _ => iSup_le fun t => iSup_le fun ht => ?_
  have hT : IsSplitTorus (splitTorus (Spec (CommRingCat.of k)) I) := isSplitTorus_splitTorus I
  obtain ⟨A, f, i, hi, hf, _⟩ := hT.exists_factor_isSplitSubtorus' (t ≫ fst G H)
  obtain ⟨B, g, j, hj, hg, _⟩ := hT.exists_factor_isSplitSubtorus' (t ≫ snd G H)
  have he : lift f g ≫ (i ⊗ₘ j) = t := by
    rw [lift_map, hf, hg, ← comp_lift, lift_fst_snd, Category.comp_id]
  have hfg : IsClosedSubgroup (lift f g) :=
    IsClosedSubgroup.of_comp (closed hi.2 hj.2) (by rwa [he])
  rw [← splitRank_splitTorus (k := k) I]
  refine (splitRank_le_of_isClosedSubgroup _ hfg).trans ?_
  rw [tori hi.1 hj.1]
  exact add_le_add (splitRank_le_of_isClosedSubgroup i hi.2) (splitRank_le_of_isClosedSubgroup j hj.2)

/-- A maximal split torus has the same split rank as the ambient group. -/
theorem maximal {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) : splitRank T.toGrp = splitRank G := by
  obtain ⟨I, _, ⟨e⟩⟩ := hi.isSplitSubtorus.1
  exact (splitRank_eq_of_splitIso I e).trans ((maximalSplitTorusConjugacy k G hG).2 T i hi I e)

/-- Split tori are quasi-split since the centralizer of the identity
    homomorphism is the entire torus. -/
theorem quasiSplit_torus {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsSplitTorus T.toGrp) :
    IsQuasiSplit T.toGrp := by
  apply hT.isQuasiSplit_of_torusCentralizer hT.isConnectedReductive (𝟙 _) (𝟙 _) _ hT.isTorus
  refine ⟨?_, le_antisymm (range_le_torusCentralizer _) ?_⟩
  · change Mono (𝟙 T.X)
    infer_instance
  · rw [SubgroupFunctor.range_id]
    exact fun _ _ _ => Subgroup.mem_top _

end ProductRank

/-- Split rank is additive for the direct product of connected reductive groups. -/
theorem splitRank_tensor (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) :
    splitRank (G ⊗ H) = splitRank G + splitRank H := by
  have := hG.isAffineHom
  have := hH.isAffineHom
  have := hG.smooth
  have := hH.smooth
  refine le_antisymm ProductRank.upper ?_
  obtain ⟨_, i, hi⟩ := exists_maximalSplitTorus G
  obtain ⟨_, j, hj⟩ := exists_maximalSplitTorus H
  rw [← ProductRank.maximal hG hi, ← ProductRank.maximal hH hj,
    ← ProductRank.tori hi.isSplitSubtorus.1 hj.isSplitSubtorus.1]
  exact splitRank_le_of_isClosedSubgroup _ (ProductRank.closed hi.isSplitSubtorus.2 hj.isSplitSubtorus.2)

/-- Induct by adjoining one factor, starting with the torus of rank zero. -/
theorem quasiSplitPiRank : QuasiSplitPiRankStatement.{u} := by
  intro k _ I _
  refine Fintype.induction_empty_option (P := fun J _ =>
    ∀ C : J → GroupScheme (Spec (CommRingCat.of k)), (∀ t, IsQuasiSplit (C t)) →
      IsQuasiSplit (pi C) ∧ splitRank (pi C) = ∑ t, splitRank (C t)) ?_ ?_ ?_ I
  · intro α β _ e ih C hC
    let := Fintype.ofEquiv β e.symm
    obtain ⟨hq, hr⟩ := ih (fun t => C (e t)) (fun t => hC (e t))
    refine ⟨hq.of_iso (piEquivIso e C).symm, ?_⟩
    rw [← splitRank_eq_of_iso (piEquivIso e C), hr]
    exact Equiv.sum_comp e (fun t => splitRank (C t))
  · intro C _
    refine ⟨IsQuasiSplit.of_iso (piEmptyIso C) ?_, ?_⟩
    · exact ProductRank.quasiSplit_torus (T := splitTorus.commGroupScheme _ PEmpty)
        (isSplitTorus_splitTorus PEmpty)
    · rw [splitRank_eq_of_iso (piEmptyIso C), splitRank_splitTorus]
      simp
  · intro α _ ih C hC
    obtain ⟨hq, hr⟩ := ih (fun t => C (some t)) (fun t => hC (some t))
    refine ⟨((hC none).tensor hq).of_iso (piOptionIso C), ?_⟩
    rw [splitRank_eq_of_iso (piOptionIso C),
      splitRank_tensor (hC none).isConnectedReductive hq.isConnectedReductive, hr, Fintype.sum_option]

end Langlands.GroupScheme
