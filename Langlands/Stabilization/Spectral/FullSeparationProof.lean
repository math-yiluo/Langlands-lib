import Langlands.Stabilization.Spectral.FullSeparation
import Langlands.Stabilization.Spectral.CountedSeparationProof
import Langlands.Stabilization.Spectral.LeviHeightActionProof
import Langlands.Stabilization.Spectral.LeviWeylCountProof
import Langlands.Stabilization.Spectral.ProperFinitenessProof
import Langlands.Stabilization.Spectral.InvariantSupportProof
import Langlands.Stabilization.Spectral.GeometricSelectionProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTermsProof
import Langlands.TraceFormula.Ordinary.HeckeSlices
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Global.AdelicIntertwiningNormalizedLevi

/-! # Full fixed-radius expansion by invariant pairs -/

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

universe u w z

/-- The compact away subgroup for the empty exceptional set imposes
uniform integrality on the local level family. -/
theorem AdelicLevels.isRestrictedLevel {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] (L : AdelicLevels F G) :
    IsRestrictedLevel (G := G) L.L := by
  refine ⟨L.compact, ?_, L.eventual⟩
  let K := CanonicalSelectedTrace.outside (G := G) L.L ∅
  let C := K.map (finite F G).toMonoidHom
  have hc : IsCompact (C : Set (FiniteAdelicGroupPoints F G)) :=
    (compact_outside L ∅).image (finite F G).continuous
  apply isUniformlyIntegral_of_le_finiteLocalImage hc
  intro v k hk
  let g := ofPlace F G (.inr v) k
  have he : ofFinite F G (finite F G g) = g :=
    ofFinite_finite_of_atPlace_inl fun w => atPlace_ofPlace_of_ne F G _ _ (by simp) k
  have hg : g ∈ K := by
    refine ⟨?_, fun w hw => (Finset.notMem_empty w hw).elim, fun w _ => ?_⟩
    · rw [← he, infinite_ofFinite]
    · by_cases hw : w = v
      · subst w
        rw [show atPlace F G (.inr v) g = k from atPlace_ofPlace_same F G _ k]
        exact hk
      · rw [show atPlace F G (.inr w) g = 1 from atPlace_ofPlace_of_ne F G _ _ (by simpa) k]
        exact (L.L w).one_mem
  refine ⟨finite F G g, ⟨g, hg, rfl⟩, ?_⟩
  change atPlace F G (.inr v) (ofFinite F G (finite F G g)) = k
  rw [he]
  exact atPlace_ofPlace_same F G _ k

set_option maxHeartbeats 5500000 in
/-- Use all Hecke labels for the estimates and keep just the invariant pairs
in the absolutely convergent expansion. -/
theorem fullSeparation : FullSeparationStatement.{u,w,z} := by
  intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R
  let h : ProperInputs.{w} := ⟨leviHeightAction, inducedRealization, inducedTransfer, standardTerms⟩
  obtain ⟨hm, hn⟩ := properFiniteness R
  have hn' := hn leviWeylCount
  let m := Fintype.ofFinite κ
  let n := fun l => Fintype.ofFinite (RegularClass (R.levi l))
  refine ⟨nonempty_slice B, h, m, n, ?_⟩
  intro S C R₀ R₁ L V K hθK hωK J f htest label labels pairs radius s P
  have hL := L.isRestrictedLevel
  obtain ⟨hT, hW, hf, hs, _, hsep⟩ := countedSeparation R h S C R₀ R₁ L.L hL V
    (L.away V) (L.away_eq V) Set.univ f htest s
  have geo := geometricSelection.{0} D.hG D.hsmooth B.θ R.geometric.1 B.ω R.continuous V
  refine ⟨hT, hW, hf, hs, ?_, ?_, hsep⟩
  · intro t
    have hd : DistinctLabels labels V := by
      apply distinctLabels_of_zero_extension
      rintro ⟨i, a, ha, rfl⟩ x hx
      simp only [label, heckeLabel, awayHeckeValue, dite_eq_right hx]
    have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
      obtain ⟨e, he⟩ := R.geometric.1
      intro g hg
      rw [he]
      exact map_mem_canonicalSubgroup e hg
    have hz : ∀ l x y, P.ρP l (B.lift x) y = y := fun l x =>
      (inducedSlice (R.P l)).2 (R.source h l) _ (B.lift_mem x)
        (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
    have isTest : IsAdelicTestFunction F G (f t) := by
      obtain ⟨a, b, ha, hb, he⟩ := htest t
      rw [he]
      exact (restrictedSlice characterTranslate levelSelectedTranslateEstimate S s.val L.L hL V
        a b ha hb).2.1
    obtain ⟨ht, hb⟩ := traceable_and_labelTraceBound B L.L V hd (compact_outside L V)
      L.eventual P hθ hz R₀ R₁ ⟨f t, isTest⟩
    obtain ⟨hv, he⟩ := invariantSupport D.hsmooth L.L hL V B (compact_outside L V) hθK
      (fun g hg => (geo.1 g).mpr hg) hωK P (hf t)
    refine ⟨hb, ht, fun j hj => (hv j hj).2, ?_⟩
    have hsub : label '' pairs ⊆ labels := Set.image_mono (Set.subset_univ _)
    have hb' : LabelTraceBound (label '' pairs) L.L V B P (hf t) := by
      refine ⟨fun j hj => hb.1 j (hsub hj), ?_⟩
      have hsum := hb.2.comp_injective (Set.inclusion_injective hsub)
      exact hsum
    have heq : {j ∈ labels | IsInvariantLabel V B.θ B.ω j} = label '' pairs := by
      ext j
      constructor
      · rintro ⟨⟨a, _, rfl⟩, ha⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, Set.mem_univ _, rfl⟩, ha⟩
    intro b
    rw [he labels radius b, heq]
    exact (fixedRadius D.hsmooth L.L V (L.away V) (L.away_eq V) pairs B P (hf t)).2 hb' radius b
  · intro j hj
    exact ⟨(geo.2.2 L.L hθK hωK j hj B.action B.norm_action B.a B.U B.covariance).2,
      fun i => (geo.2.2 L.L hθK hωK j hj (P.ρP i.1) (P.norm_ρP i.1) B.a (P.twistOp i)
        (P.twistCovariant_twistOp i)).2⟩

end Langlands.Stabilization.Spectral
