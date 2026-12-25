import Langlands.Stabilization.Global.HeckeLevels
import Langlands.Stabilization.Global.HeckeVisibility

/-! # Uniform exhaustion of the global Hecke module by finite levels -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global

namespace HeckeData
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] (D : HeckeData F G)
  (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))

/-- The level spaces increase, since the outside subgroups decrease. -/
theorem atLevel_mono : Monotone (D.atLevel L) := by
  intro S T h f hf
  exact ⟨hf.1, fun k hk => hf.2 k (outside_antitone (G := G) L h hk)⟩

/-- With a fixed Hecke bound the threshold only depends on its level subgroup. -/
theorem eventually_bounded_atLevel (h : D.CompatibleLevels L) (b : D.Bound) :
    ∀ᶠ T in atTop, (∀ k ∈ outside (G := G) L T, finite F G k ∈ b.level) ∧
      ∀ f ∈ D.space, D.HasBound b f → f ∈ D.atLevel L T := by
  obtain ⟨S, hS⟩ := h
  have ho := b.level.isOpen.preimage (finite F G).continuous
  have h1 : (1 : AdelicGroupPoints F G) ∈
      finite F G ⁻¹' (b.level : Set (FiniteAdelicGroupPoints F G)) := by
    change finite F G 1 ∈ b.level
    rw [map_one]
    exact b.level.one_mem
  obtain ⟨W, hw⟩ := eventually_atTop.mp (Ordinary.Spectral.eventually_away_mem
    (D.compact_finite.image (ofFinite F G).continuous) ho h1)
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop W.toRight] with T hT hW
  have he (k) (hk : k ∈ outside (G := G) L T) : ofFinite F G (finite F G k) = k := by
    rw [ofFinite_eq_pair, ← hk.1, pair_projections]
  have hm (k) (hk : k ∈ outside (G := G) L T) : finite F G k ∈ b.level := by
    apply hw (Finset.univ.disjSum T) (Finset.subset_disjSum.mpr ⟨Finset.subset_univ _, hW⟩) k
    · exact ⟨_, hS k (outside_antitone (G := G) L hT hk), he k hk⟩
    · rw [Langlands.TraceFormula.Ordinary.awaySubgroup_eq_awayPoints]
      exact outside_le_awayPoints F G L T hk
  refine ⟨hm, fun f hf hb => ⟨hf, fun k hk x => ?_⟩⟩
  have hl := hb.2.2.1 _ (hm k hk) x
  have hr := hb.2.2.2 _ (hm k hk) x
  rw [he k hk] at hl hr
  exact ⟨hl, hr⟩

/-- Every test of the Hecke module lies in some level space. -/
theorem exists_atLevel (h : D.CompatibleLevels L) {f} (hf : f ∈ D.space) :
    ∃ S, f ∈ D.atLevel L S := by
  obtain ⟨b, hb⟩ := hf.2.2.2
  obtain ⟨S, -, hS⟩ := (D.eventually_bounded_atLevel L h b).exists
  exact ⟨S, hS f hf hb⟩

end HeckeData

theorem heckeLevels : HeckeLevelsStatement := by
  intro F _ _ G _ D L h
  refine ⟨D.atLevel_mono L, ?_, ?_, ?_, ?_⟩
  · intro b V
    obtain ⟨W, hw⟩ := eventually_atTop.mp (D.eventually_bounded_atLevel L h b)
    exact ⟨V ∪ W, Finset.subset_union_left,
      fun T hT => hw T (Finset.subset_union_right.trans hT)⟩
  · refine le_antisymm (iSup_le fun _ _ hf => hf.1) ?_
    intro f hf
    obtain ⟨S, hS⟩ := D.exists_atLevel L h hf
    exact le_iSup (D.atLevel L) S hS
  · intro σ
    refine le_antisymm (iSup_le fun _ => inf_le_right) ?_
    intro f hf
    obtain ⟨S, hS⟩ := D.exists_atLevel L h hf.1
    exact le_iSup (fun T => D.atLevel L T ⊓ D.symmetric σ) S ⟨hS, hf⟩
  · refine le_antisymm (fun _ hf => hf.1) ?_
    intro f hf
    refine ⟨hf, fun v x y e t => congrArg f (ext_atPlace F G ?_)⟩
    intro w
    by_cases hw : w = v
    · subst w
      exact e
    · exact t w hw

end Langlands.Stabilization.Global
