import Langlands.Ngo.Hitchin.ComponentFrameLevel
import Langlands.Ngo.Hitchin.ComponentRigidification
import Langlands.Ngo.Hitchin.MarkedComponentPicardRankProof
import Langlands.Ngo.Hitchin.RegularFramingRankProof
import Langlands.Ngo.Hitchin.TameInertiaNormProof
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.Hitchin.UnitInterpolation
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.Hitchin.DeltaExtensionProof

/-! # Rigidification and the numerical level for a marked component -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w
namespace Langlands.Ngo.Hitchin
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open CategoryTheory.Limits (pullback)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AbelianScheme
attribute [local instance] finite_weylGroup
set_option maxRecDepth 3000
set_option maxHeartbeats 5400000

open ComponentFrame

private theorem frameLevelOfModels {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
    {X : Over (Spec (.of k))} {C : Over X.left} {rs : C.left.Opens} {J₀ : CommGroupScheme C.left}
    {t : Spec (.of Ω) ⟶ Spec (.of k)} {p : Parameter X C (Over.mk t)} {r n : ℕ}
    (models : RegularFrameModels X rs J₀ p r) (prem : UnframedPicardPremise.{u})
    (hrank : ∀ d, n = d ↔ HasPicardAffineRank (Over.mk (projection X (Over.mk t)))
      (centralizer X J₀ p) d) : RegularFrameLevel X rs J₀ p r n := by
  refine ⟨hrank, ?_⟩
  intro x hx
  obtain ⟨_, h, hf⟩ := models x hx
  obtain ⟨⟨P⟩, ⟨R⟩⟩ := h prem
  exact ⟨R, fun d => (hrank d).trans ((hf P R).2.2 d)⟩

/-- Model construction at each regular mark and the defect level for the
fixed map attached to this component. -/
theorem componentFrameLevel : ComponentFrameLevelStatement.{u,v,w} := by
  intro k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hg Θ _ _ τ α B δ E W P _ _ _ s hs
    Jc σ h D e he J₀
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro π rs F σ₀ hπ hsm haf S a U Δ Ω _ _ b p t Y y q L A I' _ _ b' T ht hf hu
  let J := centralizer X J₀ p
  obtain ⟨_, _, _, _⟩ := toralTwistCover k R β hg X.hom τ α B
  have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
  have : Surjective π.left := twistedMap_surjective E.cover_equivariant D
  have : Etale (π.left ∣_ rs) := E.twistedCover_etale D
  have : SmoothOfRelativeDimension 1 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst t X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst t X.hom))
  have : GeometricallyConnected Y.hom := inferInstanceAs (GeometricallyConnected (pullback.fst t X.hom))
  have : IsAffineHom J.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ p.left haf
  have : Smooth J.X.hom := centralizer_smooth X J₀ p
  let H₀ := cameralLineChart s e he E h cameralDilation twistedTorusChart hs W D
  have models : RegularFrameModels X rs J₀ p (Module.finrank ℤ M) := by
    intro x hx
    have hsec := (sectionBound_of_component β hg E W s hs (Jc := Jc) e he h D A ht x hx b' hf hu).1
    have hfr := regularFramingRank k Ω X H₀ p x hx
    refine ⟨hfr.1, ?_, ?_⟩
    · intro prem
      exact ⟨prem Y J hsec, ⟨rigidifiedOfComponent β hg E W s hs (Jc := Jc) e he h D A ht x hx
        prem b' hf hu⟩⟩
    intro P' R'
    have hproj := framingProjection_of_sections hsec P' R'
    exact ⟨hproj, hfr.2 P' R' hproj⟩
  refine ⟨models, ?_⟩
  intro ev hev G hafG hsmG E' C Q j hd hp
  refine ⟨cameralPicardDefect k X β hg B E W P s F hs (W.deckSections_frame s hs)
    (W.deckSections_coord s hs) D S a σ₀ hπ (fun _ => W.twistedAction_chart E D) Ω b j hd hp, ?_⟩
  intro prem proper
  have := A.noeth
  have : IsFinite A.ν := A.normal.1
  have : AlgebraicGeometry.IsNoetherian (Over.mk t).left :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of Ω)))
  have : AlgebraicGeometry.IsNoetherian (splitCameralCover X P π p).left :=
    stacks_isNoetherian_of_locallyOfFiniteType
      ((splitCameralCover X P π p).hom ≫ projection X (Over.mk t))
  have hcurve := A.curve ht
  have := hcurve.finite
  have := hcurve.flat
  have := hcurve.presentation
  have := E'.geometricallyConnected
  have hW : IsUnit (Nat.card R.weylGroup : Ω) := by
    simpa only [map_natCast] using (weylOrderUnit k I M N R β hg).2.map (Spec.preimage t).hom
  have hi (g : L.2) (K : Type u) [Field K] [IsAlgClosed K]
      (y' : Spec (.of K) ⟶ ComponentDeck.part A.point) (hy : y' ≫ (A.deck g).asIso.hom.left = y') :
      g ^ Nat.card R.weylGroup = 1 := by
    apply Subtype.ext
    refine MarkedSplitCameralProof.fixed_pow X p π F σ₀ hπ (W.deckSections_isSplitting s hs) g.val
      ⟨K, inferInstance, inferInstance, y' ≫ A.toSplit, ?_, Set.subset_univ _⟩
    rw [Category.assoc y' A.toSplit, ← A.deck_comm g,
      ← Category.assoc y' (A.deck g).asIso.hom.left, hy]
  have hn := tameInertiaNorm Y E' A.deck C b' ((cameralRepresentation α).comp L.2.subtype) Q _ hW hi
  have hinv := cameralDeltaExtensionInvariant _ X S _ _ π rs W.group σ₀ hπ a
    R.weylGroup Θ (weylAction α) P F M (deckCharacterAction α)
  have rank := @markedComponentPicardRank.{u,v,w,u} prem proper k _ X _ _ _ I _ M N _ _ _ _ _ _
    R _ β hg Θ _ _ τ α B δ E W P _ _ s hs Jc σ h D hsm haf S a (Spec (.of Ω)) b hinv Ω _ _ (𝟙 _)
  have hlevel := (deltaGeometricPoint U.left Δ hinv).2.2 (Spec (.of Ω)) b Ω (𝟙 _)
  simp only [Category.id_comp] at rank hlevel
  obtain ⟨_, _, _, hiff, -⟩ := rank ev hev A E' C b' Q hcurve hn hf hu hd hp
  exact frameLevelOfModels models prem (fun d => (hlevel d).symm.trans (hiff d))

end Langlands.Ngo.Hitchin
