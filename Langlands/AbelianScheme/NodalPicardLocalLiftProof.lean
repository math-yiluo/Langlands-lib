import Langlands.AbelianScheme.NodalPicardLocalLiftStatement
import Langlands.AbelianScheme.NodalPicardLocalLift.CocycleDescent
import Langlands.AbelianScheme.NodalPicardLocalLift.NodeFreeLocus
import Langlands.AbelianScheme.NodalPicardLocalLift.SemilocalFrames
import Langlands.AbelianScheme.NodalPicardNormalizationMap
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection

/-! # Zariski-local lifting of line bundles from the normalization

Frame the line bundles simultaneously over the inverse images of neighbourhoods of points of
`X ×_k T`. Shrink `T` so that, over the resulting open, each node section lies in one chosen
neighbourhood. Keep one open for each node point and cover the rest by opens away from the
nodes. Frame transitions on overlaps of distinct opens descend because sections descend
away from the nodes.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open NodalPicardLocalLift
open Langlands.AlgebraicGeometry.Picard.CocycleGluing

private def openExceptOtherNodes {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} (D : NodalNormalization p) (x : nodePoints D) : X.Opens :=
  ⟨(nodePoints D \ {x.val})ᶜ, (isClosed_subset_nodePoints D Set.sdiff_subset).isOpen_compl⟩

/-- Line bundles on the components of the normalization of a nodal curve lift Zariski locally
on the base. -/
theorem nodalPicardLocalLift : NodalPicardLocalLiftStatement.{u} := by
  intro k _ X p D T L t
  classical
  let Lₜ (i : Fin D.numComponents) : (pullback (D.c i) T.hom).Modules :=
    (fromSkeleton _).obj (L i).val
  choose W hW e he using fun y ↦ exists_frames_preimage (fun i ↦ D.baseChange i T)
    (fun i ↦ isFinite_baseChange D i T) Lₜ (fun i ↦ (L i).isInvertible) y
  -- Choose a rational section for each node point and shrink the base along all of them.
  choose r hr using fun x : nodePoints D ↦ x.property
  let σ (S : Over (Spec (.of k))) (x : nodePoints D) :=
    sectionBaseChange p (nodeSection D (r x)) (nodeSection_comp D (r x)) S
  let B (x : nodePoints D) := W (σ T x t)
  have : Finite (nodePoints D) := (finite_nodePoints D).to_subtype
  let U : T.left.Opens := ⨅ x, σ T x ⁻¹ᵁ B x
  have ht : t ∈ U := by
    change t ∈ ⨅ x, σ T x ⁻¹ᵁ B x
    rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun x ↦ hW (σ T x t)
  let U' := Over.mk (U.ι ≫ T.hom)
  let a : U' ⟶ T := Over.homMk U.ι rfl
  let Y := pullback p U'.hom
  let q := pullback.fst p U'.hom
  let j := baseChangeMap p a
  let ν (i : Fin D.numComponents) := D.baseChange i U'
  let jᵢ (i : Fin D.numComponents) := baseChangeMap (D.c i) a
  let Lᵤ i := (Scheme.Modules.pullback (jᵢ i)).obj (Lₜ i)
  let Y₀ := baseChangeNodeFree D U'
  let O : nodePoints D ⊕ ↥Y → Y.Opens
    | .inl x => j ⁻¹ᵁ B x ⊓ q ⁻¹ᵁ openExceptOtherNodes D x
    | .inr y => j ⁻¹ᵁ W (j y) ⊓ Y₀
  have hO : (⨆ b, O b) = ⊤ := by
    apply top_unique
    intro y _
    apply Opens.mem_iSup.mpr
    by_cases hy : q y ∈ nodePoints D
    · let x : nodePoints D := ⟨q y, hy⟩
      refine ⟨Sum.inl x, ?_⟩
      change j y ∈ B x ∧ q y ∈ openExceptOtherNodes D x
      constructor
      · let u : U := pullback.snd p U'.hom y
        have hσ : σ U' x u = y :=
          sectionBaseChange_apply_of_fst_eq (nodeSection_comp D (r x)) U' (hr x).symm
        have hcomp : σ U' x ≫ j = U.ι ≫ σ T x :=
          sectionBaseChange_comp_baseChangeMap p _ _ a
        have hj : j y = σ T x (U.ι u) := calc
          j y = j (σ U' x u) := congrArg (fun z : ↥Y ↦ j z) hσ.symm
          _ = σ T x (U.ι u) := by
            change (σ U' x ≫ j) u = (U.ι ≫ σ T x) u
            exact congrArg (fun f : U'.left ⟶ pullback p T.hom ↦ f u) hcomp
        rw [hj]
        exact iInf_le (fun z ↦ σ T z ⁻¹ᵁ B z) x u.property
      · exact fun h ↦ h.2 rfl
    · exact ⟨Sum.inr y, hW (j y), hy⟩
  have hOverlap : ∀ b b', b ≠ b' → O b ⊓ O b' ≤ Y₀ := by
    rintro (x | x) (z | z) hne
    · intro y hy hn
      have hx : q y = x.val := by
        by_contra h
        exact hy.1.2 ⟨hn, Set.notMem_singleton_iff.mpr h⟩
      have hz : q y = z.val := by
        by_contra h
        exact hy.2.2 ⟨hn, Set.notMem_singleton_iff.mpr h⟩
      exact hne (congrArg Sum.inl (Subtype.ext (hx.symm.trans hz)))
    · exact inf_le_right.trans inf_le_right
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_left.trans inf_le_right
  have hFrame (i : Fin D.numComponents) (V : Y.Opens) (z : ↥(pullback p T.hom))
      (hV : V ≤ j ⁻¹ᵁ W z) :
      ∃ s : Γ(Lᵤ i, ν i ⁻¹ᵁ V), Scheme.Modules.IsFrameOn s (ν i ⁻¹ᵁ V) := by
    have hle : ν i ⁻¹ᵁ V ≤ jᵢ i ⁻¹ᵁ (D.baseChange i T ⁻¹ᵁ W z) := by
      rw [← Scheme.Hom.comp_preimage, D.baseChangeMap_comp_baseChange i a,
        Scheme.Hom.comp_preimage]
      exact (ν i).preimage_mono hV
    have h := Scheme.Modules.IsFrameOn.pullbackLocalSection (jᵢ i) (he z i)
    exact ⟨_, (h.map (homOfLE hle)).mono hle⟩
  have hFrames (i : Fin D.numComponents) (b : nodePoints D ⊕ ↥Y) :
      ∃ s : Γ(Lᵤ i, ν i ⁻¹ᵁ O b), Scheme.Modules.IsFrameOn s (ν i ⁻¹ᵁ O b) := by
    cases b with
    | inl x => exact hFrame i _ (σ T x t) inf_le_left
    | inr y => exact hFrame i _ (j y) inf_le_left
  choose s hs using hFrames
  obtain ⟨g, hg, hPull⟩ := exists_cocycle_pullback_iso ν Lᵤ Y₀ O s hs
    (fun _ h ↦ bijective_app_baseChange D U' h) hO hOverlap
  have : SheafOfModules.IsInvertible.{u,u,u} (glued g) :=
    (Langlands.AlgebraicGeometry.Picard.isLocallyFreeRankOne_iff_isInvertible _).1
      (isLocallyFreeRankOne_glued g hO hg)
  refine ⟨U, ht, Scheme.Pic.mk (glued g), fun i ↦ ?_⟩
  apply Scheme.Pic.ext
  rw [Scheme.Pic.val_map, Scheme.Pic.val_map, Scheme.Pic.val_mk]
  obtain ⟨iso⟩ := hPull i
  exact congr_toSkeleton_of_iso
    ((Scheme.Modules.pullback (ν i)).mapIso (fromSkeletonToSkeletonIso (glued g)) ≪≫ iso)

end Langlands.AbelianScheme
