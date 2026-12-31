import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes
import Langlands.AnthropicFLT.P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.Mathlib.Topology.KrullDimension

/-! # Affine overlaps on smooth curves -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry (componentScheme componentι componentOpenCover)
open P2MW.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral.S17A0
  (isIntegral_of_smooth_of_connectedSpace)

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

lemma separated_source (p : X ⟶ Y) [IsSeparated p] [Y.IsSeparated] : X.IsSeparated := by
  constructor
  rw [← terminal.comp_from p]
  infer_instance

private lemma local_intersection [IsIntegral X] [NoetherianSpace X] [X.IsSeparated]
    (hdim : topologicalKrullDim X ≤ 1) (A : X.Opens) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen (A ⊓ V) := by
  by_cases hx : x ∈ A
  · obtain ⟨V, hV, hv, h⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨V, hv, hV, by rw [inf_eq_right.mpr (show V ≤ A from h)]; exact hV⟩
  rcases (A : Set X).eq_empty_or_nonempty with hA | ⟨a, ha⟩
  · obtain ⟨V, hV, hv, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
    have h : A = ⊥ := Opens.ext hA
    exact ⟨V, hv, hV, by rw [h, bot_inf_eq]; exact isAffineOpen_bot X⟩
  obtain ⟨W, hW, hw, hwa⟩ := exists_isAffineOpen_mem_and_subset (show a ∈ A from ha)
  have hn : (W : Set X).Nonempty := ⟨a, hw⟩
  have hf : ((A : Set X) \ W).Finite :=
    (W.isOpen.finite_compl_of_topologicalKrullDim_le_one hdim hn).subset (fun _ h => h.2)
  have hc : IsClosed ((A : Set X) \ W) := by
    have he : ((A : Set X) \ W) = ⋃ y ∈ ((A : Set X) \ W), ({y} : Set X) := by ext; simp
    rw [he]
    exact hf.isClosed_biUnion fun y hy => W.isOpen.isClosed_singleton_of_mem_compl hdim hn hy.2
  let O : X.Opens := ⟨_, hc.isOpen_compl⟩
  obtain ⟨V, hV, hv, hvo⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ O from fun h => hx h.1)
  have he : A ⊓ V = W ⊓ V := by
    ext y
    exact ⟨fun h => ⟨Classical.byContradiction fun h' => hvo h.2 ⟨h.1, h'⟩, h.2⟩,
      fun h => ⟨hwa h.1, h.2⟩⟩
  exact ⟨V, hv, hV, he.symm ▸ hW.inf hV⟩

private lemma affine_inclusion [IsIntegral X] [NoetherianSpace X] [X.IsSeparated]
    (hdim : topologicalKrullDim X ≤ 1) (j : Y ⟶ X) [IsOpenImmersion j] : IsAffineHom j := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨V, hv, hV, hi⟩ := local_intersection hdim j.opensRange x
  refine ⟨V, hv, hV, ?_⟩
  rwa [← j.isAffineOpen_iff_of_isOpenImmersion, j.image_preimage_eq_opensRange_inf]

/-- Any open immersion into a separated Noetherian smooth curve is affine. -/
lemma affine_open_immersion (p : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p]
    [X.IsSeparated] [IsNoetherian X] (j : Y ⟶ X) [IsOpenImmersion j] : IsAffineHom j := by
  apply IsZariskiLocalAtTarget.of_openCover (componentOpenCover X)
  intro c
  let D := componentScheme X c
  let v : D ⟶ X := componentι X c
  have : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (componentι X c))
  have : D.IsSeparated := separated_source v
  have : ConnectedSpace D := inferInstanceAs (ConnectedSpace (componentScheme X c))
  have : NoetherianSpace D := v.isOpenEmbedding.isInducing.noetherianSpace
  have : SmoothOfRelativeDimension 1 (v ≫ p) := smoothOfRelativeDimension_comp (n := 0) (m := 1) v p
  have : Smooth (v ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral D := isIntegral_of_smooth_of_connectedSpace (v ≫ p)
  have dim : topologicalKrullDim D ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (v ≫ p) 1
  exact affine_inclusion dim (pullback.snd j v)

lemma curve_intersection (p : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p]
    [X.IsSeparated] [IsNoetherian X] (A : X.Opens) (B : X.affineOpens) : IsAffineOpen (A ⊓ B.1) := by
  have : IsAffineHom A.ι := affine_open_immersion p A.ι
  have h := A.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (B.2.preimage A.ι)
  rwa [A.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h

end Langlands.Ngo.Hitchin.ReductionLifting
