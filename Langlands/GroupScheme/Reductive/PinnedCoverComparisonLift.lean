import Langlands.GroupScheme.Reductive.PinnedCoverModel
import Langlands.GroupScheme.Reductive.CentralLiftDescent
import Langlands.GroupScheme.Reductive.PinnedComparisonLocalLabels
import Langlands.GroupScheme.Reductive.AffinePinnedFppfExistence
import Langlands.GroupScheme.Reductive.AffinePinnedIsomorphismTheoremProof

/-! # Lifting comparisons of pinned models to their simply connected cover models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace CentralLift

/-- A lift after base change along a composite `r ≫ f`, `r ≫ g` gives a lift of the iterated
base change along `r`: the two are identified by the canonical composite base-change
isomorphisms. -/
theorem hasLift_baseChange_of_comp {S₁ S₂ T V : Scheme.{u}} {C₁ G₁ : GroupScheme S₁}
    {C₂ G₂ : GroupScheme S₂} (f : T ⟶ S₁) (g : T ⟶ S₂) (π₁ : C₁ ⟶ G₁) (π₂ : C₂ ⟶ G₂)
    (e : (baseChange f).obj G₁ ≅ (baseChange g).obj G₂) (r : V ⟶ T)
    (h : HasLift ((baseChange (r ≫ f)).map π₁) ((baseChange (r ≫ g)).map π₂)
      (baseChangeCompIso f r G₁ ≪≫ (baseChange r).mapIso e ≪≫
        (baseChangeCompIso g r G₂).symm).hom) :
    HasLift ((baseChange r).map ((baseChange f).map π₁))
      ((baseChange r).map ((baseChange g).map π₂)) ((baseChange r).map e.hom) := by
  obtain ⟨ψ, hψ⟩ := h
  have n₁ : (baseChange (r ≫ f)).map π₁ ≫ (baseChangeCompIso f r G₁).hom =
      (baseChangeCompIso f r C₁).hom ≫ (baseChange r).map ((baseChange f).map π₁) :=
    ((Functor.mapGrpNatIso (Over.pullbackComp r f)) ≪≫ Functor.mapGrpCompIso).hom.naturality π₁
  have n₂ : (baseChange (r ≫ g)).map π₂ ≫ (baseChangeCompIso g r G₂).hom =
      (baseChangeCompIso g r C₂).hom ≫ (baseChange r).map ((baseChange g).map π₂) :=
    ((Functor.mapGrpNatIso (Over.pullbackComp r g)) ≪≫ Functor.mapGrpCompIso).hom.naturality π₂
  refine ⟨(baseChangeCompIso f r C₁).inv ≫ ψ ≫ (baseChangeCompIso g r C₂).hom, ?_⟩
  rw [Category.assoc, Category.assoc, ← n₂, ← Category.assoc ψ, hψ]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc ((baseChange (r ≫ f)).map π₁), n₁]
  simp

/-- Lifts descend along a Zariski covering given by one open neighbourhood of each point. -/
theorem hasLift_of_opens {S : Scheme.{u}} {C D G H : GroupScheme S} (πC : C ⟶ G) (πD : D ⟶ H)
    (e : G ⟶ H) (hC : ∀ (Z : Over S) (x : Z ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (hq : IsCentral (kernelι πD)) (W : S → S.Opens) (hW : ∀ x, x ∈ W x)
    (h : ∀ x, HasLift ((baseChange (W x).ι).map πC) ((baseChange (W x).ι).map πD)
      ((baseChange (W x).ι).map e)) :
    HasLift πC πD e := by
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S :=
    Scheme.Cover.mkOfCovers S (fun x => (W x : Scheme.{u})) (fun x => (W x).ι)
      (fun x => ⟨x, ⟨x, hW x⟩, by simp⟩) (fun _ => ⟨inferInstance, inferInstance⟩)
  refine hasLift_of_cover πC πD e hC hq 𝒰 (fun x => ?_)
  obtain ⟨a, ha⟩ := h x
  exact ⟨a, by rw [Functor.map_comp]; exact ha⟩

end CentralLift

namespace AffinePinnedModel

open CentralLift

/-- Every point of any base change of the simply connected cover model is fppf-locally a
product of commutators: the cover model is reductive with simply connected, hence
semisimple, geometric fibres. -/
theorem scCover_locallyCommutator (M : AffinePinnedModel.{u}) {T : Scheme.{u}}
    (f : T ⟶ M.base) (Z : Over T) (x : Z ⟶ ((baseChange f).obj M.scCover.group).X) :
    RelativeDerived.LocallyCommutator x :=
  locallyCommutator_baseChange f (relativeSemisimpleFppfPerfect M.base M.scCover.group
    M.scCover.reductive (fun s => (M.scCover_isFibrewiseSimplyConnected s).isSemisimple)) Z x

variable {M N : AffinePinnedModel.{u}}

/-- **Lifting arbitrary comparisons.** Let `M` and `N` be pinned affine models with semisimple
geometric fibres, and suppose that every canonical pinned comparison of `M` and `N`, over every
common test scheme, lifts to the simply connected cover models. Then every isomorphism
`M_T ≅ N_T` over every common test scheme lifts to a homomorphism of the base-changed cover
models over it. -/
theorem hasLift_comparison (hM : ∀ s : M.base, IsSemisimple (geometricFiber M.group s))
    (hN : ∀ s : N.base, IsSemisimple (geometricFiber N.group s))
    (hrep : ∀ {V : Scheme.{u}} (f' : V ⟶ M.base) (g' : V ⟶ N.base) (d : ComparisonLabel M N),
      HasLift ((baseChange f').map M.scCoverHom) ((baseChange g').map N.scCoverHom)
        (d.representative affinePinnedIsomorphismTheorem f' g').hom)
    {T : Scheme.{u}} (f : T ⟶ M.base) (g : T ⟶ N.base) (e : Comparison f g) :
    HasLift ((baseChange f).map M.scCoverHom) ((baseChange g).map N.scCoverHom) e.hom := by
  obtain ⟨U, q, hflat, hsurj, hlfp, d, c, hd, hc⟩ :=
    fppfLocalPinnedNormalizationExistence M N f g e
  have hdlift : HasLift ((baseChange (q ≫ f)).map M.scCoverHom)
      ((baseChange (q ≫ g)).map N.scCoverHom) d.hom := by
    choose W hW l hl using fun x =>
      exists_open_comparisonLabel affinePinnedIsomorphismTheorem d hd x
    refine hasLift_of_opens _ _ _ (M.scCover_locallyCommutator (q ≫ f))
      ((N.scCoverHom_isCentralIsogeny hN).baseChange (q ≫ g)).isCentral_kernelι W hW
      (fun x => hasLift_baseChange_of_comp _ _ _ _ d (W x).ι ?_)
    have hx := hrep ((W x).ι ≫ q ≫ f) ((W x).ι ≫ q ≫ g) (l x)
    rw [← hl x] at hx
    exact hx
  have hinner : HasLift ((baseChange (q ≫ f)).map M.scCoverHom)
      ((baseChange (q ≫ f)).map M.scCoverHom) ((M.groupOver (q ≫ f)).innerIso c).hom :=
    hasLift_of_conj _ _ _ (M.scCover_locallyCommutator (q ≫ f))
      ((M.scCoverHom_isCentralIsogeny hM).baseChange (q ≫ f)) (𝟙 _) c (by simp)
  have hpull : (pullComparison e q).hom = ((M.groupOver (q ≫ f)).innerIso c).hom ≫ d.hom := by
    rw [hc]
    simp
  have hU := hinner.comp hdlift
  rw [← hpull] at hU
  obtain ⟨a, ha⟩ := hasLift_baseChange_of_comp f g M.scCoverHom N.scCoverHom e q hU
  exact hasLift_of_fppf _ _ _ (M.scCover_locallyCommutator f)
    ((N.scCoverHom_isCentralIsogeny hN).baseChange g).isCentral_kernelι q
    ⟨a, by rw [Functor.map_comp]; exact ha⟩

/-- **Isomorphisms lift to the cover models.** Under the hypotheses of `hasLift_comparison`
in both directions, every isomorphism `e : M_T ≅ N_T` lifts to an isomorphism of the
base-changed simply connected cover models compatible with `e`. -/
theorem exists_iso_lift (hM : ∀ s : M.base, IsSemisimple (geometricFiber M.group s))
    (hN : ∀ s : N.base, IsSemisimple (geometricFiber N.group s))
    (hMN : ∀ {V : Scheme.{u}} (f' : V ⟶ M.base) (g' : V ⟶ N.base) (d : ComparisonLabel M N),
      HasLift ((baseChange f').map M.scCoverHom) ((baseChange g').map N.scCoverHom)
        (d.representative affinePinnedIsomorphismTheorem f' g').hom)
    (hNM : ∀ {V : Scheme.{u}} (g' : V ⟶ N.base) (f' : V ⟶ M.base) (d : ComparisonLabel N M),
      HasLift ((baseChange g').map N.scCoverHom) ((baseChange f').map M.scCoverHom)
        (d.representative affinePinnedIsomorphismTheorem g' f').hom)
    {T : Scheme.{u}} (f : T ⟶ M.base) (g : T ⟶ N.base) (e : Comparison f g) :
    ∃ e' : (baseChange f).obj M.scCover.group ≅ (baseChange g).obj N.scCover.group,
      e'.hom ≫ (baseChange g).map N.scCoverHom = (baseChange f).map M.scCoverHom ≫ e.hom := by
  obtain ⟨ψ, hψ⟩ := hasLift_comparison hM hN hMN f g e
  obtain ⟨ψ', hψ'⟩ := hasLift_comparison hN hM hNM g f e.symm
  have h₁ : ψ ≫ ψ' = 𝟙 _ := by
    apply eq_of_comp_eq_of_locallyCommutator (M.scCover_locallyCommutator f)
      ((baseChange f).map M.scCoverHom)
      ((M.scCoverHom_isCentralIsogeny hM).baseChange f).isCentral_kernelι
    rw [Category.assoc, hψ', ← Category.assoc, hψ, Category.assoc, Iso.symm_hom,
      e.hom_inv_id, Category.comp_id, Category.id_comp]
  have h₂ : ψ' ≫ ψ = 𝟙 _ := by
    apply eq_of_comp_eq_of_locallyCommutator (N.scCover_locallyCommutator g)
      ((baseChange g).map N.scCoverHom)
      ((N.scCoverHom_isCentralIsogeny hN).baseChange g).isCentral_kernelι
    rw [Category.assoc, hψ, ← Category.assoc, hψ', Category.assoc, Iso.symm_hom,
      e.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨⟨ψ, ψ', h₁, h₂⟩, hψ⟩

end AffinePinnedModel

end Langlands.GroupScheme
