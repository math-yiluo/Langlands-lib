import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionDescent
import Langlands.GroupScheme.Descent.FpqcInvariantOpenQuotient

/-! # The effective open given by a strict birational group law -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.SolutionDescent

open GroupScheme.Descent DescentDatumConstruction

variable {S S' X : Scheme.{u}} {f : X ⟶ S} (p : S' ⟶ S) {m : BirationalGroupLaw f}
  {X₀ : X.Opens} (σ : (m' p m).Solution) (hσ : σ.domain = pullback.fst f p ⁻¹ᵁ X₀)
  {D : Datum p σ.group}

private instance : IsOpenImmersion σ.embedding := σ.isOpenImmersion_embedding

private abbrev imageOpen : σ.group.X.left.Opens := σ.embedding.opensRange

private abbrev domainProj : σ.domain.toScheme ⟶ X₀.toScheme :=
  ((pullback f p).isoOfEq hσ).hom ≫ π f p X₀

@[reassoc]
private theorem domainProj_ι : domainProj p σ hσ ≫ X₀.ι =
    σ.domain.ι ≫ pullback.fst f p := by
  simp only [domainProj, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]

private theorem domainSquare : IsPullback (σ.domain.ι ≫ pullback.snd f p)
    (domainProj p σ hσ) p (X₀.ι ≫ f) :=
  ((isPullback_morphismRestrict (pullback.fst f p) X₀).paste_vert
    (IsPullback.of_hasPullback f p)).flip.of_iso' ((pullback f p).isoOfEq hσ)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [Scheme.isoOfEq_hom_ι_assoc]) (by simp [domainProj]) (by simp) (by simp)

variable (hD : (σ.baseChange (H₁ p)).Agrees (σ.baseChange (H₂ p)) D.overlap)

include hD in
private theorem relation_lifts {T : Scheme.{u}} (r : T ⟶ D.relationScheme)
    (hr : Set.range (r ≫ D.source) ⊆ Set.range σ.embedding) :
    ∃ a b : T ⟶ σ.domain.toScheme,
      r ≫ D.source = a ≫ σ.embedding ∧ r ≫ D.target = b ≫ σ.embedding ∧
        a ≫ domainProj p σ hσ = b ≫ domainProj p σ hσ := by
  let c₁ := pullbackCmp f p (t₂ p) (fst p) rfl
  let c₂ := pullbackCmp f p (t₂ p) (snd p) pullback.condition.symm
  have hEq : c₁ ⁻¹ᵁ σ.domain = c₂ ⁻¹ᵁ σ.domain :=
    (domain_eq_of_cmp p σ hσ c₁ (by simp [c₁])).trans
      (domain_eq_of_cmp p σ hσ c₂ (by simp [c₂])).symm
  let e := (pullback f (t₂ p)).isoOfEq hEq
  have he : e.hom ≫ (c₂ ⁻¹ᵁ σ.domain).ι = (c₁ ⁻¹ᵁ σ.domain).ι :=
    Scheme.isoOfEq_hom_ι _ hEq
  let a₀ := IsOpenImmersion.lift σ.embedding (r ≫ D.source) hr
  have ha₀ : a₀ ≫ σ.embedding = r ≫ D.source := IsOpenImmersion.lift_fac _ _ _
  let hs := σ.isPullback_baseChangeEmbedding (H₁ p)
  let v := hs.lift a₀ r ha₀
  have hv : v ≫ σ.baseChangeEmbedding (H₁ p) = r := hs.lift_snd _ _ _
  let a := v ≫ (c₁ ∣_ σ.domain)
  let b := v ≫ e.hom ≫ (c₂ ∣_ σ.domain)
  have ha : r ≫ D.source = a ≫ σ.embedding := by
    rw [← hv]
    simp only [a, Category.assoc, BirationalGroupLaw.Solution.baseChangeEmbedding_fst]
    rfl
  have hb : r ≫ D.target = b ≫ σ.embedding := by
    have h := hD T v (v ≫ e.hom) (by
      change v ≫ (c₁ ⁻¹ᵁ σ.domain).ι = (v ≫ e.hom) ≫ (c₂ ⁻¹ᵁ σ.domain).ι
      rw [Category.assoc, he])
    change v ≫ σ.baseChangeEmbedding (H₁ p) ≫ D.overlap.hom.hom.hom.left =
      (v ≫ e.hom) ≫ σ.baseChangeEmbedding (H₂ p) at h
    have key := congrArg (· ≫ pullback.fst σ.group.X.hom (snd p)) h
    simp only [Category.assoc, BirationalGroupLaw.Solution.baseChangeEmbedding_fst] at key
    change r ≫ (D.overlap.hom.hom.hom.left ≫ pullback.fst σ.group.X.hom (snd p)) = _
    rw [← hv, Category.assoc]
    simpa only [b, Category.assoc] using key
  refine ⟨a, b, ha, hb, ?_⟩
  apply (cancel_mono X₀.ι).mp
  have hap : (a ≫ domainProj p σ hσ) ≫ X₀.ι =
      v ≫ (c₁ ⁻¹ᵁ σ.domain).ι ≫ pullback.fst f (t₂ p) := by
    rw [Category.assoc a, domainProj_ι p σ hσ]
    simp only [a, Category.assoc, morphismRestrict_ι_assoc, c₁, pullbackCmp_fst]
  have hbp : (b ≫ domainProj p σ hσ) ≫ X₀.ι =
      v ≫ (c₁ ⁻¹ᵁ σ.domain).ι ≫ pullback.fst f (t₂ p) := by
    rw [Category.assoc b, domainProj_ι p σ hσ]
    simp only [b, Category.assoc, morphismRestrict_ι_assoc, c₂, pullbackCmp_fst]
    rw [reassoc_of% he]
  exact hap.trans hbp.symm

include hσ hD in
private theorem imageOpen_invariant :
    D.source ⁻¹ᵁ imageOpen p σ = D.target ⁻¹ᵁ imageOpen p σ := by
  let V := D.source ⁻¹ᵁ imageOpen p σ
  have hV : Set.range (V.ι ≫ D.source) ⊆ Set.range σ.embedding := by
    rintro _ ⟨x, rfl⟩
    change D.source (V.ι x) ∈ Set.range σ.embedding
    exact x.2
  obtain ⟨_, b, _, hb, _⟩ := relation_lifts p σ hσ hD V.ι hV
  have hle : V ≤ D.target ⁻¹ᵁ imageOpen p σ := by
    intro x hx
    let y : V.toScheme := ⟨x, hx⟩
    have he := congrArg (fun f : V.toScheme ⟶ σ.group.X.left ↦ f y) hb
    exact ⟨b y, he.symm⟩
  obtain ⟨r, hrs, hrt⟩ := D.relation_symm D.relationScheme (𝟙 _)
  rw [Category.id_comp] at hrs hrt
  refine hle.antisymm fun x hx ↦ ?_
  have e₁ : D.source (r x) = D.target x :=
    congrArg (fun f : D.relationScheme ⟶ σ.group.X.left ↦ f x) hrs
  have e₂ : D.target (r x) = D.source x :=
    congrArg (fun f : D.relationScheme ⟶ σ.group.X.left ↦ f x) hrt
  have hs : r x ∈ V := by
    change D.source (r x) ∈ imageOpen p σ
    rw [e₁]
    exact hx
  have ht := hle hs
  change D.target (r x) ∈ imageOpen p σ at ht
  change D.source x ∈ imageOpen p σ
  rwa [e₂] at ht

/-- The image of the solution embedding has the strict domain downstairs as
its cartesian quotient for the datum agreeing with the embeddings. -/
def effectiveSolutionOpen : InvariantOpenQuotient D (imageOpen p σ) :=
  let e := σ.embedding.isoOpensRange
  { invariant := imageOpen_invariant p σ hσ hD
    obj := Over.mk (X₀.ι ≫ f)
    proj := e.inv ≫ domainProj p σ hσ
    square := (domainSquare p σ hσ).of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← σ.embedding_comp,
        Scheme.Hom.isoOpensRange_inv_comp_assoc]) (by simp) (by simp) (by simp)
    relation := by
      intro T a b r ha hb
      have hr : Set.range (r ≫ D.source) ⊆ Set.range σ.embedding := by
        rw [ha]
        rintro _ ⟨x, rfl⟩
        exact (a x).2
      obtain ⟨a', b', ha', hb', heq⟩ := relation_lifts p σ hσ hD r hr
      have h₁ : a ≫ e.inv = a' := by
        apply (cancel_mono σ.embedding).mp
        simpa only [e, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp] using ha.symm.trans ha'
      have h₂ : b ≫ e.inv = b' := by
        apply (cancel_mono σ.embedding).mp
        simpa only [e, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp] using hb.symm.trans hb'
      simpa only [← Category.assoc, h₁, h₂] using heq }

include hσ hD in
/-- The group of the strict-domain solution has an effective fibre-dense open. -/
theorem exists_fibreDense_effectiveSolutionOpen :
    ∃ W : σ.group.X.left.Opens, FibreGenerizationDense σ.group.X.hom (W : Set σ.group.X.left) ∧
      Nonempty (InvariantOpenQuotient D W) :=
  ⟨imageOpen p σ, σ.embedding_dense, ⟨effectiveSolutionOpen p σ hσ hD⟩⟩

end Langlands.AlgebraicGeometry.SolutionDescent
