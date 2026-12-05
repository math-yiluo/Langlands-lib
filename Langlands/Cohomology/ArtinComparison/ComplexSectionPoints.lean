import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections

/-! # Evaluation on algebraic section rings at complex points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold
  (localValue_of_mem pointEval_germ_eq_appLE)

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

theorem complexZariskiOpen_mono (X : Over (Spec (.of ℂ))) :
    Monotone (complexZariskiOpen X) :=
  fun _ _ h _ hx => h hx

theorem complexZariskiOpen_mem_map (p : X ⟶ Y) {y : complexPoints X} {U : Y.left.Opens} :
    (schemePointTopCatFunctor ℂ ℂ).map p y ∈ complexZariskiOpen Y U ↔
      y ∈ complexZariskiOpen X (p.left ⁻¹ᵁ U) := by
  change RingPoint ℂ X ℂ at y
  let z : RingPoint ℂ Y ℂ := y ≫ p
  change ((rationalPointEquiv ℂ Y).symm z).left (IsLocalRing.closedPoint ℂ) ∈ U ↔
    ((rationalPointEquiv ℂ X).symm y).left (IsLocalRing.closedPoint ℂ) ∈ p.left ⁻¹ᵁ U
  erw [rationalPointEquiv_symm_left, rationalPointEquiv_symm_left]
  rfl

/-- The structure algebra of a section ring on an algebraic open over `ℂ`. -/
abbrev complexSectionAlgebra (X : Over (Spec (.of ℂ))) (U : X.left.Opens) :
    Algebra ℂ Γ(X.left, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appLE ⊤ U le_top).hom.toAlgebra

/-- At a complex point of an algebraic open, pull back its regular sections to `Spec ℂ`. -/
def complexSectionEvaluate {U : X.left.Opens} (r : complexZariskiOpen X U) :
    letI := complexSectionAlgebra X U
    Γ(X.left, U) →ₐ[ℂ] ℂ := by
  letI := complexSectionAlgebra X U
  let p : RationalPoint ℂ X := (rationalPointEquiv ℂ X).symm r.1
  let f := p.left.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem p.left r.2).ge
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  refine ⟨(f ≫ e.hom).hom, fun c => ?_⟩
  have hp : X.hom.appLE ⊤ U le_top ≫ f = 𝟙 Γ(Spec (.of ℂ), ⊤) := by
    have hpbase : p.left ≫ X.hom = 𝟙 (Spec (.of ℂ)) := Over.w p
    change X.hom.appLE ⊤ U le_top ≫ p.left.appLE U ⊤ _ = _
    erw [Scheme.Hom.appLE_comp_appLE, hpbase]
    change Scheme.Hom.appLE (𝟙 (Spec (.of ℂ))) ⊤ ⊤ _ = _
    exact (Scheme.Hom.app_eq_appLE (𝟙 (Spec (.of ℂ))) (U := ⊤)).symm
  have he : (e.inv ≫ X.hom.appLE ⊤ U le_top) ≫ (f ≫ e.hom) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (X.hom.appLE ⊤ U le_top), hp]
    simp
  exact ConcreteCategory.congr_hom he c

theorem complexSectionEvaluate_apply {U : X.left.Opens} (r : complexZariskiOpen X U)
    (a : Γ(X.left, U)) : complexSectionEvaluate r a = complexLocalValue X U a r.1 := by
  unfold complexLocalValue
  let p : RationalPoint ℂ X := (rationalPointEquiv ℂ X).symm r.1
  change complexSectionEvaluate r a = Langlands.AlgebraicGeometry.PointManifold.localValue X U a p
  rw [localValue_of_mem _ r.2]
  exact (pointEval_germ_eq_appLE p U r.2 a).symm

private theorem complexSectionEvaluate_fromSpec {U : X.left.Opens} (hU : IsAffineOpen U)
    (r : complexZariskiOpen X U) (c : Γ(X.left, U) →+* ℂ)
    (hr : ((rationalPointEquiv ℂ X).symm r.1).left =
      Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec) :
    letI := complexSectionAlgebra X U
    (complexSectionEvaluate r).toRingHom = c := by
  let e := Scheme.ΓSpecIso Γ(X.left, U)
  let eℂ := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  ext a
  change (((rationalPointEquiv ℂ X).symm r.1).left.appLE U ⊤ _ ≫ eℂ.hom) a = c a
  have h₁ : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge = e.inv := by
    unfold Scheme.Hom.appLE
    rw [hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp [eqToHom_op, e]
  have hpre : ⊤ ≤ (Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    rfl
  have h₂ : (Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec).appLE U ⊤ hpre =
      e.inv ≫ (Spec.map (CommRingCat.ofHom c)).appTop := by
    rw [← h₁]
    symm
    change hU.fromSpec.appLE U ⊤ _ ≫ (Spec.map (CommRingCat.ofHom c)).app ⊤ = _
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl
  have h₃ : ((Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec).appLE U ⊤ hpre ≫ eℂ.hom) =
      CommRingCat.ofHom c := by
    dsimp [e, eℂ]
    rw [h₂, Category.assoc, Scheme.ΓSpecIso_naturality]
    exact e.inv_hom_id_assoc _
  have happ (f g : Spec (.of ℂ) ⟶ X.left) (h : f = g)
      (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) :
      f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
    subst g
    rfl
  have h := happ _ _ hr
    (Scheme.preimage_eq_top_of_closedPoint_mem ((rationalPointEquiv ℂ X).symm r.1).left r.2).ge
    hpre
  exact ConcreteCategory.congr_hom ((congrArg (· ≫ eℂ.hom) h).trans h₃) a

/-- On an affine open, every complex algebra character of the section ring comes from a
unique complex point. -/
theorem complexSectionEvaluate_bijective {U : X.left.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (complexSectionEvaluate (X := X) (U := U)) := by
  let := complexSectionAlgebra X U
  have lift (r : complexZariskiOpen X U) : ∃ c : Γ(X.left, U) →+* ℂ,
      ((rationalPointEquiv ℂ X).symm r.1).left = Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec := by
    let y : RingPoint ℂ X ℂ := r.1
    let p : RationalPoint ℂ X := (rationalPointEquiv ℂ X).symm y
    have hy : y.left (IsLocalRing.closedPoint ℂ) ∈ U := by
      have h := r.2
      change ((rationalPointEquiv ℂ X).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U at h
      erw [rationalPointEquiv_symm_left] at h
      exact h
    have hp : Set.range p.left ⊆ Set.range hU.fromSpec := by
      erw [hU.range_fromSpec, rationalPointEquiv_symm_left]
      exact (range_subset_open_iff_closedPoint ℂ X ℂ U y).mpr hy
    let q : Spec (.of ℂ) ⟶ Spec Γ(X.left, U) := IsOpenImmersion.lift hU.fromSpec p.left hp
    refine ⟨(Spec.preimage q).hom, ?_⟩
    change p.left = Spec.map (Spec.preimage q) ≫ hU.fromSpec
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  constructor
  · intro r r' h
    obtain ⟨c, hc⟩ := lift r
    obtain ⟨c', hc'⟩ := lift r'
    have hcc : c = c' := by
      rw [← complexSectionEvaluate_fromSpec hU r c hc, ← complexSectionEvaluate_fromSpec hU r' c' hc', h]
    apply Subtype.ext
    apply (rationalPointEquiv ℂ X).symm.injective
    apply Over.OverMorphism.ext
    rw [hc, hc', hcc]
  · intro c
    have hbase : hU.fromSpec ≫ X.hom = Spec.algebraMap ℂ Γ(X.left, U) := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU le_top,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      rfl
    let p : RationalPoint ℂ X := Over.homMk
      (Spec.map (CommRingCat.ofHom c.toRingHom) ≫ hU.fromSpec) (by
        rw [Category.assoc, hbase]
        change Spec.map (CommRingCat.ofHom c.toRingHom) ≫ Spec.map
          (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, U))) = _
        rw [← Spec.map_comp]
        have h : CommRingCat.ofHom (algebraMap ℂ Γ(X.left, U)) ≫
            CommRingCat.ofHom c.toRingHom = 𝟙 _ :=
          CommRingCat.hom_ext (RingHom.ext c.commutes)
        rw [h, Spec.map_id]
        rfl)
    let r : complexZariskiOpen X U := ⟨rationalPointEquiv ℂ X p, by
      change ((rationalPointEquiv ℂ X).symm (rationalPointEquiv ℂ X p)).left
        (IsLocalRing.closedPoint ℂ) ∈ U
      erw [Equiv.symm_apply_apply]
      change hU.fromSpec (Spec.map (CommRingCat.ofHom c.toRingHom)
        (IsLocalRing.closedPoint ℂ)) ∈ (U : Set X.left)
      rw [← hU.range_fromSpec]
      exact ⟨Spec.map (CommRingCat.ofHom c.toRingHom) (IsLocalRing.closedPoint ℂ), rfl⟩⟩
    refine ⟨r, AlgHom.toRingHom_injective (complexSectionEvaluate_fromSpec hU r c.toRingHom ?_)⟩
    change ((rationalPointEquiv ℂ X).symm (rationalPointEquiv ℂ X p)).left = _
    erw [Equiv.symm_apply_apply]
    rfl

end Langlands.Cohomology.ArtinComparison
