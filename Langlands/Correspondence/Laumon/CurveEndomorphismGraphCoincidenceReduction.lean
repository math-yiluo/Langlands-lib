import Langlands.Correspondence.Laumon.CurveEndomorphismGraphCoincidence
import Langlands.Correspondence.Laumon.CoincidenceRestrictionNaturality

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- In a monoidal closed category the evaluation `𝟙 ⊗ [𝟙, X] ⟶ X` is an isomorphism. The closed
structure is an explicit argument, to be found by unification. -/
lemma isIso_ihom_ev_unit_app (inst : MonoidalClosed 𝒞) (X : 𝒞) :
    IsIso ((ihom.ev (𝟙_ 𝒞)).app X) := by
  have h := MonoidalClosed.whiskerLeft_unitNatIso_hom_app_ihom_ev_app X
  have e : (ihom.ev (𝟙_ 𝒞)).app X =
      inv (𝟙_ 𝒞 ◁ MonoidalClosed.unitNatIso.hom.app X) ≫ (λ_ X).hom := by
    rw [← h, IsIso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- The evaluation `𝟙 ⊗ [𝟙, X] ≅ X` as an isomorphism. -/
def ihomEvUnitIso (inst : MonoidalClosed 𝒞) (X : 𝒞) : 𝟙_ 𝒞 ⊗ (ihom (𝟙_ 𝒞)).obj X ≅ X :=
  haveI := isIso_ihom_ev_unit_app inst X
  asIso ((ihom.ev (𝟙_ 𝒞)).app X)

@[simp]
lemma ihomEvUnitIso_hom (inst : MonoidalClosed 𝒞) (X : 𝒞) :
    (ihomEvUnitIso inst X).hom = (ihom.ev (𝟙_ 𝒞)).app X :=
  rfl

/-- A diagram chase: a composite `e ≫ G(t) ≫ r_c ≫ H(s) ≫ q` with `t = x ≫ y` and
`G(y) ≫ r_c = r_b ≫ H(z)` equals `(e ≫ G(x) ≫ r_b) ≫ H(z ≫ s) ≫ q`. -/
private lemma comp_map_comp_eq_of_naturality {𝒜 ℬ 𝒟 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒟]
    (G : 𝒜 ⥤ 𝒟) (H : ℬ ⥤ 𝒟) {U Z : 𝒟} {a b c : 𝒜} {b' c' w : ℬ}
    (e : U ⟶ G.obj a) (t : a ⟶ c) (x : a ⟶ b) (y : b ⟶ c) (ht : t = x ≫ y)
    (rb : G.obj b ⟶ H.obj b') (rc : G.obj c ⟶ H.obj c') (z : b' ⟶ c')
    (hn : G.map y ≫ rc = rb ≫ H.map z) (s : c' ⟶ w) (θ : b' ⟶ w) (hθ : θ = z ≫ s)
    (q : H.obj w ⟶ Z) :
    e ≫ G.map t ≫ rc ≫ H.map s ≫ q = (e ≫ G.map x ≫ rb) ≫ H.map θ ≫ q := by
  subst ht hθ
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hn]

end Generic

section Graph

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The identification `LΔ^* Rp₁^! ℚ̄_ℓ ≅ LΔ^* (ℚ̄_ℓ ⊠ D_X ℚ̄_ℓ) ≅ ℚ̄_ℓ ⊗ D_X ℚ̄_ℓ ≅ ω_X` read through
an isomorphism `ψ : Rp₁^! ℚ̄_ℓ ≅ ℚ̄_ℓ ⊠ D_X ℚ̄_ℓ`, the last step the evaluation. -/
def graphCoincidenceIso
    (ψ : (boundedConstructibleUpperShriek ℓ (prod.fst : X ⨯ X ⟶ X)).obj (𝟙_ _) ≅
      externalProduct ℓ (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧))
        (verdierDual ℓ (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)))) :
    (boundedConstructibleUpperStar _ ℓ (diag X)).obj
        ((boundedConstructibleUpperShriek ℓ (prod.fst : X ⨯ X ⟶ X)).obj (𝟙_ _)) ≅
      dualizingComplex' ℓ X :=
  (boundedConstructibleUpperStar _ ℓ (diag X)).mapIso ψ ≪≫
    diagUpperStarExternalProductIso ℓ _ _ ≪≫ ihomEvUnitIso _ (dualizingComplex' ℓ X)

set_option synthInstance.maxHeartbeats 400000 in
lemma traceClass_ofGraph_eq_coincidenceSection
    (ψ : (boundedConstructibleUpperShriek ℓ (prod.fst : X ⨯ X ⟶ X)).obj (𝟙_ _) ≅
      externalProduct ℓ (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧))
        (verdierDual ℓ (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧))))
    (h : X ⟶ X)
    (v : (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h).obj
      (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) ⟶ 𝟙_ _)
    (hψ : (Correspondence.ofGraph _ h v).mate ≫
        (Correspondence.ofGraph _ h v).verdierDualityIso.hom =
      sectionClass ℓ prod.fst (Correspondence.ofGraph _ h v).support
          (Correspondence.ofGraph _ h v).support_fst ≫
        (boundedConstructibleUpperShriek ℓ (Correspondence.ofGraph _ h v).support).map ψ.hom)
    (F : (Correspondence.ofGraph _ h v).FixedLocus) :
    (Correspondence.ofGraph _ h v).traceClass F =
      coincidenceSection prod.fst (Correspondence.ofGraph _ h v).support_fst F.isPullback
        (graphCoincidenceIso ψ).hom := by
  rw [Correspondence.traceClass_eq_supportedRestriction]
  unfold coincidenceSection coincidenceClass Correspondence.FixedLocus.supportedEvaluation
  exact comp_map_comp_eq_of_naturality (boundedConstructibleUpperStar _ ℓ F.ι)
    (boundedConstructibleUpperShriek ℓ F.d) _ _ _ _ hψ _ _ _
    (coincidenceRestriction_naturality F.isPullback ψ.hom) _ _ rfl _

end Graph

set_option synthInstance.maxHeartbeats 400000 in
theorem curveEndomorphismGraphPointLocalTermCoincidenceReduction :
    CurveEndomorphismGraphPointLocalTermCoincidenceReductionStatement.{u} := by
  intro hA hB ℓ _ k _ _ _ _ C _ _ _ x
  obtain ⟨ψ, hψ⟩ := hA ℓ k C
  have : SmoothOfRelativeDimension 1 (prod.fst : C ⨯ C ⟶ C).left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (isPullback_prod_left C C).flip inferInstance
  obtain ⟨c, hc⟩ := hB ℓ k C (C ⨯ C) prod.fst (diag C) (by simp) (graphCoincidenceIso ψ) x
  refine ⟨c, fun h _ F B _ _ j _ _ b hb hx => ?_⟩
  rw [traceClass_ofGraph_eq_coincidenceSection ψ h _ (hψ h) F]
  exact hc _ _ F.F F.ι F.d F.isPullback B j b hb hx

end Langlands.Henniart.Laumon
