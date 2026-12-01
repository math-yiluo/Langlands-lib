import Langlands.Correspondence.Laumon.CondensedArtinSchreierTrace
import Langlands.Correspondence.Laumon.FieldMonodromyStalk
import WeilConjectures.WeilSheaf.GaloisGlobalSectionsTransport
import WeilConjectures.TraceFormula.StalkFrobeniusOfId
import WeilConjectures.ZetaFunction.WeilObjectOfLisseLocalGalois

/-!
# Field monodromy of a lisse sheaf that is a pulled-back Artin–Schreier sheaf

Let `K` be a field with separable closure `Ω`, and `G` a lisse `ℓ`-adic sheaf on `Spec K` whose
condensed model is a pullback `h'^* L_ψ` of the Artin–Schreier sheaf along `h' : Spec K ⟶ 𝔸¹_k`,
with `q = |k|` invertible in the coefficients.
If an element `σ` of `Gal(Ω/K)` moves a root `w` of `u^q − u = h'` over the geometric point by
`c ∈ k`, then `σ` acts on the stalk of `G` with trace `ψ(−c)`
(`trace_fieldMonodromy_artinSchreier`); the stalk is a line
(`finrank_stalkSpace_artinSchreier`), on which `σ` acts as multiplication by `ψ(−c)`
(`fieldMonodromy_artinSchreier`).
-/

noncomputable section

set_option quotPrecheck false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall
  CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
  ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

section Field

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

/-- Field monodromy is the Galois action on the global sections of the pullback to the
geometric point. -/
theorem fieldMonodromy_eq_galoisGlobalSections (G : LisseSheaf ℓ (Spec (.of K)))
    (σ : Gal(Ω/K)) :
    fieldMonodromy ℓ K Ω G σ =
      ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections (fieldGaloisSpecIso σ).hom
        (fieldGeometricPoint K Ω) (fieldGaloisSpecIso_over σ) G.obj)).hom := by
  rw [fieldMonodromy_eq_resOver, galoisGlobalSections_eq, resOver_app, upperStarFactor_inv_app]
  rfl

/-- The trace of field monodromy is the categorical trace of the Galois action on the stalk of
the condensed model, read in `ℚ̄_ℓ`. -/
theorem trace_fieldMonodromy (G : LisseSheaf ℓ (Spec (.of K))) (σ : Gal(Ω/K)) :
    LinearMap.trace (PadicAlgCl ℓ) _ (fieldMonodromy ℓ K Ω G σ) =
      CondensedRing.endTensorUnitRingEquiv ℓ (AlgebraicClosure Ω)
        (traceOrZero (galoisUpperStarEnd (fieldGaloisSpecIso σ).hom (fieldGeometricPoint K Ω)
          (fieldGaloisSpecIso_over σ)
          (CondensedRing.upperStarIsoIdOfIsSepClosed (Profinite.padicAlgClRingObj ℓ)
            (fieldGaloisSpecIso σ).hom)
          ((adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (𝟙 _))) := by
  obtain ⟨r, ⟨eH⟩⟩ := IsAdicLisseSheaf.exists_upperStar_iso_biproduct_unit G.property
    (fieldGeometricPoint K Ω)
  have key := endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd (fieldGaloisSpecIso σ).hom
    (fieldGeometricPoint K Ω) (fieldGaloisSpecIso_over σ) _
    (CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit ℓ (fieldGaloisSpecIso σ).hom)
    G.obj eH 1
  have h1 : AdicSheaf.smul (ULift.up (1 : PadicAlgCl ℓ)) G.obj = 𝟙 _ := AdicSheaf.smul_one _
  rw [h1, CategoryTheory.Functor.map_id, one_mul] at key
  rw [fieldMonodromy_eq_galoisGlobalSections, key]
  rfl

/-- The isomorphism `σ^* ≅ 𝟭` over a separably closed point is, at the regular module, inverse to
the comparison `σ^* Λ ≅ Λ` of regular modules. -/
theorem upperStarIsoIdOfIsSepClosed_inv_app_regular {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (σ : Spec (.of Ω') ⟶ Spec (.of Ω')) :
    (CondensedRing.upperStarIsoIdOfIsSepClosed (Profinite.padicAlgClRingObj.{u} ℓ) σ).inv.app
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) (Spec (.of Ω')))) ≫
      (condensedRegularPullbackIso (Profinite.padicAlgClRingObj.{u} ℓ) σ).hom = 𝟙 _ :=
  upperStarIso_inv_app_regular_of_tensorUnit σ _ _
    (CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit ℓ σ)

end Field

section ArtinSchreier

variable (k : Type u) [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] {K Ω : Type u} [Field K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

set_option hygiene false in
local notation "𝔸" => AffineSpace PUnit.{u + 1} (Spec (CommRingCat.of k))
set_option hygiene false in
local notation "q" =>
  AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (CommRingCat.of k)) (Fintype.card k)
set_option hygiene false in
local notation "Λ" => Profinite.padicAlgClRingObj.{u} ℓ

variable [Invertible (Fintype.card k : MonObj.Γ Λ)] (ψ : AddChar k (PadicAlgCl ℓ))
  (G : LisseSheaf ℓ (Spec (.of K))) (h' : Spec (.of K) ⟶ 𝔸)
  (α : (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj ≅
    (CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k
      ((Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar ψ)))
  (w : Spec (.of (AlgebraicClosure Ω)) ⟶ 𝔸) (hw : w ≫ q = fieldGeometricPoint K Ω ≫ h')

include α hw

/-- **The trace of field monodromy on a pulled-back Artin–Schreier sheaf.** If `σ` moves the
root `w` of `u^q − u = h'` by `c`, then its trace on the stalk of `G ≅ h'^* L_ψ` is `ψ(−c)`. -/
theorem trace_fieldMonodromy_artinSchreier (σ : Gal(Ω/K)) (c : k)
    (hc : (fieldGaloisSpecIso σ).hom ≫ w = w ≫ Etale.artinSchreierTranslation k c) :
    LinearMap.trace (PadicAlgCl ℓ) _ (fieldMonodromy ℓ K Ω G σ) = ψ (-c) := by
  have key := endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_artinSchreier k ψ
    (fieldGaloisSpecIso σ).hom (fieldGeometricPoint K Ω) (fieldGaloisSpecIso_over σ)
    (CondensedRing.upperStarIsoIdOfIsSepClosed Λ (fieldGaloisSpecIso σ).hom)
    (upperStarIsoIdOfIsSepClosed_inv_app_regular (ℓ := ℓ) (fieldGaloisSpecIso σ).hom)
    h' w hw c hc α
  rw [trace_fieldMonodromy, key]

/-- The stalk of a pulled-back Artin–Schreier sheaf is a line. -/
theorem finrank_stalkSpace_artinSchreier :
    Module.finrank (PadicAlgCl ℓ)
      (LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) = 1 := by
  have hc : (fieldGaloisSpecIso (1 : Gal(Ω/K))).hom ≫ w =
      w ≫ Etale.artinSchreierTranslation k 0 := by
    have h1 : (fieldGaloisSpecIso (1 : Gal(Ω/K))).hom = 𝟙 _ := by
      simp only [fieldGaloisSpecIso, map_one]
      change Spec.map (CommRingCat.ofHom (RingHom.id _)) = _
      rw [CommRingCat.ofHom_id, Spec.map_id]
    rw [h1, Etale.artinSchreierTranslation_zero, Category.id_comp, Category.comp_id]
  have h1 := trace_fieldMonodromy_artinSchreier k ψ G h' α w hw 1 0 hc
  rw [map_one, LinearMap.trace_one, neg_zero, AddChar.map_zero_eq_one] at h1
  exact_mod_cast h1

/-- **Field monodromy on a pulled-back Artin–Schreier sheaf.** If `σ` moves the root `w` of
`u^q − u = h'` by `c`, then `σ` acts on the stalk of `G ≅ h'^* L_ψ` as multiplication by
`ψ(−c)`. -/
theorem fieldMonodromy_artinSchreier (σ : Gal(Ω/K)) (c : k)
    (hc : (fieldGaloisSpecIso σ).hom ≫ w = w ≫ Etale.artinSchreierTranslation k c) :
    fieldMonodromy ℓ K Ω G σ = ψ (-c) • LinearMap.id := by
  have hrank := finrank_stalkSpace_artinSchreier k ψ G h' α w hw
  obtain ⟨d, hd, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hrank
    (fieldMonodromy ℓ K Ω G σ)
  have ht := trace_fieldMonodromy_artinSchreier k ψ G h' α w hw σ c hc
  rw [hd, map_smul, LinearMap.trace_id, hrank, Nat.cast_one, smul_eq_mul, mul_one] at ht
  rw [hd, ht]

end ArtinSchreier

end Langlands.Henniart.Laumon
