import Langlands.AlgebraicGeometry.AffineDeRhamBicomplex
import Langlands.AlgebraicGeometry.AffineCechDeRhamCoverPullback
import Langlands.AlgebraicGeometry.AffineDeRhamTotalComparison

/-! # Pullback of the exterior Čech–de Rham total complex -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry AlgebraicTopology
open Langlands.Cohomology

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
  (hα : ∀ j, coverOpens U j ≤ a ⁻¹ᵁ coverOpens V (α j))

/-- Pullback of an exterior form on each tuple intersection. -/
def pullExteriorCochain (p n : ℕ) :
    Cochains V (exteriorForms g n) p →ₗ[R] Cochains U (exteriorForms f n) p :=
  LinearMap.pi fun σ =>
    (mapExteriorLinear (tupleAlgHomOver a ha α hα σ) n).comp (LinearMap.proj (α ∘ σ))

private lemma pullExteriorCochain_restrict {p q : ℕ} (n : ℕ)
    (τ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1))
    (z : Cochains V (exteriorForms g n) p) :
    pullExteriorCochain a ha α hα q n
        (fun s => Cech.restrictModule (exteriorForms g n) (Cech.inter_le_comp s θ) (z (s ∘ θ))) τ =
      Cech.restrictModule (exteriorForms f n) (Cech.inter_le_comp τ θ)
        (pullExteriorCochain a ha α hα p n z (τ ∘ θ)) := by
  let eV := Cech.inter_le_comp (U := coverOpens V) (α ∘ τ) θ
  let eU := Cech.inter_le_comp (U := coverOpens U) τ θ
  let r₁ := ((sectionAlgebras g).map (homOfLE eV).op).hom
  let r₂ := tupleAlgHomOver a ha α hα τ
  let s₁ := tupleAlgHomOver a ha α hα (τ ∘ θ)
  let s₂ := ((sectionAlgebras f).map (homOfLE eU).op).hom
  have h : r₂.comp r₁ = s₂.comp s₁ := by
    apply AlgHom.ext
    intro x
    change (Y.presheaf.map (homOfLE eV).op ≫ a.appLE _ _ _).hom x =
      (a.appLE _ _ _ ≫ X.presheaf.map (homOfLE eU).op).hom x
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  change (mapExteriorLinear r₂ n).comp (mapExteriorLinear r₁ n) (z ((α ∘ τ) ∘ θ)) =
    (mapExteriorLinear s₂ n).comp (mapExteriorLinear s₁ n) (z ((α ∘ τ) ∘ θ))
  rw [← mapExteriorLinear_comp, ← mapExteriorLinear_comp, h]

/-- The pullback commutes with every simplex restriction in the cover
cosimplicial module. -/
def pullExteriorCosimplicial (n : ℕ) :
    (moduleCechCosimplicial (coverOpens V)).obj (exteriorForms g n) ⟶
      (moduleCechCosimplicial (coverOpens U)).obj (exteriorForms f n) where
  app p := ModuleCat.ofHom (pullExteriorCochain a ha α hα p.len n)
  naturality {_ _} θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext τ
    exact pullExteriorCochain_restrict a ha α hα n τ θ.toOrderHom x

private abbrev pullExteriorRow (n : ℕ) :=
  (alternatingCofaceMapComplex (ModuleCat.{u} R)).map (pullExteriorCosimplicial a ha α hα n)

private abbrev formFirst (f : X ⟶ Spec (CommRingCat.of R))
    (U : Scheme.AffineOpenCover.{u} X) :=
  ((moduleCechComplex U).mapHomologicalComplex up).obj (exteriorPresheafComplex f)

private def formFirstPullback : formFirst g V ⟶ formFirst f U where
  f n := pullExteriorRow a ha α hα n
  comm' n m h := by
    change n + 1 = m at h
    subst m
    symm
    change (moduleCechComplex V).map ((exteriorPresheafComplex g).d n (n + 1)) ≫
        pullExteriorRow a ha α hα (n + 1) =
      pullExteriorRow a ha α hα n ≫
        (moduleCechComplex U).map ((exteriorPresheafComplex f).d n (n + 1))
    by_cases hn : n ≤ 2
    · rw [exteriorPresheafComplex_d g n hn, exteriorPresheafComplex_d f n hn]
      apply HomologicalComplex.hom_ext
      intro p
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, moduleCechComplex_map_f,
        moduleCechComplex_map_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext σ
      exact LinearMap.congr_fun (mapExteriorLinear_dExterior (tupleAlgHomOver a ha α hα σ) n hn)
        (x (α ∘ σ))
    · rw [exteriorPresheafComplex_d_of_gt g n (by omega),
        exteriorPresheafComplex_d_of_gt f n (by omega), Functor.map_zero, Functor.map_zero,
        zero_comp, comp_zero]

/-- Pullback of the Čech–de Rham bicomplex for a scheme morphism and a
compatible assignment of affine charts. -/
def exteriorCechBicomplexPullback : exteriorCechBicomplex g V ⟶ exteriorCechBicomplex f U :=
  (HomologicalComplex₂.flipFunctor _ up up).map (formFirstPullback a ha α hα)

/-- Pullback of the signed total complex. -/
def exteriorCechTotalPullback : exteriorCechTotal g V ⟶ exteriorCechTotal f U :=
  HomologicalComplex₂.total.map (exteriorCechBicomplexPullback a ha α hα) up

@[simp]
lemma exteriorCechBicomplexPullback_f (p n : ℕ) :
    ((exteriorCechBicomplexPullback a ha α hα).f p).f n =
      ModuleCat.ofHom (pullExteriorCochain a ha α hα p n) := rfl

/-- In form degree zero the homogeneous pullback is the function pullback. -/
lemma pullExteriorCochain_zero (p : ℕ) (z : Cochains V (exteriorForms g 0) p) :
    cochainMap U (exteriorFormsZeroIso f).hom p (pullExteriorCochain a ha α hα p 0 z) =
      pullFunctions a ha α hα p (cochainMap V (exteriorFormsZeroIso g).hom p z) := by
  funext σ
  exact zeroEquiv_mapExterior (tupleAlgHomOver a ha α hα σ) (z (α ∘ σ))

lemma pullExteriorCochain_one (p : ℕ) (z : Cochains V (exteriorForms g 1) p) :
    cochainMap U (exteriorFormsOneIso f).hom p (pullExteriorCochain a ha α hα p 1 z) =
      pullOneForms a ha α hα p (cochainMap V (exteriorFormsOneIso g).hom p z) := by
  funext σ
  exact oneEquiv_mapExterior (tupleAlgHomOver a ha α hα σ) (z (α ∘ σ))

/-- In total degree zero the comparison with ordinary cochains identifies
the total pullback with pullback of the local functions. -/
theorem exteriorCechTotalPullback_zero :
    (exteriorCechTotalPullback a ha α hα).f 0 ≫ (exteriorOneShortComplexIso f U).hom.τ₁ =
      (exteriorOneShortComplexIso g V).hom.τ₁ ≫ ModuleCat.ofHom (pullFunctions a ha α hα 0) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p n h
  change p + n = 0 at h
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ n = 0 := by omega
  unfold exteriorCechTotalPullback
  rw [HomologicalComplex₂.ιTotal_map_assoc, exteriorOneShortComplexIso_ι₀,
    ← Category.assoc, exteriorOneShortComplexIso_ι₀, exteriorCechBicomplexPullback_f]
  exact ModuleCat.hom_ext (LinearMap.ext (pullExteriorCochain_zero a ha α hα 0))

/-- In total degree one the function and one-form components pull back
by their corresponding ordinary cochain maps. -/
theorem exteriorCechTotalPullback_one :
    (exteriorCechTotalPullback a ha α hα).f 1 ≫ (exteriorOneShortComplexIso f U).hom.τ₂ =
      (exteriorOneShortComplexIso g V).hom.τ₂ ≫ ModuleCat.ofHom
        ((pullFunctions a ha α hα 1).prodMap (pullOneForms a ha α hα 0)) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p n h
  change p + n = 1 at h
  rcases (show (p = 1 ∧ n = 0) ∨ (p = 0 ∧ n = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold exteriorCechTotalPullback
    rw [HomologicalComplex₂.ιTotal_map_assoc, exteriorOneShortComplexIso_ι₁₀,
      ← Category.assoc, exteriorOneShortComplexIso_ι₁₀, exteriorCechBicomplexPullback_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (pullExteriorCochain_zero a ha α hα 1 x) (map_zero (pullOneForms a ha α hα 0)).symm
  · unfold exteriorCechTotalPullback
    rw [HomologicalComplex₂.ιTotal_map_assoc, exteriorOneShortComplexIso_ι₀₁,
      ← Category.assoc, exteriorOneShortComplexIso_ι₀₁, exteriorCechBicomplexPullback_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (map_zero (pullFunctions a ha α hα 1)).symm (pullExteriorCochain_one a ha α hα 0 x)

section Composition

variable {Z : Scheme.{u}} {h : Z ⟶ Spec (CommRingCat.of R)}
  {W : Scheme.AffineOpenCover.{u} Z}
  (b : Y ⟶ Z) (hb : b ≫ h = g) (β : V.I₀ → W.I₀)
  (hβ : ∀ j, coverOpens V j ≤ b ⁻¹ᵁ coverOpens W (β j))

include hα hβ in
private lemma composite_chart (j : U.I₀) :
    coverOpens U j ≤ (a ≫ b) ⁻¹ᵁ coverOpens W ((β ∘ α) j) :=
  (hα j).trans (a.preimage_mono (hβ (α j)))

/-- The bicomplex pullback is contravariantly functorial with the composite
assignment of charts. -/
theorem exteriorCechBicomplexPullback_comp :
    exteriorCechBicomplexPullback b hb β hβ ≫ exteriorCechBicomplexPullback a ha α hα =
      exteriorCechBicomplexPullback (a ≫ b) (by rw [Category.assoc, hb, ha]) (β ∘ α)
        (composite_chart a α hα b β hβ) := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, exteriorCechBicomplexPullback_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext σ
  let s := tupleAlgHomOver a ha α hα σ
  let t := tupleAlgHomOver b hb β hβ (α ∘ σ)
  change (mapExteriorLinear s n).comp (mapExteriorLinear t n) (x ((β ∘ α) ∘ σ)) =
    mapExteriorLinear
      (tupleAlgHomOver (a ≫ b) (by rw [Category.assoc, hb, ha]) (β ∘ α)
        (composite_chart a α hα b β hβ) σ) n (x ((β ∘ α) ∘ σ))
  rw [← mapExteriorLinear_comp]
  exact congrArg (fun r => mapExteriorLinear r n (x ((β ∘ α) ∘ σ)))
    (sectionAlgHomOver_comp a ha b hb _ _)

end Composition

/-- The identity morphism with the identity chart assignment induces the
identity of the Čech–de Rham bicomplex. -/
theorem exteriorCechBicomplexPullback_eq_id {a : X ⟶ X} (ha : a ≫ f = f)
    {α : U.I₀ → U.I₀} (hα : ∀ j, coverOpens U j ≤ a ⁻¹ᵁ coverOpens U (α j))
    (ea : a = 𝟙 X) (eα : α = id) :
    exteriorCechBicomplexPullback a ha α hα = 𝟙 (exteriorCechBicomplex f U) := by
  subst a α
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.id_f, exteriorCechBicomplexPullback_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext σ
  change mapExteriorLinear (sectionAlgHomOver (𝟙 X) (Category.id_comp f)
    (W := Cech.inter (coverOpens U) σ) (V := Cech.inter (coverOpens U) σ) le_rfl) n (x σ) = x σ
  rw [sectionAlgHomOver_id, mapExteriorLinear_id, LinearMap.id_apply]

/-- A scheme involution with an involutive chart assignment induces a
cochain involution on the signed total. -/
theorem exteriorCechTotalPullback_involutive (a : X ⟶ X) (ha : a ≫ f = f)
    (α : U.I₀ → U.I₀) (hα : ∀ j, coverOpens U j ≤ a ⁻¹ᵁ coverOpens U (α j))
    (ea : a ≫ a = 𝟙 X) (eα : Function.Involutive α) :
    exteriorCechTotalPullback a ha α hα ≫ exteriorCechTotalPullback a ha α hα =
      𝟙 (exteriorCechTotal f U) := by
  have e : α ∘ α = id := funext eα
  have hB : exteriorCechBicomplexPullback a ha α hα ≫ exteriorCechBicomplexPullback a ha α hα =
      𝟙 (exteriorCechBicomplex f U) :=
    (exteriorCechBicomplexPullback_comp a ha α hα a ha α hα).trans
      (exteriorCechBicomplexPullback_eq_id _ _ ea e)
  change (HomologicalComplex₂.totalFunctor _ _ _ up).map
      (exteriorCechBicomplexPullback a ha α hα) ≫
    (HomologicalComplex₂.totalFunctor _ _ _ up).map
      (exteriorCechBicomplexPullback a ha α hα) = _
  rw [← Functor.map_comp, hB]
  exact (HomologicalComplex₂.totalFunctor (ModuleCat.{u} R) up up up).map_id _

end Langlands.AlgebraicGeometry.AffineCechDeRham
