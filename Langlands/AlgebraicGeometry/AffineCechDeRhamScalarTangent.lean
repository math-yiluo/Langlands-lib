import Langlands.AlgebraicGeometry.AffineCechDeRhamTangentChern
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarFormCochains

/-! # Tangent evaluation of one-forms over a base mapping to the field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_apply)

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.AlgebraicGeometry.Modules.CechResolution
open Langlands.SchemeModule
open Langlands.GroupScheme.GeneralLinear.DualNumber (coefficientMap coefficientMap_fst
  coefficientMap_snd)

namespace RelativeForms

variable {R T A B : Type u} [CommRing R] [CommRing T] [CommRing A] [CommRing B]
  [Algebra R T] [Algebra R A] [Algebra T B]
  (e : A →+* B) (he : ∀ r : R, e (algebraMap R A r) = algebraMap T B (algebraMap R T r))

/-- Logarithmic differentials are natural across a change of coefficients. -/
lemma mapOneAcross_dlog (u : Aˣ) :
    mapOneAcross e he (dlog (R := R) u) = dlog (R := T) (Units.map e.toMonoidHom u) := by
  rw [dlog, dlog, (mapOneAcross e he).map_smulₛₗ, mapOneAcross_d, Units.coe_map_inv,
    Units.coe_map]
  rfl

end RelativeForms

lemma appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h
  rfl

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ Spec (CommRingCat.of R)}
  (a : thickening f ⟶ Y) (ha : a ≫ g = projection f ≫ f ≫ scalarBaseMap (R := R) k)

/-- The thickening map into the base change of the target to the field. -/
def scalarThickeningMap : thickening f ⟶ scalarScheme g k :=
  pullback.lift a (projection f ≫ f) ha

@[reassoc (attr := simp)]
lemma scalarThickeningMap_fst : scalarThickeningMap a ha ≫ scalarProjection g k = a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma scalarThickeningMap_over :
    scalarThickeningMap a ha ≫ scalarStructure g k = projection f ≫ f :=
  pullback.lift_snd _ _ _

/-- Evaluating the scalar pullback of a logarithmic differential in the direction
of the thickening gives the first-order coefficient of the pulled-back unit. -/
lemma scalarTangentEvaluation_dlog {W : X.Opens} {Z : Y.Opens} {Z' : (scalarScheme g k).Opens}
    (e : Z' ≤ scalarProjection g k ⁻¹ᵁ Z)
    (h' : projection f ⁻¹ᵁ W ≤ scalarThickeningMap a ha ⁻¹ᵁ Z')
    (h : projection f ⁻¹ᵁ W ≤ a ⁻¹ᵁ Z) (u : Γ(Y, Z)ˣ) :
    tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
        (RelativeForms.mapOneAcross (scalarSectionMap g k Z Z' e)
          (scalarSectionMap_commutes g k Z Z' e) (dlogSection g u)) =
      (unitCoefficient f W (Units.map (a.appLE Z (projection f ⁻¹ᵁ W) h).hom.toMonoidHom u)).toAdd := by
  have h₁ : RelativeForms.mapOneAcross (scalarSectionMap g k Z Z' e)
      (scalarSectionMap_commutes g k Z Z' e) (dlogSection g u) =
      dlogSection (scalarStructure g k)
        (Units.map (scalarSectionMap g k Z Z' e).toMonoidHom u) :=
    RelativeForms.mapOneAcross_dlog _ _ (sectionUnit g u)
  rw [h₁, tangentSectionEvaluation_dlog]
  congr 2
  apply Units.ext
  change ((scalarProjection g k).appLE Z Z' e ≫
      (scalarThickeningMap a ha).appLE Z' (projection f ⁻¹ᵁ W) h').hom (u : Γ(Y, Z)) =
    (a.appLE Z (projection f ⁻¹ᵁ W) h).hom (u : Γ(Y, Z))
  rw [Scheme.Hom.appLE_comp_appLE, appLE_eq_of_eq (scalarThickeningMap_fst a ha) _ _ _ h]

section Factorization

variable {V : X.Opens} {W : Y.Opens} {W' : (scalarScheme g k).Opens}
  (e : W' ≤ scalarProjection g k ⁻¹ᵁ W)
  (h' : projection f ⁻¹ᵁ V ≤ scalarThickeningMap a ha ⁻¹ᵁ W')

/-- The dual-number coordinates of the scalar pullback of a section are the
actual pullback along the thickening map. -/
lemma sectionEquiv_tangentSectionMap_scalar (h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W) (s : Γ(Y, W)) :
    sectionEquiv f V (tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha)
      h' (scalarSectionMap g k W W' e s)) = (a.appLE W (projection f ⁻¹ᵁ V) h).hom s := by
  rw [sectionEquiv_tangentSectionMap]
  change ((scalarProjection g k).appLE W W' e ≫
    (scalarThickeningMap a ha).appLE W' (projection f ⁻¹ᵁ V) h').hom s = _
  rw [Scheme.Hom.appLE_comp_appLE, appLE_eq_of_eq (scalarThickeningMap_fst a ha) _ _ _ h]

/-- The constant coefficient of the scalar pullback of a section is its pullback
along the reduced thickening map. -/
lemma tangentSectionMap_scalar_fst (hc : V ≤ (closedPoint f ≫ a) ⁻¹ᵁ W) (s : Γ(Y, W)) :
    (tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (scalarSectionMap g k W W' e s)).fst = ((closedPoint f ≫ a).appLE W V hc).hom s := by
  have h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W := fun x hx => by
    have := h' hx
    rw [← scalarThickeningMap_fst a ha]
    exact e this
  rw [← reductionMap_sectionEquiv f V, sectionEquiv_tangentSectionMap_scalar a ha e h' h]
  change ((a.appLE W (projection f ⁻¹ᵁ V) h) ≫ reductionMap f V).hom s = _
  rw [reductionMap, Scheme.Hom.appLE_comp_appLE]

/-- A thickening map factoring through the projection evaluates every scalar
pullback of a one-form to zero. -/
theorem scalarTangentEvaluation_of_projection (b : X ⟶ Y) (hb : a = projection f ≫ b)
    (hV : V ≤ b ⁻¹ᵁ W) (ω : (oneForms g).obj (op W)) :
    tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (RelativeForms.mapOneAcross (scalarSectionMap g k W W' e)
        (scalarSectionMap_commutes g k W W' e) ω) = 0 := by
  have h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W := fun x hx => by
    have := h' hx
    rw [← scalarThickeningMap_fst a ha]
    exact e this
  have hs : ∀ s : Γ(Y, W), tangentSectionMap (scalarThickeningMap a ha)
      (scalarThickeningMap_over a ha) h' (scalarSectionMap g k W W' e s) =
        TrivSqZeroExt.inl ((b.appLE W V hV).hom s) := by
    intro s
    apply (sectionEquiv f V).injective
    rw [sectionEquiv_tangentSectionMap_scalar a ha e h' h, sectionEquiv_apply, sectionMap_inl]
    change _ = ((b.appLE W V hV) ≫ (projection f).app V).hom s
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      appLE_eq_of_eq hb.symm _ _ _ h]
  let A := (sectionAlgebras g).obj (op W)
  let φ := scalarSectionMap g k W W' e
  let hφ := scalarSectionMap_commutes g k W W' e
  let G := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
  change RelativeForms.epsilonEvaluation G (RelativeForms.mapOneAcross φ hφ ω) = 0
  have hω : (ω : Ω[A⁄R]) ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun ω _ =>
      RelativeForms.epsilonEvaluation G (RelativeForms.mapOneAcross φ hφ ω) = 0) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩
    rw [RelativeForms.mapOneAcross_d, RelativeForms.epsilonEvaluation_D]
    change (G (φ x)).snd = 0
    rw [hs]
    rfl
  · rw [(RelativeForms.mapOneAcross φ hφ).map_zero, (RelativeForms.epsilonEvaluation G).map_zero]
  · intro x y _ _ hx hy
    rw [(RelativeForms.mapOneAcross φ hφ).map_add, (RelativeForms.epsilonEvaluation G).map_add,
      hx, hy, add_zero]
  · intro x η _ hη
    rw [(RelativeForms.mapOneAcross φ hφ).map_smulₛₗ, RelativeForms.epsilonEvaluation_smul, hη,
      mul_zero]

omit [Algebra R k] in
/-- The dual-number coordinates of a constant section of the thickening. -/
lemma sectionEquiv_coefficientMap_baseSectionMap (V : X.Opens) (z : DualNumber k) :
    sectionEquiv f V (coefficientMap (baseSectionMap f V).hom z) = (testSectionMap f V).hom z := by
  have hz : z = algebraMap k (DualNumber k) z.fst * 1 +
      algebraMap k (DualNumber k) z.snd * DualNumber.eps := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  rw [sectionEquiv_apply, sectionMap_apply, coefficientMap_fst, coefficientMap_snd]
  conv_rhs => rw [hz]
  rw [map_add, map_mul, map_mul, map_one, mul_one, testSectionMap_constant,
    testSectionMap_constant]
  rfl

variable (c : Spec (CommRingCat.of (DualNumber k)) ⟶ Y)
  (hcg : c ≫ g = dualNumberProjection k ≫ scalarBaseMap (R := R) k) (hW : ⊤ ≤ c ⁻¹ᵁ W)

include hcg in
/-- The pullback of sections along a dual-number point over the base, as an
algebra map to the dual numbers of the field. -/
def pointSectionMap : (sectionAlgebras g).obj (op W) →ₐ[R] DualNumber k :=
  { ((c.appLE W ⊤ hW) ≫ (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom).hom with
    commutes' := fun r => by
      change ((g.appLE ⊤ W le_top ≫ c.appLE W ⊤ hW) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) = _
      rw [Scheme.Hom.appLE_comp_appLE, appLE_eq_of_eq hcg _ _ _ (by simp)]
      have h₁ : (dualNumberProjection k ≫ scalarBaseMap (R := R) k).appLE ⊤ ⊤ (by simp) =
          (dualNumberProjection k ≫ scalarBaseMap (R := R) k).appTop := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        rfl
      rw [h₁]
      unfold dualNumberProjection
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have h₂ := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom ((algebraMap k (DualNumber k)).comp (algebraMap R k)))
      change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec.map _).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom).hom r = _
      rw [← Category.assoc, ← h₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl }

lemma tangentSectionMap_scalar_of_structureMap (hc : a = structureMap f ≫ c)
    (h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W) (s : Γ(Y, W)) :
    tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (scalarSectionMap g k W W' e s) =
        coefficientMap (baseSectionMap f V).hom (pointSectionMap c hcg hW s) := by
  apply (sectionEquiv f V).injective
  rw [sectionEquiv_tangentSectionMap_scalar a ha e h' h,
    sectionEquiv_coefficientMap_baseSectionMap]
  change _ = ((c.appLE W ⊤ hW ≫ (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).inv ≫
      (structureMap f).appLE ⊤ (projection f ⁻¹ᵁ V) (by simp)).hom s
  rw [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.appLE_comp_appLE,
    appLE_eq_of_eq hc.symm _ _ _ h]

/-- A thickening map factoring through a dual-number point evaluates the
scalar pullback of a one-form to the constant given by the point. -/
theorem scalarTangentEvaluation_of_structureMap (hc : a = structureMap f ≫ c)
    (ω : (oneForms g).obj (op W)) :
    tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (RelativeForms.mapOneAcross (scalarSectionMap g k W W' e)
        (scalarSectionMap_commutes g k W W' e) ω) =
      (baseSectionMap f V).hom
        (RelativeForms.epsilonEvaluation (pointSectionMap c hcg hW) ω) := by
  have h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W := fun x hx => by
    have := h' hx
    rw [← scalarThickeningMap_fst a ha]
    exact e this
  let A := (sectionAlgebras g).obj (op W)
  let φ := scalarSectionMap g k W W' e
  let hφ := scalarSectionMap_commutes g k W W' e
  let G := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
  let pt := pointSectionMap c hcg hW
  have hs : ∀ x : Γ(Y, W), G (φ x) = coefficientMap (baseSectionMap f V).hom (pt x) :=
    tangentSectionMap_scalar_of_structureMap a ha e h' c hcg hW hc h
  change RelativeForms.epsilonEvaluation G (RelativeForms.mapOneAcross φ hφ ω) = _
  have hω : (ω : Ω[A⁄R]) ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun ω _ =>
      RelativeForms.epsilonEvaluation G (RelativeForms.mapOneAcross φ hφ ω) =
        (baseSectionMap f V).hom (RelativeForms.epsilonEvaluation pt ω)) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩
    rw [RelativeForms.mapOneAcross_d, RelativeForms.epsilonEvaluation_D,
      RelativeForms.epsilonEvaluation_D]
    change (G (φ x)).snd = _
    rw [hs]
    rfl
  · rw [(RelativeForms.mapOneAcross φ hφ).map_zero, (RelativeForms.epsilonEvaluation G).map_zero,
      (RelativeForms.epsilonEvaluation pt).map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [(RelativeForms.mapOneAcross φ hφ).map_add, (RelativeForms.epsilonEvaluation G).map_add,
      (RelativeForms.epsilonEvaluation pt).map_add, map_add, hx, hy]
  · intro x η _ hη
    rw [(RelativeForms.mapOneAcross φ hφ).map_smulₛₗ, RelativeForms.epsilonEvaluation_smul, hη,
      RelativeForms.epsilonEvaluation_smul, map_mul]
    congr 1
    change (G (φ x)).fst = _
    rw [hs]
    rfl

section Pulled

variable {Y₂ : Scheme.{u}} {g₂ : Y₂ ⟶ Spec (CommRingCat.of R)} (q : Y ⟶ Y₂) (hq : q ≫ g₂ = g)
  {W₂ : Y₂.Opens} (hWq : W ≤ q ⁻¹ᵁ W₂)

lemma sectionEquiv_tangentSectionMap_scalar_pulled (h : projection f ⁻¹ᵁ V ≤ (a ≫ q) ⁻¹ᵁ W₂)
    (s : Γ(Y₂, W₂)) :
    sectionEquiv f V (tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha)
      h' (scalarSectionMap g k W W' e (sectionAlgHomOver q hq hWq s))) =
        ((a ≫ q).appLE W₂ (projection f ⁻¹ᵁ V) h).hom s := by
  have h₀ : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W := fun x hx => by
    have := h' hx
    rw [← scalarThickeningMap_fst a ha]
    exact e this
  rw [sectionEquiv_tangentSectionMap_scalar a ha e h' h₀]
  change ((q.appLE W₂ W hWq) ≫ a.appLE W (projection f ⁻¹ᵁ V) h₀).hom s = _
  rw [Scheme.Hom.appLE_comp_appLE]

/-- The constant coefficient of a pulled-back section. -/
lemma tangentSectionMap_scalar_pulled_fst (hc : V ≤ (closedPoint f ≫ a ≫ q) ⁻¹ᵁ W₂)
    (s : Γ(Y₂, W₂)) :
    (tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (scalarSectionMap g k W W' e (sectionAlgHomOver q hq hWq s))).fst =
        ((closedPoint f ≫ a ≫ q).appLE W₂ V hc).hom s := by
  have h : projection f ⁻¹ᵁ V ≤ (a ≫ q) ⁻¹ᵁ W₂ := fun x hx => by
    have := h' hx
    change q.base (a.base x) ∈ W₂
    rw [← scalarThickeningMap_fst a ha]
    exact hWq (e this)
  rw [← reductionMap_sectionEquiv f V, sectionEquiv_tangentSectionMap_scalar_pulled a ha e h' q hq
    hWq h]
  change (((a ≫ q).appLE W₂ (projection f ⁻¹ᵁ V) h) ≫ reductionMap f V).hom s = _
  rw [reductionMap, Scheme.Hom.appLE_comp_appLE]

/-- A thickening map whose composite with `q` factors through the projection
evaluates the scalar pullback of every form pulled back along `q` to zero. -/
theorem scalarTangentEvaluation_pulled_of_projection (b : X ⟶ Y₂)
    (hb : a ≫ q = projection f ≫ b) (hV : V ≤ b ⁻¹ᵁ W₂) (ω : (oneForms g₂).obj (op W₂)) :
    tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (RelativeForms.mapOneAcross (scalarSectionMap g k W W' e)
        (scalarSectionMap_commutes g k W W' e)
        (RelativeForms.mapOne (sectionAlgHomOver q hq hWq) ω)) = 0 := by
  have h : projection f ⁻¹ᵁ V ≤ (a ≫ q) ⁻¹ᵁ W₂ := fun x hx => by
    have := h' hx
    change q.base (a.base x) ∈ W₂
    rw [← scalarThickeningMap_fst a ha]
    exact hWq (e this)
  let A := (sectionAlgebras g₂).obj (op W₂)
  let φ := scalarSectionMap g k W W' e
  let hφ := scalarSectionMap_commutes g k W W' e
  let ψ := sectionAlgHomOver q hq hWq
  let G := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
  have hs : ∀ x : Γ(Y₂, W₂), G (φ (ψ x)) = TrivSqZeroExt.inl ((b.appLE W₂ V hV).hom x) := by
    intro x
    apply (sectionEquiv f V).injective
    rw [sectionEquiv_tangentSectionMap_scalar_pulled a ha e h' q hq hWq h, sectionEquiv_apply,
      sectionMap_inl]
    change _ = ((b.appLE W₂ V hV) ≫ (projection f).app V).hom x
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      appLE_eq_of_eq hb.symm _ _ _ h]
  change RelativeForms.epsilonEvaluation G
    (RelativeForms.mapOneAcross φ hφ (RelativeForms.mapOne ψ ω)) = 0
  have hω : (ω : Ω[A⁄R]) ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun ω _ => RelativeForms.epsilonEvaluation G
      (RelativeForms.mapOneAcross φ hφ (RelativeForms.mapOne ψ ω)) = 0) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩
    rw [RelativeForms.mapOne_d, RelativeForms.mapOneAcross_d, RelativeForms.epsilonEvaluation_D]
    change (G (φ (ψ x))).snd = 0
    rw [hs]
    rfl
  · rw [(RelativeForms.mapOne ψ).map_zero, (RelativeForms.mapOneAcross φ hφ).map_zero,
      (RelativeForms.epsilonEvaluation G).map_zero]
  · intro x y _ _ hx hy
    rw [(RelativeForms.mapOne ψ).map_add, (RelativeForms.mapOneAcross φ hφ).map_add,
      (RelativeForms.epsilonEvaluation G).map_add, hx, hy, add_zero]
  · intro x η _ hη
    rw [(RelativeForms.mapOne ψ).map_smulₛₗ, (RelativeForms.mapOneAcross φ hφ).map_smulₛₗ,
      RelativeForms.epsilonEvaluation_smul, hη, mul_zero]

variable (c : Spec (CommRingCat.of (DualNumber k)) ⟶ Y₂)
  (hcg : c ≫ g₂ = dualNumberProjection k ≫ scalarBaseMap (R := R) k) (hW₂ : ⊤ ≤ c ⁻¹ᵁ W₂)

/-- A thickening map whose composite with `q` factors through a dual-number
point evaluates the scalar pullback of a form pulled back along `q` to the
constant given by the point. -/
theorem scalarTangentEvaluation_pulled_of_structureMap (hc : a ≫ q = structureMap f ≫ c)
    (ω : (oneForms g₂).obj (op W₂)) :
    tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (RelativeForms.mapOneAcross (scalarSectionMap g k W W' e)
        (scalarSectionMap_commutes g k W W' e)
        (RelativeForms.mapOne (sectionAlgHomOver q hq hWq) ω)) =
      (baseSectionMap f V).hom
        (RelativeForms.epsilonEvaluation (pointSectionMap c hcg hW₂) ω) := by
  have h : projection f ⁻¹ᵁ V ≤ (a ≫ q) ⁻¹ᵁ W₂ := fun x hx => by
    have := h' hx
    change q.base (a.base x) ∈ W₂
    rw [← scalarThickeningMap_fst a ha]
    exact hWq (e this)
  let A := (sectionAlgebras g₂).obj (op W₂)
  let φ := scalarSectionMap g k W W' e
  let hφ := scalarSectionMap_commutes g k W W' e
  let ψ := sectionAlgHomOver q hq hWq
  let G := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
  let pt := pointSectionMap c hcg hW₂
  have hs : ∀ x : Γ(Y₂, W₂), G (φ (ψ x)) = coefficientMap (baseSectionMap f V).hom (pt x) := by
    intro x
    apply (sectionEquiv f V).injective
    rw [sectionEquiv_tangentSectionMap_scalar_pulled a ha e h' q hq hWq h,
      sectionEquiv_coefficientMap_baseSectionMap]
    change _ = ((c.appLE W₂ ⊤ hW₂ ≫ (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).inv ≫
        (structureMap f).appLE ⊤ (projection f ⁻¹ᵁ V) (by simp)).hom x
    rw [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.appLE_comp_appLE,
      appLE_eq_of_eq hc.symm _ _ _ h]
  change RelativeForms.epsilonEvaluation G
    (RelativeForms.mapOneAcross φ hφ (RelativeForms.mapOne ψ ω)) = _
  have hω : (ω : Ω[A⁄R]) ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun ω _ => RelativeForms.epsilonEvaluation G
      (RelativeForms.mapOneAcross φ hφ (RelativeForms.mapOne ψ ω)) =
        (baseSectionMap f V).hom (RelativeForms.epsilonEvaluation pt ω)) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩
    rw [RelativeForms.mapOne_d, RelativeForms.mapOneAcross_d, RelativeForms.epsilonEvaluation_D,
      RelativeForms.epsilonEvaluation_D]
    change (G (φ (ψ x))).snd = _
    rw [hs]
    rfl
  · rw [(RelativeForms.mapOne ψ).map_zero, (RelativeForms.mapOneAcross φ hφ).map_zero,
      (RelativeForms.epsilonEvaluation G).map_zero, (RelativeForms.epsilonEvaluation pt).map_zero,
      map_zero]
  · intro x y _ _ hx hy
    rw [(RelativeForms.mapOne ψ).map_add, (RelativeForms.mapOneAcross φ hφ).map_add,
      (RelativeForms.epsilonEvaluation G).map_add, (RelativeForms.epsilonEvaluation pt).map_add,
      map_add, hx, hy]
  · intro x η _ hη
    rw [(RelativeForms.mapOne ψ).map_smulₛₗ, (RelativeForms.mapOneAcross φ hφ).map_smulₛₗ,
      RelativeForms.epsilonEvaluation_smul, hη, RelativeForms.epsilonEvaluation_smul, map_mul]
    congr 1
    change (G (φ (ψ x))).fst = _
    rw [hs]
    rfl

end Pulled

end Factorization

variable (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (α : U.I₀ → V.I₀) (hα : ∀ i, projection f ⁻¹ᵁ coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))

include hα in
lemma scalarThickening_le (i : U.I₀) :
    projection f ⁻¹ᵁ coverOpens U i ≤
      scalarThickeningMap a ha ⁻¹ᵁ coverOpens (scalarAffineCover g k V) (α i) := by
  intro x hx
  rw [coverOpens_scalarAffineCover]
  have hx' := hα i hx
  rw [← scalarThickeningMap_fst a ha] at hx'
  exact hx'

/-- Scalar pullback to the field followed by evaluation in the direction of
the thickening, on Čech cochains of relative one-forms. -/
def scalarTangentCochainEvaluation (p : ℕ) :
    Cochains V (oneForms g) p →ₛₗ[algebraMap R k] Cochains U (functions f) p :=
  (tangentCochainEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) U
    (scalarAffineCover g k V) α (scalarThickening_le a ha U V α hα) p).comp
      (scalarPullOneForms g k V p)

lemma scalarTangentCochainEvaluation_apply (p : ℕ) (b : Cochains V (oneForms g) p)
    (σ : Fin (p + 1) → U.I₀) :
    scalarTangentCochainEvaluation a ha U V α hα p b σ =
      tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha)
        (tangentTuple_le (scalarThickeningMap a ha) U (scalarAffineCover g k V) α
          (scalarThickening_le a ha U V α hα) σ)
        (scalarPullOneForms g k V p b (α ∘ σ)) :=
  rfl

/-- The evaluation commutes with the Čech differentials. -/
theorem cechD_scalarTangentCochainEvaluation (p : ℕ) (b : Cochains V (oneForms g) p) :
    cechD U (functions f) p (scalarTangentCochainEvaluation a ha U V α hα p b) =
      scalarTangentCochainEvaluation a ha U V α hα (p + 1) (cechD V (oneForms g) p b) := by
  have h := cechD_tangentCochainEvaluation (scalarThickeningMap a ha)
    (scalarThickeningMap_over a ha) U (scalarAffineCover g k V) α
    (scalarThickening_le a ha U V α hα) p (scalarPullOneForms g k V p b)
  exact h.trans (congrArg (tangentCochainEvaluation (scalarThickeningMap a ha)
    (scalarThickeningMap_over a ha) U (scalarAffineCover g k V) α
    (scalarThickening_le a ha U V α hα) (p + 1)) (scalarPullOneForms_cechD g k V p b).symm)

/-- Evaluation of a degree-two cocycle with zero function component gives a
degree-one function cocycle on the thickened scheme's reduction. -/
def scalarTangentOverlapCocycle (x : cocyclesTwo g V) (hx : x.val.1 = 0) :
    structureCocycles f U :=
  ⟨scalarTangentCochainEvaluation a ha U V α hα 1 x.val.2.1, by
    rw [LinearMap.mem_ker, cechD_scalarTangentCochainEvaluation,
      cechD_overlapForms_of_fst_zero g V x hx, map_zero]⟩

variable [Smooth g] [IsSeparated g] [Finite V.I₀]

/-- The evaluated function class depends only on the degree-two class when
represented by cocycles with zero function component. -/
theorem scalarTangentOverlapClass_eq_of_degreeTwo_class_eq
    (hsurj : Function.Surjective (toStructureH1 g V))
    (x y : cocyclesTwo g V) (hx : x.val.1 = 0) (hy : y.val.1 = 0)
    (h : (boundariesTwo g V).mkQ x = (boundariesTwo g V).mkQ y) :
    (structureBoundaries f U).mkQ (scalarTangentOverlapCocycle a ha U V α hα x hx) =
      (structureBoundaries f U).mkQ (scalarTangentOverlapCocycle a ha U V α hα y hy) := by
  obtain ⟨b, hb⟩ := exists_form_boundary_of_eq_degreeTwo_class g V hsurj x y hx hy h
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨scalarTangentCochainEvaluation a ha U V α hα 0 b, Subtype.ext ?_⟩
  change cechD U (functions f) 0 (scalarTangentCochainEvaluation a ha U V α hα 0 b) =
    scalarTangentCochainEvaluation a ha U V α hα 1 x.val.2.1 -
      scalarTangentCochainEvaluation a ha U V α hα 1 y.val.2.1
  rw [cechD_scalarTangentCochainEvaluation, hb, map_sub]

omit [Smooth g] [IsSeparated g] [Finite V.I₀] in
/-- Evaluating the scalar pullback of the logarithmic first Chern cocycle gives
the function cocycle of the normalized transitions of the pulled-back line
bundle. -/
theorem scalarTangentOverlapCocycle_firstChern [Finite U.I₀] {L : LineBundle Y}
    (e : CoverTrivialization V L)
    (e₀ : (Scheme.Modules.pullback (closedPoint f)).obj ((LineBundle.pullback a).obj L).obj ≅
      structureModule X) :
    scalarTangentOverlapCocycle a ha U V α hα
        ⟨firstChernCocycle g V L e, firstChernCocycle_mem_cocyclesTwo g V L e⟩ rfl =
      structureCocycleOfAllPairs f U (tangentFrameCocycle a U V α hα e e₀) := by
  apply Subtype.ext
  funext σ
  let W := inter (coverOpens U) σ
  let h₁ : W ≤ coverOpens U (σ 0) := inter_le_apply σ 0
  let h₂ : W ≤ coverOpens U (σ 1) := inter_le_apply σ 1
  let s := tangentNormalizedFrames a U V α hα e e₀
  let u := transitionUnit e (α ∘ σ)
  let h := tangentTuple_le a U V α hα σ
  let x := (e (α (σ 0))).pullbackOn a (hα (σ 0))
  let y := (e (α (σ 1))).pullbackOn a (hα (σ 1))
  let gxy := LocalFrame.transition x y
    ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂)
  have hxy : gxy = Units.map
      (a.appLE (inter (coverOpens V) (α ∘ σ)) (projection f ⁻¹ᵁ W) h).hom.toMonoidHom u :=
    LocalFrame.transition_pullbackOn a (e (α (σ 0))) (e (α (σ 1)))
      (inter_le_apply (α ∘ σ) 0) (inter_le_apply (α ∘ σ) 1) (hα (σ 0)) (hα (σ 1))
      ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂) h
  have hn := unitCoefficient_transition_normalizeThickenedFrame f e₀ x y h₁ h₂
  let q := CocycleGluing.frameCocycle (fun i => (s i).frame) (fun i => (s i).isFrameOn) (σ 0) (σ 1)
  have hq := LocalFrame.transition_eq_restrict_frameCocycle s
    ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂)
  have hres := unitCoefficient_naturality f (le_inf h₁ h₂) q
  have hc := scalarTangentEvaluation_dlog a ha (W := W) (Z := inter (coverOpens V) (α ∘ σ))
    (Z' := inter (coverOpens (scalarAffineCover g k V)) (α ∘ σ))
    (inter_scalarAffineCover g k V (α ∘ σ)).le
    (tangentTuple_le (scalarThickeningMap a ha) U (scalarAffineCover g k V) α
      (scalarThickening_le a ha U V α hα) σ) h u
  change tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha)
      (tangentTuple_le (scalarThickeningMap a ha) U (scalarAffineCover g k V) α
        (scalarThickening_le a ha U V α hα) σ)
      (RelativeForms.mapOneAcross
        (scalarSectionMap g k _ _ (inter_scalarAffineCover g k V (α ∘ σ)).le)
        (scalarSectionMap_commutes g k _ _ (inter_scalarAffineCover g k V (α ∘ σ)).le)
        (dlogSection g u)) =
    X.presheaf.map (homOfLE (le_inf h₁ h₂)).op
      (unitCoefficient f (coverOpens U (σ 0) ⊓ coverOpens U (σ 1)) q).toAdd
  exact hc.trans ((congrArg (fun z => (unitCoefficient f W z).toAdd) hxy.symm).trans
    ((congrArg Multiplicative.toAdd hn.symm).trans
      ((congrArg (fun z => (unitCoefficient f W z).toAdd) hq).trans
        (congrArg Multiplicative.toAdd hres))))

end Langlands.AlgebraicGeometry.AffineCechDeRham
