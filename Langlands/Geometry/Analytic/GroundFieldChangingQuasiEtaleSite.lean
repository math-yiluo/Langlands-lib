import Langlands.Geometry.Analytic.GroundFieldChangingEtaleSite
import Langlands.Geometry.Analytic.QuasiEtaleSite

/-! # Quasi-étale test objects in the varying-field analytic category -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (quasiEtale etale_le_quasiEtale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

/-- The closure of the fixed-field quasi-étale arrows under isomorphisms
of arrows in the varying-field analytic category. -/
def varyingFieldQuasiEtale : MorphismProperty (SpaceOverField.{u, v}) := fun _ _ f =>
  ∃ (K : CompleteUltrametricField.{u}) (Y X : K.CompatibleAnalyticCategory.{u, v})
    (g : Y ⟶ X), quasiEtale ((localizedSaturationFunctor (K := K.carrier)).map g) ∧
      Nonempty (Arrow.mk (fixedFieldMap g) ≅ Arrow.mk f)

instance : (varyingFieldQuasiEtale.{u, v}).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e ⟨K, Y, X, g, hg, ⟨eg⟩⟩ =>
    ⟨K, Y, X, g, hg, ⟨eg ≪≫ e⟩⟩

/-- A fixed-field quasi-étale arrow gives a varying-field quasi-étale arrow. -/
theorem varyingFieldQuasiEtale_fixedFieldMap {K : CompleteUltrametricField.{u}}
    {Y X : K.CompatibleAnalyticCategory.{u, v}} (f : Y ⟶ X)
    (hf : quasiEtale ((localizedSaturationFunctor (K := K.carrier)).map f)) :
    varyingFieldQuasiEtale (fixedFieldMap f) :=
  ⟨K, Y, X, f, hf, ⟨Iso.refl _⟩⟩

theorem varyingFieldEtale_le_quasiEtale : varyingFieldEtale.{u, v} ≤ varyingFieldQuasiEtale := by
  rintro _ _ _ ⟨K, Y, X, f, hf, he⟩
  exact ⟨K, Y, X, f, etale_le_quasiEtale _ hf, he⟩

/-- The underlying coefficient map is invertible for a quasi-étale test arrow. -/
theorem isIso_fieldMap_of_varyingFieldQuasiEtale {X Y : SpaceOverField.{u, v}} {f : Y ⟶ X}
    (hf : varyingFieldQuasiEtale f) : IsIso (fieldMap f) := by
  obtain ⟨K, _, _, g, _, ⟨e⟩⟩ := hf
  let P := (MorphismProperty.isomorphisms _).inverseImage (fieldProjection.{u, v})
  have hg : P (fixedFieldMap g) := by
    change IsIso (𝟙 (Opposite.op K))
    infer_instance
  have h := (MorphismProperty.arrow_mk_iso_iff P e).mp hg
  change IsIso (fieldMap f).op at h
  exact isIso_of_op (fieldMap f)

/-- Quasi-étale test arrows into `X` with arbitrary analytic triangles over `X`. -/
abbrev VaryingFieldQuasiEtaleSite (X : SpaceOverField.{u, v}) :=
  varyingFieldQuasiEtale.Over ⊤ X

variable {X : SpaceOverField.{u, v}}

/-- The inclusion of the étale test objects. -/
abbrev VaryingFieldEtaleSite.toQuasiEtaleSite (X : SpaceOverField.{u, v}) :
    VaryingFieldEtaleSite X ⥤ VaryingFieldQuasiEtaleSite X :=
  MorphismProperty.Over.changeProp X varyingFieldEtale_le_quasiEtale le_rfl

/-- The underlying spaces and continuous maps of the quasi-étale site. -/
abbrev varyingFieldQuasiEtaleSpaces (X : SpaceOverField.{u, v}) :
    VaryingFieldQuasiEtaleSite X ⥤ TopCat.{max u v} :=
  MorphismProperty.Over.forget _ _ X ⋙ Over.forget X ⋙ underlyingSpaceFunctor

/-- Compactness and Hausdorffness of a varying-field space. -/
def IsCompactHausdorff (X : SpaceOverField.{u, v}) : Prop :=
  CompactSpace (underlyingSpaceFunctor.obj X) ∧ T2Space (underlyingSpaceFunctor.obj X)

/-- A sieve contains a finite family of arrows from compact Hausdorff spaces
that is jointly surjective on the target. -/
def ContainsFiniteCompactSurjection {U : VaryingFieldQuasiEtaleSite X} (S : Sieve U) : Prop :=
  ∃ (n : ℕ) (V : Fin n → VaryingFieldQuasiEtaleSite X) (f : ∀ i, V i ⟶ U),
    (∀ i, IsCompactHausdorff (V i).left) ∧ (∀ i, S (f i)) ∧
      ∀ x : (varyingFieldQuasiEtaleSpaces X).obj U,
        ∃ i, x ∈ Set.range ((varyingFieldQuasiEtaleSpaces X).map (f i))

/-- A covering sieve has a finite compact Hausdorff surjective family after
pullback along every arrow from a compact Hausdorff site object. -/
noncomputable def varyingFieldQuasiEtaleTopology (X : SpaceOverField.{u, v}) :
    GrothendieckTopology (VaryingFieldQuasiEtaleSite X) where
  sieves U := {S | ∀ ⦃C : VaryingFieldQuasiEtaleSite X⦄ (g : C ⟶ U), IsCompactHausdorff C.left →
    ContainsFiniteCompactSurjection (S.pullback g)}
  top_mem' U := by
    intro C g hC
    refine ⟨1, fun _ => C, fun _ => 𝟙 C, fun _ => hC, fun _ => trivial, ?_⟩
    intro x
    exact ⟨0, x, ConcreteCategory.congr_hom ((varyingFieldQuasiEtaleSpaces X).map_id C) x⟩
  pullback_stable' U V S f hS := by
    intro C g hC
    rw [← Sieve.pullback_comp]
    exact hS (g ≫ f) hC
  transitive' U S hS R hR := by
    classical
    intro C g hC
    obtain ⟨n, V, f, hV, hfS, hf⟩ := hS g hC
    have hRf (i : Fin n) : ContainsFiniteCompactSurjection (R.pullback (f i ≫ g)) := by
      simpa only [Sieve.pullback_id] using hR (hfS i) (𝟙 (V i)) (hV i)
    choose m W p hW hpR hp using hRf
    let e := Fintype.equivFin (Σ i : Fin n, Fin (m i))
    let Y i := W (e.symm i).1 (e.symm i).2
    let q (i) : Y i ⟶ C := p (e.symm i).1 (e.symm i).2 ≫ f (e.symm i).1
    refine ⟨_, Y, q, fun i => hW (e.symm i).1 (e.symm i).2, fun i => ?_, ?_⟩
    · change R ((p (e.symm i).1 (e.symm i).2 ≫ f (e.symm i).1) ≫ g)
      rw [Category.assoc]
      exact hpR (e.symm i).1 (e.symm i).2
    · intro x
      obtain ⟨i, y, hy⟩ := hf x
      obtain ⟨j, z, hz⟩ := hp i y
      refine ⟨e ⟨i, j⟩, ?_⟩
      let hits (k : Σ i : Fin n, Fin (m i)) :=
        x ∈ Set.range ((varyingFieldQuasiEtaleSpaces X).map (p k.1 k.2 ≫ f k.1))
      change hits (e.symm (e ⟨i, j⟩))
      rw [e.symm_apply_apply]
      exact ⟨z, by simpa only [Functor.map_comp, TopCat.comp_app, hz] using hy⟩

/-- On a compact Hausdorff object, the identity probe yields a finite
jointly surjective family inside a covering sieve. -/
theorem containsFiniteCompactSurjection_of_mem_varyingFieldQuasiEtaleTopology
    {U : VaryingFieldQuasiEtaleSite X} (hU : IsCompactHausdorff U.left) {S : Sieve U}
    (hS : S ∈ varyingFieldQuasiEtaleTopology X U) :
    ContainsFiniteCompactSurjection S := by
  simpa only [Sieve.pullback_id] using hS (𝟙 U) hU

end Langlands.Analytic.SpaceOverField
