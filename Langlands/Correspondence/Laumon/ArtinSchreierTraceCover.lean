/-
The section `RootMaps` is adapted from weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/AlgebraicGeometry/ArtinSchreierTrace/CondensedArtinSchreierTensorEigenmaps.lean`,
Copyright (c) 2026 Bin Wu, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 28 November 2026: keep the root maps, their adjoint description and
the eigenrelation for translations of the Artin–Schreier cover; drop the product-torsor and
tensor-multiplication part; prove `translation_mapOver` through the new lemma
`deck_chain_mapOver`; add the translation action of `k₁` on the Artin–Schreier cover of
`𝔸¹_{k₁}` and the two eigenmaps along the identity and the trace root.
-/
import Langlands.MathlibBase
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Ring
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreier
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.CondensedArtinSchreierIsotypicRecognition
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.CondensedArtinSchreierTraceTensorAddDescent
import WeilConjectures.AlgebraicGeometry.AffineSpace.FiniteFieldArtinSchreierMap
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierScalars
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorFacts
import WeilConjectures.CategoryTheory.ModuleObjects.ModuleGlobalSectionsMonoidalLinear
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.UnitCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.StalkLowerStarProj

/-!
# The Artin–Schreier sheaf under finite extension of the constant field

Let `k ⊂ k₁` be finite fields, `q = card k`, `q₁ = card k₁ = q^d`, and let `Λ` be a commutative
condensed ring object in which `q` and `q₁` are invertible. For a character `χ : k → Γ(Λ)`, the
theorem `nonempty_upperStar_condensedArtinSchreierSheaf_iso` shows that the pullback along
`𝔸¹_{k₁} → 𝔸¹_k` of the condensed Artin–Schreier sheaf `Lχ` is isomorphic to the condensed
Artin–Schreier sheaf `L(χ ∘ Tr_{k₁/k})`. The character is the additive case of Laumon's
Frobenius trace formula (1987, (1.1.3.3), p. 139).

The proof works on the Artin–Schreier cover `x ↦ x^{q₁} − x` of `𝔸¹_{k₁}` with its translation
action by `k₁`. The trace root `x ↦ ∑_{i<d} x^{q^i}` lifts this cover through the
Artin–Schreier cover of `𝔸¹_k` (since `T^q − T = x^{q₁} − x`) and carries translation by `a` to
translation by `Tr(a)`. Both sheaves therefore have an eigenmap of character `χ ∘ Tr` to the
direct image of the regular module of the cover, and weil-conjectures' isotypic recognition
identifies each with the same image.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj

-- The options with which weil-conjectures is compiled, under which its constructions elaborate.
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

namespace Langlands.Henniart.Laumon

section Ring

variable (k : Type u) [Field k] [Fintype k]

/-- The `q`-th power, `q = card k`, is additive in a ring receiving a ring map from `k`. -/
theorem add_pow_card_pow_of_ringHom {R : Type*} [CommRing R] (φ : k →+* R) (x y : R) (i : ℕ) :
    (x + y) ^ (Fintype.card k ^ i) = x ^ (Fintype.card k ^ i) + y ^ (Fintype.card k ^ i) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  obtain ⟨n, hp, hn⟩ := FiniteField.card k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have : CharP R (ringChar k) := charP_of_injective_ringHom φ.injective _
  rw [hn, ← pow_mul, add_pow_char_pow]

theorem sum_pow_card_pow_of_ringHom {R : Type*} [CommRing R] (φ : k →+* R) {ι : Type*}
    (s : Finset ι) (f : ι → R) (i : ℕ) :
    (∑ j ∈ s, f j) ^ (Fintype.card k ^ i) = ∑ j ∈ s, f j ^ (Fintype.card k ^ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_card_pow_of_ringHom k φ, ih]

/-- The telescoping identity `T^q - T = x^(q^d) - x` for `T = ∑_{i<d} x^(q^i)`. -/
theorem traceSum_pow_card_sub {R : Type*} [CommRing R] (φ : k →+* R) (x : R) (d : ℕ) :
    (∑ i ∈ Finset.range d, x ^ (Fintype.card k ^ i)) ^ Fintype.card k -
        ∑ i ∈ Finset.range d, x ^ (Fintype.card k ^ i) =
      x ^ (Fintype.card k ^ d) - x := by
  have h := sum_pow_card_pow_of_ringHom k φ (Finset.range d)
    (fun i ↦ x ^ (Fintype.card k ^ i)) 1
  rw [pow_one] at h
  rw [h, ← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub (fun i ↦ x ^ (Fintype.card k ^ i)) d
  simp only [pow_zero, pow_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_succ]

/-- The sum `∑_{i<d} (x + y)^(q^i)` splits. -/
theorem traceSum_add {R : Type*} [CommRing R] (φ : k →+* R) (x y : R) (d : ℕ) :
    ∑ i ∈ Finset.range d, (x + y) ^ (Fintype.card k ^ i) =
      ∑ i ∈ Finset.range d, x ^ (Fintype.card k ^ i) +
        ∑ i ∈ Finset.range d, y ^ (Fintype.card k ^ i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ add_pow_card_pow_of_ringHom k φ x y i

end Ring

section Geometry

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]


/-- The structure map `k₁ → Γ(𝔸¹_{k₁})` of constants. -/
def lineConstants : k₁ →+* Γ(𝔸(PUnit.{u + 1}; Spec (.of k₁)), ⊤) :=
  (𝔸(PUnit.{u + 1}; Spec (.of k₁)) ↘ Spec (.of k₁)).appTop.hom.comp (Scheme.ΓSpecIso (.of k₁)).inv.hom

/-- The trace polynomial `T(x) = ∑_{i<d} x^(q^i)` on `𝔸¹_{k₁}`, `q = card k`,
`d = [k₁ : k]`. -/
def traceCoord : Γ(𝔸(PUnit.{u + 1}; Spec (.of k₁)), ⊤) :=
  ∑ i ∈ Finset.range (Module.finrank k k₁),
    AffineSpace.coord (Spec (.of k₁)) PUnit.unit ^ (Fintype.card k ^ i)

/-- The morphism `𝔸¹_{k₁} → 𝔸¹_k`, `x ↦ ∑_{i<d} x^(q^i)`, over `Spec k₁ → Spec k`. -/
def traceRoot : 𝔸(PUnit.{u + 1}; Spec (.of k₁)) ⟶ 𝔸(PUnit.{u + 1}; Spec (.of k)) :=
  AffineSpace.homOfVector (𝔸(PUnit.{u + 1}; Spec (.of k₁)) ↘ Spec (.of k₁) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)))
    fun _ ↦ traceCoord k k₁

omit [Fintype k₁] in
theorem traceRoot_appTop_coord :
    (traceRoot k k₁).appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) = traceCoord k k₁ :=
  AffineSpace.homOfVector_appTop_coord _ _ _

omit [Fintype k₁] in
theorem traceRoot_over :
    traceRoot k k₁ ≫ 𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k) =
      𝔸(PUnit.{u + 1}; Spec (.of k₁)) ↘ Spec (.of k₁) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)) :=
  AffineSpace.homOfVector_over _ _

/-- `T^q - T = x^(q₁) - x`: the trace root lifts the Artin–Schreier cover of `𝔸¹_{k₁}`
through that of `𝔸¹_k`. -/
theorem traceRoot_comp_artinSchreierMap :
    traceRoot k k₁ ≫ AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k) =
      AffineSpace.artinSchreierMap PUnit (Spec (.of k₁)) (Fintype.card k₁) ≫
        AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁))) := by
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · simp only [Category.assoc, AffineSpace.artinSchreierMap_over, traceRoot_over,
      AffineSpace.map_over, AffineSpace.artinSchreierMap_over_assoc]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.artinSchreierMap_appTop_coord,
      map_sub, map_pow, traceRoot_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord, AffineSpace.artinSchreierMap_appTop_coord,
      Module.card_eq_pow_finrank (K := k) (V := k₁)]
    exact traceSum_pow_card_sub k ((lineConstants k₁).comp (algebraMap k k₁)) _ _

omit [Fintype k₁] in
/-- Constants of `k` pulled back along the trace root are their images in `k₁`. -/
theorem traceRoot_appTop_constant (t : k) :
    (traceRoot k k₁).appTop ((𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)).appTop
      ((Scheme.ΓSpecIso (.of k)).inv.hom t)) = lineConstants k₁ (algebraMap k k₁ t) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, traceRoot_over,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply (Scheme.ΓSpecIso (.of k)).inv, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- Translation by `a ∈ k₁` on `𝔸¹_{k₁}` corresponds under the trace root to translation by
`Tr_{k₁/k}(a)` on `𝔸¹_k`. -/
theorem artinSchreierTranslation_comp_traceRoot (a : k₁) :
    Etale.artinSchreierTranslation k₁ a ≫ traceRoot k k₁ =
      traceRoot k k₁ ≫ Etale.artinSchreierTranslation k (Algebra.trace k k₁ a) := by
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · simp only [Category.assoc, traceRoot_over, Etale.artinSchreierTranslation,
      AffineSpace.translation_over, AffineSpace.translation_over_assoc]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, traceRoot_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Etale.artinSchreierTranslation_appTop_coord,
      map_add, traceRoot_appTop_coord, traceRoot_appTop_constant, traceCoord, map_sum]
    simp only [map_pow, Etale.artinSchreierTranslation_appTop_coord]
    rw [traceSum_add k ((lineConstants k₁).comp (algebraMap k k₁))]
    congr 1
    rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_eq_fintype_card, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow]
    rfl

end Geometry

section RootMaps

open ProEtale ProEtale.CondensedRing AlgebraicGeometry.ArtinSchreierTrace


attribute [local irreducible] ProEtale.CondensedRing.upperStar
  ProEtale.CondensedRing.upperStarComp ProEtale.CondensedRing.lowerStarComp
  ProEtale.CondensedRing.upperStarLowerStarAdjunction
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ]
private abbrev reg (X : Scheme.{u}) := Mod.regular (condensedRingObj Λ X)
/- Regular-section pullback and its functoriality over varying covers. -/
private def unitPush {X Y : Scheme.{u}} (f : X ⟶ Y) :
    reg Λ Y ⟶ (CondensedRing.lowerStar Λ f).obj (reg Λ X) :=
  (CondensedRing.upperStarLowerStarAdjunction Λ f).homEquiv _ _
    (Functor.Monoidal.εIso (CondensedRing.upperStar Λ f)).inv

private theorem unitPush_hom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (unitPush Λ f).hom = condensedPushforwardHom Λ f :=
  CondensedRing.homEquiv_εIso_inv_hom Λ f

private theorem unitPush_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitPush Λ (f ≫ g) = unitPush Λ g ≫
      (CondensedRing.lowerStar Λ g).map (unitPush Λ f) ≫
        (CondensedRing.lowerStarComp Λ f g).hom.app (reg Λ X) := by
  apply Mod.hom_ext
  simp only [Mod.comp_hom', lowerStar_map_hom,
    lowerStarComp_hom_app_hom, unitPush_hom]
  exact condensedPushforwardHom_comp Λ f g

private def mapOver {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    (t : Z ⟶ Y) (h : t ≫ f = g) :
    (CondensedRing.lowerStar Λ f).obj (reg Λ Y) ⟶
      (CondensedRing.lowerStar Λ g).obj (reg Λ Z) :=
  (CondensedRing.lowerStar Λ f).map (unitPush Λ t) ≫
    (CondensedRing.lowerStarComp Λ t f).hom.app (reg Λ Z) ≫
      (CondensedRing.lowerStarCongr Λ h).hom.app (reg Λ Z)

omit [IsCommMonObj Λ] in
private theorem lowerStarCongr_app {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g) :
    (CondensedRing.lowerStarCongr Λ h).hom.app (reg Λ Y) =
      eqToHom (congrArg (fun t ↦ (CondensedRing.lowerStar Λ t).obj (reg Λ Y)) h) := by
  cases h
  rfl

private theorem mapOver_congr {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    {t s : Z ⟶ Y} (h : t = s) (ht : t ≫ f = g) (hs : s ≫ f = g) :
    mapOver Λ f g t ht = mapOver Λ f g s hs := by
  subst s
  rfl

private theorem mapOver_comp {X Y Z W : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ X) (j : W ⟶ X)
    (t : Z ⟶ Y) (s : W ⟶ Z) (h : t ≫ f = g) (hs : s ≫ g = j) :
    mapOver Λ f j (s ≫ t) (by rw [Category.assoc, h, hs]) =
      mapOver Λ f g t h ≫ mapOver Λ g j s hs := by
  subst g
  subst j
  unfold mapOver
  rw [unitPush_comp]
  simp only [Functor.map_comp, Category.assoc]
  have hc := congrArg (fun e ↦ e.hom.app (reg Λ W))
    (lowerStarComp_assoc Λ s t f)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.id_comp, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app] at hc
  simp only [CondensedRing.lowerStarCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Category.id_comp] at hc ⊢
  erw [← hc]
  rw [← NatTrans.naturality_assoc]
  rfl

private theorem mapOver_push {X X' Y Z : Scheme.{u}} (n : X ⟶ X')
    (f : Y ⟶ X) (g : Z ⟶ X) (t : Z ⟶ Y) (h : t ≫ f = g) :
    (CondensedRing.lowerStar Λ n).map (mapOver Λ f g t h) ≫
        (CondensedRing.lowerStarComp Λ g n).hom.app (reg Λ Z) =
      (CondensedRing.lowerStarComp Λ f n).hom.app (reg Λ Y) ≫
        mapOver Λ (f ≫ n) (g ≫ n) t (by rw [← Category.assoc, h]) := by
  subst g
  unfold mapOver
  simp only [CondensedRing.lowerStarCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id, Functor.map_comp, Category.assoc]
  have hc := congrArg (fun e ↦ e.hom.app (reg Λ Z))
    (lowerStarComp_assoc Λ t f n)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.id_comp, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app] at hc
  simp only [CondensedRing.lowerStarCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id] at hc
  erw [← hc, ← NatTrans.naturality_assoc]
  rfl

private abbrev modules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

private theorem additiveFromPoint (X : Scheme.{u}) : (upperStarFromPoint X).Additive := by
  have adj : upperStarFromPoint X ⊣ _ := pointUpperStarLowerStarAdjunction.comp
    (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} (toSpecZ X))
  have : (upperStarFromPoint X).IsLeftAdjoint := adj.isLeftAdjoint
  have := Functor.preservesZeroMorphisms_of_isLeftAdjoint (upperStarFromPoint X)
  have : PreservesColimitsOfSize.{0, 0} (upperStarFromPoint X) :=
    adj.leftAdjoint_preservesColimits
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (upperStarFromPoint X)
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] additiveFromPoint

private def scalars (X : Scheme.{u}) : MonObj.Γ Λ →+* MonObj.Γ (condensedRingObj Λ X) :=
  MonObj.Γ.mapFunctor (upperStarFromPoint X)

@[instance_reducible] private def linearModules (X : Scheme.{u}) :
    Linear (MonObj.Γ Λ) (modules Λ X) := Mod.linearOfRingHom (scalars Λ X)

attribute [local instance] linearModules

private theorem linearLowerStar {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (CondensedRing.lowerStar Λ f).Linear (MonObj.Γ Λ) := by
  unfold CondensedRing.lowerStar
  apply Mod.linear_mapMod_comp_comap
    (ProEtale.lowerStar Ab.{u + 1} f) (condensedPushforwardHom _ f)
    (scalars Λ X) (scalars Λ Y)
  intro a
  simp only [scalars, MonObj.Γ.mapFunctor_hom,
    condensedPushforwardHom, Adjunction.unitAlgHom, Category.assoc]
  exact Adjunction.ε_comp_map_comp_unit_app_comp_map
    (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} f)
    (upperStarFromPoint Y) (upperStarFromPoint X) (upperStarFromPointComp f).hom a.hom

attribute [local instance] linearLowerStar

private theorem linearUpperStar {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (CondensedRing.upperStar Λ f).Linear (MonObj.Γ Λ) :=
  (CondensedRing.upperStarLowerStarAdjunction _ f).left_adjoint_linear

attribute [local instance] linearUpperStar

private theorem scalarEnd (X : Scheme.{u}) (a : MonObj.Γ Λ) :
    (Mod.regularEndRingHom (MonObj.Γ.mapFunctorMonoidHom (upperStarFromPoint X) a)).asHom =
      a • 𝟙 (Mod.regular (condensedRingObj Λ X)) := by
  rw [Mod.linearOfRingHom_smul_id (scalars Λ X)]
  apply Mod.hom_ext
  change (ρ_ _).inv ≫ _ ◁ (scalars Λ X a).hom ≫ MonObj.mul =
    (λ_ _).inv ≫ (scalars Λ X a).hom ▷ _ ≫ MonObj.mul
  exact Mod.rightUnitor_inv_whiskerLeft_mul_eq
    (S := condensedRingObj Λ X) (scalars Λ X a).hom


private theorem pull_eq_mapOver {X : Scheme.{u}} {Y Z : Over X} (h : Y ⟶ Z) :
    condensedPull Λ h = mapOver Λ Z.hom Y.hom h.left (Over.w h) := by
  unfold condensedPull mapOver
  congr 2
  apply Mod.regular_hom_ext
  rw [Mod.one_comp_regularLift, unitPush_hom]

/- Adjunction mates identify evaluation at a root with the sheet projection. -/
private theorem abstract_mapOver_adjoint
    {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    {L : C ⥤ E} {R : E ⥤ C}
    (af : F ⊣ G) (ah : H ⊣ I) (ag : L ⊣ R) (θ : L ≅ F ⋙ H)
    (M : D) (N : E) (η : H.obj M ⟶ N) :
    L.map (G.map (ah.homEquiv _ _ η) ≫
      (conjugateIsoEquiv (af.comp ah) ag θ).hom.app N) ≫ ag.counit.app N =
      θ.hom.app (G.obj M) ≫ H.map (af.counit.app M) ≫ η := by
  have h := homEquiv_comp_conjugateEquiv_app (af.comp ah) ag θ.hom
    (H.map (af.counit.app M) ≫ η)
  rw [Adjunction.comp_homEquiv] at h
  change af.homEquiv _ _ (ah.homEquiv _ _ (H.map (af.counit.app M) ≫ η)) ≫
      (conjugateEquiv (af.comp ah) ag θ.hom).app N =
    ag.homEquiv _ _ (θ.hom.app _ ≫ H.map (af.counit.app M) ≫ η) at h
  rw [ah.homEquiv_naturality_left, af.homEquiv_naturality_right] at h
  have hc : af.homEquiv _ _ (af.counit.app M) = 𝟙 _ := by
    rw [Adjunction.homEquiv_unit]
    exact af.right_triangle_components M
  rw [hc, Category.id_comp] at h
  simp only [Functor.id_obj] at h
  calc
    _ = (ag.homEquiv _ _).symm
        (G.map (ah.homEquiv _ _ η) ≫
          (conjugateEquiv (af.comp ah) ag θ.hom).app N) :=
      (ag.homEquiv_counit _ _ _).symm
    _ = _ := by rw [h, Equiv.symm_apply_apply]

private theorem mapOver_adjoint {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    (t : Z ⟶ Y) (h : t ≫ f = g) :
    (CondensedRing.upperStar Λ g).map (mapOver Λ f g t h) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ g).counit.app (reg Λ Z) =
    CondensedRing.stalkLowerStarProj Λ h (reg Λ Y) ≫
      (Functor.Monoidal.εIso (CondensedRing.upperStar Λ t)).inv := by
  subst g
  have hh := abstract_mapOver_adjoint
    (CondensedRing.upperStarLowerStarAdjunction Λ f)
    (CondensedRing.upperStarLowerStarAdjunction Λ t)
    (CondensedRing.upperStarLowerStarAdjunction Λ (t ≫ f))
    (CondensedRing.upperStarComp Λ t f)
    (𝟙_ (modules Λ Y)) (𝟙_ (modules Λ Z))
    (Functor.Monoidal.εIso (CondensedRing.upperStar Λ t)).inv
  rw [CondensedRing.conjugateIsoEquiv_upperStarComp] at hh
  simpa only [mapOver, unitPush, reg, CondensedRing.stalkLowerStarProj_eq,
    CondensedRing.lowerStarCongr, CondensedRing.upperStarCongr,
    eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id, Category.id_comp,
    Mod.tensorUnit_eq_regular, Category.assoc] using hh

private theorem abstract_composite_adjoint
    {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    {L : C ⥤ E} {R : E ⥤ C}
    (af : F ⊣ G) (ah : H ⊣ I) (ag : L ⊣ R) (θ : L ≅ F ⋙ H)
    (M : C) (N : E) (a : M ⟶ R.obj N) :
    ((af.comp ah).homEquiv M N).symm
      (a ≫ (conjugateIsoEquiv (af.comp ah) ag θ).inv.app N) =
      θ.inv.app M ≫ (ag.homEquiv M N).symm a := by
  let c := conjugateIsoEquiv (af.comp ah) ag θ
  have h := homEquiv_comp_conjugateEquiv_app (af.comp ah) ag θ.hom
    (θ.inv.app M ≫ (ag.homEquiv M N).symm a)
  simp only [Iso.hom_inv_id_app_assoc, Equiv.apply_symm_apply] at h
  apply ((af.comp ah).homEquiv M N).injective
  rw [Equiv.apply_symm_apply]
  apply (cancel_mono (c.hom.app N)).1
  rw [Category.assoc, c.inv_hom_id_app, Category.comp_id]
  simpa only [c, conjugateIsoEquiv_apply_hom] using h.symm

@[irreducible] private def regularPullIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (CondensedRing.upperStar Λ f).obj (reg Λ Y) ≅ reg Λ X :=
  (Functor.Monoidal.εIso (CondensedRing.upperStar Λ f)).symm

private theorem sheet_evaluation {A Y : Scheme.{u}}
    (q : A ⟶ A) (r : Y ⟶ A) (w : Y ⟶ A) (hr : r ≫ q = w)
    {L : modules Λ A} (i : L ⟶ (CondensedRing.lowerStar Λ q).obj (reg Λ A)) :
    (CondensedRing.upperStar Λ w).map i ≫
      CondensedRing.stalkLowerStarProj Λ hr (reg Λ A) =
    eqToHom (congrArg (fun w : Y ⟶ A ↦ (CondensedRing.upperStar Λ w).obj L)
      hr.symm) ≫
      (CondensedRing.upperStarComp Λ r q).hom.app L ≫
        (CondensedRing.upperStar Λ r).map
          ((CondensedRing.upperStar Λ q).map i ≫
            (CondensedRing.upperStarLowerStarAdjunction Λ q).counit.app (reg Λ A)) := by
  subst w
  have hn := (CondensedRing.upperStarComp Λ r q).hom.naturality i
  simp only [Functor.comp_map] at hn
  simp only [CondensedRing.stalkLowerStarProj_eq, CondensedRing.upperStarCongr,
    eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp, eqToHom_refl]
  rw [reassoc_of% hn, ← Functor.map_comp]

private def rootMap {X Y A : Scheme.{u}} (π : Y ⟶ X) (v : X ⟶ A) (q : A ⟶ A)
    (r : Y ⟶ A) (h : r ≫ q = π ≫ v) {L : modules Λ A}
    (i : L ⟶ (CondensedRing.lowerStar Λ q).obj (reg Λ A)) :
    (CondensedRing.upperStar Λ v).obj L ⟶
      (CondensedRing.lowerStar Λ π).obj (reg Λ Y) :=
  (CondensedRing.upperStar Λ v).map (i ≫ mapOver Λ q (π ≫ v) r h ≫
    (CondensedRing.lowerStarComp Λ π v).inv.app (reg Λ Y)) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ v).counit.app _

private theorem rootMap_adjoint {X Y A : Scheme.{u}}
    (π : Y ⟶ X) (v : X ⟶ A) (q : A ⟶ A)
    (r : Y ⟶ A) (h : r ≫ q = π ≫ v) {L : modules Λ A}
    (i : L ⟶ (CondensedRing.lowerStar Λ q).obj (reg Λ A)) :
    (CondensedRing.upperStar Λ π).map (rootMap Λ π v q r h i) ≫
        (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (reg Λ Y) =
      (CondensedRing.upperStarComp Λ π v).inv.app L ≫
        (CondensedRing.upperStar Λ (π ≫ v)).map i ≫
        CondensedRing.stalkLowerStarProj Λ h (reg Λ A) ≫
        (regularPullIso Λ r).hom := by
  have hh := abstract_composite_adjoint
    (CondensedRing.upperStarLowerStarAdjunction Λ v)
    (CondensedRing.upperStarLowerStarAdjunction Λ π)
    (CondensedRing.upperStarLowerStarAdjunction Λ (π ≫ v))
    (CondensedRing.upperStarComp Λ π v) L (reg Λ Y)
    (i ≫ mapOver Λ q (π ≫ v) r h)
  rw [CondensedRing.conjugateIsoEquiv_upperStarComp] at hh
  simp only [Adjunction.comp_homEquiv, Equiv.symm_trans_apply] at hh
  change (CondensedRing.upperStar Λ π).map
      ((CondensedRing.upperStar Λ v).map
        ((i ≫ mapOver Λ q (π ≫ v) r h) ≫
          (CondensedRing.lowerStarComp Λ π v).inv.app (reg Λ Y)) ≫
        (CondensedRing.upperStarLowerStarAdjunction Λ v).counit.app _) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app _ =
    (CondensedRing.upperStarComp Λ π v).inv.app L ≫
      (CondensedRing.upperStar Λ (π ≫ v)).map (i ≫ mapOver Λ q (π ≫ v) r h) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ (π ≫ v)).counit.app _ at hh
  simp only [Category.assoc] at hh
  rw [rootMap, hh]
  simp only [Functor.map_comp, Category.assoc]
  rw [mapOver_adjoint]
  unfold regularPullIso
  rfl

private theorem rootMap_comp {X Y A : Scheme.{u}}
    (π : Y ⟶ X) (v : X ⟶ A) (q : A ⟶ A)
    (r : Y ⟶ A) (h : r ≫ q = π ≫ v) {L : modules Λ A}
    (i : L ⟶ (CondensedRing.lowerStar Λ q).obj (reg Λ A))
    (τ : Y ⟶ Y) (hτ : τ ≫ π = π) (σ : A ⟶ A) (hσ : σ ≫ q = q)
    (c : MonObj.Γ Λ) (hc : τ ≫ r = r ≫ σ)
    (hi : i ≫ mapOver Λ q q σ hσ = c • i) :
    rootMap Λ π v q r h i ≫ mapOver Λ π π τ hτ =
      c • rootMap Λ π v q r h i := by
  have hn := (CondensedRing.upperStarLowerStarAdjunction Λ v).counit.naturality
    (mapOver Λ π π τ hτ)
  simp only [Functor.comp_map, Functor.id_map] at hn
  have e₁ : (CondensedRing.lowerStarComp Λ π v).inv.app (reg Λ Y) ≫
      (CondensedRing.lowerStar Λ v).map (mapOver Λ π π τ hτ) =
    mapOver Λ (π ≫ v) (π ≫ v) τ (by rw [← Category.assoc, hτ]) ≫
      (CondensedRing.lowerStarComp Λ π v).inv.app (reg Λ Y) := by
    apply (NatIso.cancel_natIso_hom_right (CondensedRing.lowerStarComp Λ π v)
      (X := reg Λ Y) _ _).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [mapOver_push]
    simp only [Iso.inv_hom_id_app_assoc]
  have e₂ : mapOver Λ q (π ≫ v) r h ≫
      mapOver Λ (π ≫ v) (π ≫ v) τ (by rw [← Category.assoc, hτ]) =
    mapOver Λ q q σ hσ ≫ mapOver Λ q (π ≫ v) r h := by
    rw [← mapOver_comp, ← mapOver_comp]
    exact mapOver_congr Λ _ _ hc _ _
  rw [rootMap, Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp,
    Category.assoc, Category.assoc, e₁, reassoc_of% e₂,
    ← Category.assoc i, hi, Linear.smul_comp, Functor.map_smul, Linear.smul_comp]


variable (k : Type u) [Field k] [Fintype k]

/-- The defining composite of a deck translation, as in
`ProEtale.condensedArtinSchreierTranslationAction`, is `mapOver`. -/
private theorem deck_chain_mapOver {X Y : Scheme.{u}} (f : X ⟶ Y) (g : X ⟶ X) (hg : g ≫ f = f) :
    (CondensedRing.lowerStar Λ f).map
        (((CondensedRing.upperStarLowerStarAdjunction Λ g).homEquiv
          (Mod.regular (condensedRingObj Λ X))
          (𝟙_ (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))))
          (Functor.Monoidal.εIso (CondensedRing.upperStar Λ g)).inv) ≫
      (CondensedRing.lowerStarComp Λ g f).hom.app
        (𝟙_ (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) ≫
      eqToHom (congrArg (fun t ↦ (CondensedRing.lowerStar Λ t).obj
        (Mod.regular (condensedRingObj Λ X))) hg) = mapOver Λ f f g hg := by
  rw [mapOver, lowerStarCongr_app]
  rfl

private theorem translation_mapOver (a : k) :
    (ProEtale.condensedArtinSchreierTranslationAction Λ k a).asHom =
      mapOver Λ
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
        (Etale.artinSchreierTranslation k a)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k a) :=
  deck_chain_mapOver Λ _ _ _

private theorem translation_add (a b : k) :
    (ProEtale.condensedArtinSchreierTranslationAction Λ k a).asHom ≫
      (ProEtale.condensedArtinSchreierTranslationAction Λ k b).asHom =
        (ProEtale.condensedArtinSchreierTranslationAction Λ k (a + b)).asHom := by
  rw [translation_mapOver, translation_mapOver, translation_mapOver, ← mapOver_comp]
  apply mapOver_congr
  rw [← Etale.artinSchreierTranslation_add, add_comm]

/- Reindexing the character average gives the eigenrelation on its image. -/
private theorem sum_eigen
    {C : Type*} [Category C] [Preadditive C]
    {R : Type*} [CommRing R] [Linear R C]
    {K : Type*} [AddCommGroup K] [Fintype K]
    {P : C} (τ : K → (P ⟶ P)) (hτ : ∀ a b, τ a ≫ τ b = τ (a + b))
    (ψ : AddChar K R) (q : R) (b : K) :
    (∑ a : K, (q * ψ (-a)) • τ a) ≫ τ b =
      ψ b • (∑ a : K, (q * ψ (-a)) • τ a) := by
  classical
  simp only [Preadditive.sum_comp, Linear.smul_comp, hτ, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun a ↦ ?_
  simp only [Equiv.coe_addRight, neg_add_rev]
  congr 1
  have hb : ψ b * ψ (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [AddChar.map_add_eq_mul]
  symm
  calc
    _ = (q * ψ (-a)) * (ψ b * ψ (-b)) := by ring
    _ = _ := by rw [hb, mul_one]

private theorem image_eigen
    [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (ψ : AddChar k (MonObj.Γ Λ)) (b : k) :
    image.ι (ProEtale.condensedArtinSchreierProjector Λ k ψ).asHom ≫
      (ProEtale.condensedArtinSchreierTranslationAction Λ k b).asHom =
        ψ b • image.ι (ProEtale.condensedArtinSchreierProjector Λ k ψ).asHom := by
  classical
  rw [← cancel_epi (factorThruImage _), image.fac_assoc, Linear.comp_smul, image.fac]
  have hp : (ProEtale.condensedArtinSchreierProjector Λ k ψ).asHom =
      ∑ a : k, (⅟(Fintype.card k : MonObj.Γ Λ) * ψ (-a)) •
        (ProEtale.condensedArtinSchreierTranslationAction Λ k a).asHom := by
    simpa only [End.sum_asHom, End.smul_asHom] using
      congrArg End.asHom (ProEtale.condensedArtinSchreierProjector_eq_sum Λ k ψ)
  simpa only [hp] using sum_eigen
    (fun a ↦ (ProEtale.condensedArtinSchreierTranslationAction Λ k a).asHom)
    (translation_add Λ k)
    ψ (⅟(Fintype.card k : MonObj.Γ Λ)) b

local notation "𝔸₁[" K "]" => 𝔸(PUnit; Spec (CommRingCat.of K))

private theorem eigenmap_of_smul {X : Scheme.{u}} (Y : Over X)
    {G : Type u} [AddCommGroup G] [Fintype G]
    (σ : Multiplicative G →* Aut Y) (χ : AddChar G (MonObj.Γ Λ))
    {F : modules Λ X} (φ : F ⟶ (CondensedRing.lowerStar Λ Y.hom).obj (reg Λ Y.left))
    (hφ : ∀ a : G, φ ≫ mapOver Λ Y.hom Y.hom
      (σ (Multiplicative.ofAdd a)).asIso.hom.left (Over.w _) = χ a • φ)
    [IsIso ((CondensedRing.upperStar Λ Y.hom).map φ ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (reg Λ Y.left))] :
    CondensedEigenmap Λ Y G σ χ φ := by
  dsimp only [CondensedEigenmap, condensedUnit]
  constructor
  · intro a
    rw [pull_eq_mapOver, scalarEnd, Functor.map_smul, CategoryTheory.Functor.map_id,
      Linear.comp_smul, Category.comp_id]
    exact hφ a
  · infer_instance

-- Give the universal inclusion its concrete direct-image type before transporting it.
private def asInclusion (ψ : AddChar k (MonObj.Γ Λ)) :
    ProEtale.condensedArtinSchreierSheaf Λ k ψ ⟶
      (CondensedRing.lowerStar Λ
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj
        (reg Λ (𝔸₁[k])) :=
  image.ι (ProEtale.condensedArtinSchreierProjector Λ k ψ).asHom

private theorem asInclusion_evaluation
    [Invertible (Fintype.card k : MonObj.Γ Λ)] (ψ : AddChar k (MonObj.Γ Λ)) :
    IsIso ((CondensedRing.upperStar Λ
      (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).map
        (asInclusion Λ k ψ) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).counit.app
        (reg Λ (𝔸₁[k]))) := by
  dsimp only [asInclusion, ProEtale.condensedArtinSchreierSheaf, reg]
  exact ProEtale.condensedArtinSchreierProjector_evaluation Λ k ψ

private theorem asRootMap_comp
    [Invertible (Fintype.card k : MonObj.Γ Λ)]
    {X Y : Scheme.{u}} (π : Y ⟶ X) (v : X ⟶ 𝔸₁[k])
    (r : Y ⟶ 𝔸₁[k])
    (hr : r ≫ AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k) = π ≫ v)
    (ψ : AddChar k (MonObj.Γ Λ)) (τ : Y ⟶ Y) (hτ : τ ≫ π = π) (b : k)
    (hb : τ ≫ r = r ≫ Etale.artinSchreierTranslation k b) :
    rootMap Λ π v
      (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) r hr
      (L := ProEtale.condensedArtinSchreierSheaf Λ k ψ) (asInclusion Λ k ψ) ≫ mapOver Λ π π τ hτ =
      ψ b • rootMap Λ π v
      (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) r hr
      (L := ProEtale.condensedArtinSchreierSheaf Λ k ψ) (asInclusion Λ k ψ) := by
  apply rootMap_comp Λ π v
    (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) r hr
    (L := ProEtale.condensedArtinSchreierSheaf Λ k ψ) (asInclusion Λ k ψ)
    τ hτ (Etale.artinSchreierTranslation k b)
    (Etale.artinSchreierTranslation_comp_artinSchreierMap k b) (ψ b) hb
  rw [← translation_mapOver]
  simpa only [asInclusion, ProEtale.condensedArtinSchreierSheaf] using image_eigen Λ k ψ b

@[irreducible] private def rootTrivialization {X Y A : Scheme.{u}}
    (π : Y ⟶ X) (v : X ⟶ A) (q : A ⟶ A)
    (r : Y ⟶ A) (h : r ≫ q = π ≫ v) {L : modules Λ A}
    (i : L ⟶ (CondensedRing.lowerStar Λ q).obj (reg Λ A))
    (hi : IsIso ((CondensedRing.upperStar Λ q).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ q).counit.app (reg Λ A))) :
    (CondensedRing.upperStar Λ π).obj ((CondensedRing.upperStar Λ v).obj L) ≅ reg Λ Y := by
  let := hi
  exact (CondensedRing.upperStarComp Λ π v).symm.app L ≪≫
    eqToIso (congrArg (fun w : Y ⟶ A ↦ (CondensedRing.upperStar Λ w).obj L) h.symm) ≪≫
    (CondensedRing.upperStarComp Λ r q).app L ≪≫
    (CondensedRing.upperStar Λ r).mapIso (asIso
      ((CondensedRing.upperStar Λ q).map i ≫
        (CondensedRing.upperStarLowerStarAdjunction Λ q).counit.app (reg Λ A))) ≪≫
    regularPullIso Λ r

private theorem rootTrivialization_eq {X Y A : Scheme.{u}}
    (π : Y ⟶ X) (v : X ⟶ A) (q : A ⟶ A)
    (r : Y ⟶ A) (h : r ≫ q = π ≫ v) {L : modules Λ A}
    (i : L ⟶ (CondensedRing.lowerStar Λ q).obj (reg Λ A))
    (hi : IsIso ((CondensedRing.upperStar Λ q).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ q).counit.app (reg Λ A))) :
    (CondensedRing.upperStar Λ π).map (rootMap Λ π v q r h i) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (reg Λ Y) =
        (rootTrivialization Λ π v q r h i hi).hom := by
  rw [rootMap_adjoint, reassoc_of% (sheet_evaluation Λ q r (π ≫ v) h i)]
  simp only [rootTrivialization, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    eqToIso.hom, Functor.mapIso_hom, asIso_hom]

private theorem isIso_of_eq {C : Type*} [Category C] {M N : C}
    {f g : M ⟶ N} (h : f = g) (hg : IsIso g) : IsIso f := by
  cases h
  exact hg

private theorem rootMap_adjoint_iso {X Y A : Scheme.{u}}
    (π : Y ⟶ X) (v : X ⟶ A) (q : A ⟶ A)
    (r : Y ⟶ A) (h : r ≫ q = π ≫ v) {L : modules Λ A}
    (i : L ⟶ (CondensedRing.lowerStar Λ q).obj (reg Λ A))
    (hi : IsIso ((CondensedRing.upperStar Λ q).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ q).counit.app (reg Λ A))) :
    IsIso ((CondensedRing.upperStar Λ π).map (rootMap Λ π v q r h i) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (reg Λ Y)) := by
  exact isIso_of_eq (rootTrivialization_eq Λ π v q r h i hi) inferInstance

private theorem asRootMap_isIso
    [Invertible (Fintype.card k : MonObj.Γ Λ)]
    {X Y : Scheme.{u}} (π : Y ⟶ X) (v : X ⟶ 𝔸₁[k])
    (r : Y ⟶ 𝔸₁[k])
    (hr : r ≫ AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k) = π ≫ v)
    (ψ : AddChar k (MonObj.Γ Λ)) :
    IsIso ((CondensedRing.upperStar Λ π).map (rootMap Λ π v
      (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) r hr
      (L := ProEtale.condensedArtinSchreierSheaf Λ k ψ) (asInclusion Λ k ψ)) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (reg Λ Y)) := by
  exact rootMap_adjoint_iso Λ π v
    (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) r hr
    (L := ProEtale.condensedArtinSchreierSheaf Λ k ψ) (asInclusion Λ k ψ)
    (asInclusion_evaluation Λ k ψ)

section TraceComparison

variable (k₁ : Type u) [Field k₁] [Fintype k₁]

/-- The translations `x ↦ x + a`, `a ∈ k₁`, as automorphisms of the Artin–Schreier cover
`x ↦ x^{q₁} - x` of `𝔸¹_{k₁}`. -/
private def coverAction : Multiplicative k₁ →* Aut (Over.mk
    (AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k₁)) (Fintype.card k₁))) where
  toFun a := Aut.of
    { hom := Over.homMk (Etale.artinSchreierTranslation k₁ a.toAdd)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k₁ _)
      inv := Over.homMk (Etale.artinSchreierTranslation k₁ (-a.toAdd))
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k₁ _)
      hom_inv_id := by
        ext
        simp only [Over.comp_left, Over.homMk_left, Over.id_left]
        rw [← Etale.artinSchreierTranslation_add, add_neg_cancel,
          Etale.artinSchreierTranslation_zero]
        rfl
      inv_hom_id := by
        ext
        simp only [Over.comp_left, Over.homMk_left, Over.id_left]
        rw [← Etale.artinSchreierTranslation_add, neg_add_cancel,
          Etale.artinSchreierTranslation_zero]
        rfl }
  map_one' := by
    ext
    exact Etale.artinSchreierTranslation_zero k₁
  map_mul' a b := by
    ext
    change Etale.artinSchreierTranslation k₁ (a.toAdd + b.toAdd) =
      Etale.artinSchreierTranslation k₁ b.toAdd ≫ Etale.artinSchreierTranslation k₁ a.toAdd
    rw [add_comm, Etale.artinSchreierTranslation_add]

private theorem coverAction_transitive (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s t : Spec (.of Ω) ⟶ (Over.mk
      (AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k₁)) (Fintype.card k₁))).left)
    (h : s ≫ (Over.mk
      (AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k₁)) (Fintype.card k₁))).hom =
      t ≫ (Over.mk
        (AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k₁)) (Fintype.card k₁))).hom) :
    ∃ a : k₁, s = t ≫ (coverAction k₁ (Multiplicative.ofAdd a)).asIso.hom.left := by
  obtain ⟨a, ha⟩ := Etale.exists_eq_comp_artinSchreierTranslation t s h.symm
  exact ⟨a, ha⟩

/-- The Artin–Schreier cover `x ↦ x^{q₁} - x` of `𝔸¹_{k₁}` as an object over `𝔸¹_{k₁}`. -/
private abbrev coverY : Over 𝔸(PUnit.{u + 1}; Spec (.of k₁)) :=
  Over.mk (AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k₁)) (Fintype.card k₁))

theorem id_comp_artinSchreierMap_cover :
    𝟙 _ ≫ AffineSpace.artinSchreierMap PUnit (Spec (.of k₁)) (Fintype.card k₁) =
      (coverY k₁).hom ≫ 𝟙 𝔸(PUnit.{u + 1}; Spec (.of k₁)) := by
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- The root map of the Artin–Schreier sheaf of `χ₁` along the identity root of the cover is an
eigenmap of character `χ₁`. -/
private theorem identity_eigenmap [Invertible (Fintype.card k₁ : MonObj.Γ Λ)]
    (χ₁ : AddChar k₁ (MonObj.Γ Λ)) :
    CondensedEigenmap Λ (coverY k₁) k₁ (coverAction k₁) χ₁
      (rootMap Λ (coverY k₁).hom (𝟙 _)
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k₁)) (Fintype.card k₁)) (𝟙 _)
        (id_comp_artinSchreierMap_cover k₁)
        (L := ProEtale.condensedArtinSchreierSheaf Λ k₁ χ₁) (asInclusion Λ k₁ χ₁)) := by
  have : IsIso ((CondensedRing.upperStar Λ (coverY k₁).hom).map
      (rootMap Λ (coverY k₁).hom (𝟙 _)
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k₁)) (Fintype.card k₁)) (𝟙 _)
        (id_comp_artinSchreierMap_cover k₁)
        (L := ProEtale.condensedArtinSchreierSheaf Λ k₁ χ₁) (asInclusion Λ k₁ χ₁)) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ (coverY k₁).hom).counit.app
        (reg Λ (coverY k₁).left)) :=
    asRootMap_isIso Λ k₁ (coverY k₁).hom (𝟙 _) (𝟙 _) (id_comp_artinSchreierMap_cover k₁) χ₁
  exact eigenmap_of_smul Λ (coverY k₁) (coverAction k₁) _ _ fun a ↦
    asRootMap_comp Λ k₁ (coverY k₁).hom (𝟙 _) (𝟙 _) (id_comp_artinSchreierMap_cover k₁) χ₁ _
      (Over.w _) a (by rw [Category.comp_id, Category.id_comp]; rfl)

variable (k : Type u) [Field k] [Fintype k] [Algebra k k₁]

/-- The root map of the pulled-back Artin–Schreier sheaf of `χ` along the trace root is an
eigenmap of character `χ ∘ Tr_{k₁/k}`. -/
private theorem pulled_eigenmap [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (χ : AddChar k (MonObj.Γ Λ)) :
    CondensedEigenmap Λ (coverY k₁) k₁ (coverAction k₁)
      (χ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom)
      (rootMap Λ (coverY k₁).hom (AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (traceRoot k k₁)
        (traceRoot_comp_artinSchreierMap k k₁)
        (L := ProEtale.condensedArtinSchreierSheaf Λ k χ) (asInclusion Λ k χ)) := by
  have : IsIso ((CondensedRing.upperStar Λ (coverY k₁).hom).map
      (rootMap Λ (coverY k₁).hom (AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (traceRoot k k₁)
        (traceRoot_comp_artinSchreierMap k k₁)
        (L := ProEtale.condensedArtinSchreierSheaf Λ k χ) (asInclusion Λ k χ)) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ (coverY k₁).hom).counit.app
        (reg Λ (coverY k₁).left)) :=
    asRootMap_isIso Λ k (coverY k₁).hom (AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁)))) (traceRoot k k₁)
      (traceRoot_comp_artinSchreierMap k k₁) χ
  exact eigenmap_of_smul Λ (coverY k₁) (coverAction k₁) _ _ fun a ↦
    asRootMap_comp Λ k (coverY k₁).hom (AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁)))) (traceRoot k k₁)
      (traceRoot_comp_artinSchreierMap k k₁) χ _ (Over.w _)
      (Algebra.trace k k₁ a) (artinSchreierTranslation_comp_traceRoot k k₁ a)

end TraceComparison

end RootMaps

section Main

open ProEtale ProEtale.CondensedRing AlgebraicGeometry.ArtinSchreierTrace

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]

/-- For finite fields `k ⊂ k₁`, a commutative condensed
ring object `Λ` in which `card k` and `card k₁` are invertible and a character
`χ : k → Γ(Λ)`, the pullback along `𝔸¹_{k₁} → 𝔸¹_k` of the Artin–Schreier sheaf of `χ` is the
Artin–Schreier sheaf of `χ ∘ Tr_{k₁/k}` on `𝔸¹_{k₁}`. The character agrees with the additive case
of Laumon's Frobenius trace formula (1.1.3.3), p. 139. -/
theorem nonempty_upperStar_condensedArtinSchreierSheaf_iso
    [Invertible (Fintype.card k : MonObj.Γ Λ)] [Invertible (Fintype.card k₁ : MonObj.Γ Λ)]
    (χ : AddChar k (MonObj.Γ Λ)) :
    Nonempty ((CondensedRing.upperStar Λ
        (AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))).obj
        (ProEtale.condensedArtinSchreierSheaf Λ k χ) ≅
      ProEtale.condensedArtinSchreierSheaf Λ k₁
        (χ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom)) := by
  obtain ⟨hfin, het, hsurj, -, -⟩ := AffineSpace.finiteField_artinSchreier_map k₁
  have : IsFinite (coverY k₁).hom := hfin
  have : Etale (coverY k₁).hom := het
  obtain ⟨U₁, hU₁⟩ := condensed_isotypic_recognition Λ (coverY k₁) hsurj k₁ (coverAction k₁) _
    (isUnit_of_invertible _) (coverAction_transitive k₁) _ (pulled_eigenmap Λ k₁ k χ)
  obtain ⟨U₂, hU₂⟩ := condensed_isotypic_recognition Λ (coverY k₁) hsurj k₁ (coverAction k₁) _
    (isUnit_of_invertible _) (coverAction_transitive k₁) _ (identity_eigenmap Λ k₁ _)
  obtain ⟨e₁⟩ := condensedArtinSchreier_tensor_add_of_local_map Λ _ U₁ hU₁
  obtain ⟨e₂⟩ := condensedArtinSchreier_tensor_add_of_local_map Λ _ U₂ hU₂
  exact ⟨e₁ ≪≫ e₂.symm ≪≫ (CondensedRing.upperStarId Λ _).app _⟩

end Main

end Langlands.Henniart.Laumon
