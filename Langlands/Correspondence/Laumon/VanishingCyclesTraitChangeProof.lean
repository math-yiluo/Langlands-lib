import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.Laumon.ClosurePowerMap
import Langlands.Correspondence.Laumon.EndProjectiveStalk
import WeilConjectures.SixFunctors.NearbyCycles.TraitChangeFiniteCoefficient
import Langlands.Tactic.ExactModProofs

/-!
# Change of strictly henselian trait for vanishing cycles, finite coefficients: proof

The theorem `vanishingCyclesTraitChange` proves `VanishingCyclesTraitChangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`), after SGA 4½, *Th. finitude*,
Proposition 3.7: for the model `M_a = algebraicTraitNearbyModel ι f`, a morphism of models
`ψ : selfNearbyModel j i ⟶ M_a` over a change of strictly henselian traits, and a complex `K`
whose restriction to the geometric generic fibre of `M_a` is bounded below of étale origin with
finite coefficients `T`, the pullback along `gs` of the vanishing-cycles triangle of `M_a` at `K`
maps to the chosen triangle on the specialization of `selfNearbyModel j i` at the pullback of
`K`, with invertible second and third components.

* `selfModelSpecialization_eq`, `algebraicChartSpecialization_eq`: on both models the
  specialization map is `Li^*` of the unit of `Lj^* ⊣ Rj_*`.
* `algebraicChartSpecialization_pullbackExchange`: specialization commutes with the pullback
  exchange of `ψ`, by the lemma `pullbackExchange_aux` about mates in arbitrary categories.
* `exists_algebraicChartVanishingTriangle_hom` and its variant
  `exists_algebraicChartVanishingTriangle_hom_of_isIso`: this square extends to a morphism of
  distinguished triangles, whose third component is invertible when the second is.
* `isIso_algebraicTraitNearbyModel_pullbackExchange`: the pullback exchange of `ψ` is invertible
  at `K`, by weil-conjectures' `isIso_pullbackExchange_app_of_isPullback_trait_finite` for the
  model `M_a`, whose generic field `Ω_a` is algebraically closed.
* `exists_algebraicChartVanishingTriangle_hom_finite`, `vanishingCyclesTraitChange`: the
  conclusion for `Λ = Profinite.continuousMapRingObj T`.

The specialization and triangle lemmas `selfModelSpecialization_eq`,
`algebraicChartSpecialization_eq`, `algebraicChartSpecialization_pullbackExchange`,
`exists_algebraicChartVanishingTriangle_hom` and
`exists_algebraicChartVanishingTriangle_hom_of_isIso` are stated for an arbitrary commutative
condensed ring `Λ`. The invertibility of the pullback exchange,
`isIso_algebraicTraitNearbyModel_pullbackExchange`, is proved only for
`Λ = Profinite.continuousMapRingObj T` with `T` finite, at complexes whose restriction to the
geometric generic fibre of `M_a` is bounded below of étale origin. At
`Λ = Profinite.continuousMapRingObj T` the conclusion of
`exists_algebraicChartVanishingTriangle_hom_of_isIso` differs from the text of the statement
only in nested proofs: in the instances `MonObj (Profinite.continuousMapRingObj T)`, proofs
whose propositions are written with `Ab` in one and with `AddCommGrpCat` in the other, and
auxiliary theorems of the statement's module in place of proofs elaborated here. The tactic
`exact_mod_closed_proofs` of this file and the Library tactic `exact_mod_proofs` pass between
the two by casts whose kernel check compares only the differing proofs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

/-! The two lemmas of this section are those of the same names in
`Langlands.Correspondence.Laumon.NearbySpecializationProof`, where they are private. -/

/-- `I(u ≫ R(e⁻¹)) = I(u)` for an automorphism `e` whose underlying morphism is the identity. -/
private lemma map_comp_map_inv_aux {C D E : Type*} [Category C] [Category D] [Category E]
    (I : D ⥤ E) (R : C ⥤ D) {K : D} {Y : C} (u : K ⟶ R.obj Y) (e : Y ≅ Y)
    (he : e.hom = 𝟙 Y) : I.map (u ≫ R.map e.inv) = I.map u := by
  have : e.inv = 𝟙 Y :=
    calc e.inv = e.inv ≫ e.hom := by rw [he, Category.comp_id]
      _ = 𝟙 Y := e.inv_hom_id
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Specialization `σₙ = Liₙ(ηₙ) : Liₙ ⟶ Ψₙ = Ljₙ ⋙ Rjₙ ⋙ Liₙ`, with `ηₙ` the unit of
`Ljₙ ⊣ Rjₙ`, commutes with the exchange morphism
`α = (Lj₂ ⋙ Rj₂) ◁ ψ.hom ≫ (Lj₂ ◁ mate(θ.hom) ≫ θ⁻¹ ▷ Rj₁) ▷ Li₁ : Ψ₂ ⋙ La' ⟶ Lt ⋙ Ψ₁`:
`La'(σ₂ K) ≫ α_K = ψ_K ≫ σ₁(Lt K)`. The data are given up to equality and `HEq`, so that the
lemma applies to definitions that unfold to these composites. -/
private lemma pullbackExchange_aux {DT₂ DT₁ DG₂ DG₁ DS₂ DS₁ : Type*} [Category DT₂]
    [Category DT₁] [Category DG₂] [Category DG₁] [Category DS₂] [Category DS₁]
    {Lj₂ : DT₂ ⥤ DG₂} {Rj₂ : DG₂ ⥤ DT₂} {Lj₁ : DT₁ ⥤ DG₁} {Rj₁ : DG₁ ⥤ DT₁}
    {Lt : DT₂ ⥤ DT₁} {Lg : DG₂ ⥤ DG₁} {Li₂ : DT₂ ⥤ DS₂} {Li₁ : DT₁ ⥤ DS₁} {La' : DS₂ ⥤ DS₁}
    (Ψ₂ : DT₂ ⥤ DS₂) (Ψ₁ : DT₁ ⥤ DS₁) (ψ : Li₂ ⋙ La' ≅ Lt ⋙ Li₁) (α : Ψ₂ ⋙ La' ⟶ Lt ⋙ Ψ₁)
    (adj₂ : Lj₂ ⊣ Rj₂) (adj₁ : Lj₁ ⊣ Rj₁)
    (hΨ₂ : Ψ₂ = Lj₂ ⋙ Rj₂ ⋙ Li₂) (hΨ₁ : Ψ₁ = Lj₁ ⋙ Rj₁ ⋙ Li₁)
    (θ : Lt ⋙ Lj₁ ≅ Lj₂ ⋙ Lg) (θε : Lj₂ ⋙ Lg ≅ Lt ⋙ Lj₁) (hθε : θε = θ.symm)
    (hα : HEq α (Functor.whiskerLeft (Lj₂ ⋙ Rj₂) ψ.hom ≫
      Functor.whiskerRight (Functor.whiskerLeft Lj₂ (mateEquiv adj₂ adj₁ θ.hom) ≫
        Functor.whiskerRight θε.hom Rj₁) Li₁ :
          (Lj₂ ⋙ Rj₂ ⋙ Li₂) ⋙ La' ⟶ Lt ⋙ Lj₁ ⋙ Rj₁ ⋙ Li₁))
    (σ₂ : ∀ K, Li₂.obj K ⟶ Ψ₂.obj K)
    (hσ₂ : ∀ K, HEq (σ₂ K) (Li₂.map (adj₂.unit.app K) : Li₂.obj K ⟶ (Lj₂ ⋙ Rj₂ ⋙ Li₂).obj K))
    (σ₁ : ∀ K, Li₁.obj K ⟶ Ψ₁.obj K)
    (hσ₁ : ∀ K, HEq (σ₁ K) (Li₁.map (adj₁.unit.app K) : Li₁.obj K ⟶ (Lj₁ ⋙ Rj₁ ⋙ Li₁).obj K))
    (K : DT₂) :
    La'.map (σ₂ K) ≫ α.app K = ψ.hom.app K ≫ σ₁ (Lt.obj K) := by
  subst hΨ₂ hΨ₁ hθε
  obtain rfl := eq_of_heq hα
  obtain rfl : σ₂ = fun K ↦ Li₂.map (adj₂.unit.app K) := funext fun K ↦ eq_of_heq (hσ₂ K)
  obtain rfl : σ₁ = fun K ↦ Li₁.map (adj₁.unit.app K) := funext fun K ↦ eq_of_heq (hσ₁ K)
  have nat := ψ.hom.naturality (adj₂.unit.app K)
  simp only [Functor.comp_map] at nat
  have hu := unit_mateEquiv adj₂ adj₁ θ.hom K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp only [Functor.comp_obj, Functor.id_obj] at nat hu ⊢
  rw [reassoc_of% nat, ← Li₁.map_comp, reassoc_of% hu, ← Rj₁.map_comp, Iso.symm_hom,
    Iso.hom_inv_id_app]
  simp

end Abstract

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Specialization on `selfNearbyModel j i` is the restriction to `Z'` of the unit of
`Lj^* ⊣ Rj_*`. -/
theorem selfModelSpecialization_eq {Z Z' G : Scheme.{u}} (j : G ⟶ Z) (i : Z' ⟶ Z)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    selfModelSpecialization Λ j i K =
      L((i)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ j).unit.app K) :=
  map_comp_map_inv_aux _ _ _ _
    (leftDerivedUpperStarCompOfEq_hom_app_comp_map_leftDerivedUpperStarId_self Λ
      (Category.comp_id j) K)

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- Specialization on the model `M_a` with geometric generic field `Ω_a` is the restriction to the
special fibre of the unit of `Lj^* ⊣ Rj_*`. -/
theorem algebraicChartSpecialization_eq
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    algebraicChartSpecialization Λ f K =
      L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (algebraicTraitNearbyModel ι f).j).unit.app K) :=
  map_comp_map_inv_aux _ _ _ _
    (leftDerivedUpperStarCompOfEq_hom_app_comp_map_leftDerivedUpperStarId_self Λ
      (Category.comp_id (algebraicTraitNearbyModel ι f).j) K)

/-- Specialization on `M_a` and on `selfNearbyModel j i` commutes with the pullback exchange of a
morphism of models `selfNearbyModel j i ⟶ M_a` whose map of total spaces is `gt`. -/
theorem algebraicChartSpecialization_pullbackExchange {Z Z' G : Scheme.{u}} (j : G ⟶ Z)
    (i : Z' ⟶ Z) {gt : Z ⟶ strictChart ι f} {gs : Z' ⟶ strictChartSpecial ι f}
    (ψ : (selfNearbyModel j i).Hom (algebraicTraitNearbyModel ι f) gt gs) (hψ : ψ.total = gt)
    (sq : CommSq i gs gt (algebraicTraitNearbyModel ι f).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    L((gs)^*⟦Λ⟧).map (algebraicChartSpecialization Λ f K) ≫ (ψ.pullbackExchange Λ).app K =
      (pullbackSquareComparison Λ sq).hom.app K ≫
        selfModelSpecialization Λ j i (L((gt)^*⟦Λ⟧).obj K) := by
  obtain ⟨t, g, hj, hi, hε⟩ := ψ
  change t = gt at hψ
  subst gt
  generalize hα : NearbyCyclesModel.Hom.pullbackExchange Λ
    (⟨t, g, hj, hi, hε⟩ : (selfNearbyModel j i).Hom (algebraicTraitNearbyModel ι f) t gs) = α
  generalize hψ : pullbackSquareComparison Λ sq = ψ
  exact pullbackExchange_aux
      ((algebraicTraitNearbyModel ι f).nearbyCycles Λ) ((selfNearbyModel j i).nearbyCycles Λ) ψ α
      (derivedUpperStarLowerStarAdjunction Λ (algebraicTraitNearbyModel ι f).j)
      (derivedUpperStarLowerStarAdjunction Λ j) rfl rfl
      (pullbackSquareComparison Λ ⟨hj⟩)
      (pullbackSquareComparison Λ ⟨hε.symm⟩) (pullbackSquareComparison_flip Λ ⟨hj⟩)
      (by subst hα hψ; exact HEq.rfl)
      (algebraicChartSpecialization Λ f)
      (fun K ↦ heq_of_eq (algebraicChartSpecialization_eq Λ f K))
      (selfModelSpecialization Λ j i) (fun K ↦ heq_of_eq (selfModelSpecialization_eq Λ j i K)) K

variable (k) in
/-- The inclusion `R^nr ⟶ K^nr ⟶ Ω_a` is injective. -/
theorem injective_strictRing_algebraicGenericClosure :
    Function.Injective ((algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
      (endStrictRing k).subtype) :=
  (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).injective.comp
    Subtype.val_injective

variable (k) in
/-- `Ω_a` is algebraic over `R^nr`, acting through `K^nr`: it is algebraic over the end field
`K`, the fraction field of the end ring `R ⊆ R^nr`. -/
theorem isAlgebraic_strictRing_algebraicGenericClosure :
    letI := ((algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
      (endStrictRing k).subtype).toAlgebra
    Algebra.IsAlgebraic (endStrictRing k) (algebraicGenericClosure k) := by
  let _ : Algebra (endStrictRing k) (algebraicGenericClosure k) :=
    ((algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
      (endStrictRing k).subtype).toAlgebra
  let : Algebra (endRing k) (endStrictRing k) := (endStrictRingHom k).toAlgebra
  let : Algebra (endRing k) (algebraicGenericClosure k) :=
    ((algebraMap (endStrictRing k) (algebraicGenericClosure k)).comp
      (endStrictRingHom k)).toAlgebra
  let : Algebra (endField k) (algebraicGenericClosure k) :=
    AlgebraicClosure.instAlgebra (endGenericClosure k)
  have : IsScalarTower (endRing k) (endStrictRing k) (algebraicGenericClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (endRing k) (endField k) (algebraicGenericClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic (endField k) (algebraicGenericClosure k) :=
    isAlgebraic_endField_algebraicClosure k
  have : Algebra.IsAlgebraic (endRing k) (algebraicGenericClosure k) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := endField k)).mpr inferInstance
  refine Algebra.IsAlgebraic.extendScalars (R := endRing k) fun a b h ↦ ?_
  have h' := congrArg (fun x : endStrictRing k ↦ ((x : endUnramifiedField k) : endGenericClosure k))
    h
  exact Subtype.val_injective ((algebraMap (endField k) (endGenericClosure k)).injective h')

/-- The geometric generic fibre of `M_a` is the base change of the chart along
`Spec Ω_a ⟶ Spec K^nr ⟶ S^nr`. -/
theorem isPullback_algebraicTraitNearbyModel_j :
    IsPullback (algebraicTraitNearbyModel ι f).j
      (pullback.snd (strictChartGenericPoint ι f) (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)))))
      (strictChartStructure ι f)
      (Spec.map (CommRingCat.ofHom ((algebraMap (endUnramifiedField k)
        (algebraicGenericClosure k)).comp (endStrictRing k).subtype))) := by
  have h := (IsPullback.of_hasPullback (strictChartGenericPoint ι f) (Spec.map (CommRingCat.ofHom
    (algebraMap (endUnramifiedField k) (algebraicGenericClosure k))))).paste_horiz
      (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitGenericPoint k))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  exact h

/-- The pullback along `gs` of the vanishing-cycles triangle of `M_a` maps to the triangle on the
specialization of `selfNearbyModel j i` at the pullback of the complex along `gt`, with first two
components the comparison of the square `sq` and the pullback exchange of `ψ`; its third
component is invertible as soon as the second is. -/
theorem exists_algebraicChartVanishingTriangle_hom {Z Z' G : Scheme.{u}} (j : G ⟶ Z)
    (i : Z' ⟶ Z) {gt : Z ⟶ strictChart ι f} {gs : Z' ⟶ strictChartSpecial ι f}
    (ψ : (selfNearbyModel j i).Hom (algebraicTraitNearbyModel ι f) gt gs) (hψ : ψ.total = gt)
    (sq : CommSq i gs gt (algebraicTraitNearbyModel ι f).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    ∃ θ : (L((gs)^*⟦Λ⟧)).mapTriangle.obj (algebraicChartVanishingTriangle Λ f K) ⟶
        chosenCoconeTriangle (selfModelSpecialization Λ j i (L((gt)^*⟦Λ⟧).obj K)),
      θ.hom₁ = (pullbackSquareComparison Λ sq).hom.app K ∧
        θ.hom₂ = (ψ.pullbackExchange Λ).app K ∧ (IsIso θ.hom₂ → IsIso θ.hom₃) := by
  have hsq := algebraicChartSpecialization_pullbackExchange Λ f j i ψ hψ sq K
  have hT₁ := (L((gs)^*⟦Λ⟧)).map_distinguished _
    (chosenCoconeTriangle_distinguished (algebraicChartSpecialization Λ f K))
  have hT₂ := chosenCoconeTriangle_distinguished
    (selfModelSpecialization Λ j i (L((gt)^*⟦Λ⟧).obj K))
  obtain ⟨c₃, h₂, h₃⟩ := complete_distinguished_triangle_morphism _ _ hT₁ hT₂ _ _ hsq
  refine ⟨Triangle.homMk _ _ _ _ c₃ hsq h₂ h₃, rfl, rfl, fun h ↦ ?_⟩
  exact isIso₃_of_isIso₁₂ _ hT₁ hT₂ (Iso.isIso_hom ((pullbackSquareComparison Λ sq).app K)) h

/-- The triangle comparison of `exists_algebraicChartVanishingTriangle_hom`, with all components
of the conclusion, when the pullback exchange of `ψ` at `K` is invertible. -/
theorem exists_algebraicChartVanishingTriangle_hom_of_isIso {Z Z' G : Scheme.{u}} (j : G ⟶ Z)
    (i : Z' ⟶ Z) {gt : Z ⟶ strictChart ι f} {gs : Z' ⟶ strictChartSpecial ι f}
    (ψ : (selfNearbyModel j i).Hom (algebraicTraitNearbyModel ι f) gt gs) (hψ : ψ.total = gt)
    (sq : CommSq i gs gt (algebraicTraitNearbyModel ι f).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))))
    (hK : IsIso ((ψ.pullbackExchange Λ).app K)) :
    ∃ θ : (L((gs)^*⟦Λ⟧)).mapTriangle.obj (algebraicChartVanishingTriangle Λ f K) ⟶
        chosenCoconeTriangle (selfModelSpecialization Λ j i (L((gt)^*⟦Λ⟧).obj K)),
      θ.hom₁ = (pullbackSquareComparison Λ sq).hom.app K ∧
        θ.hom₂ = (ψ.pullbackExchange Λ).app K ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃ := by
  obtain ⟨θ, h₁, h₂, h₃⟩ := exists_algebraicChartVanishingTriangle_hom Λ f j i ψ hψ sq K
  rw [← h₂] at hK
  exact ⟨θ, h₁, h₂, hK, h₃ hK⟩

/-- The pullback exchange of a morphism of models from `selfNearbyModel j i` to `M_a`, over a
change of strictly henselian traits `R^nr ⟶ R₂` with the cartesian squares of
`VanishingCyclesTraitChangeStatement`, is invertible at complexes whose restriction to the
geometric generic fibre of `M_a` is bounded below of étale origin, with finite coefficients `T`
and a prime `p` invertible in `T` that divides every natural number whose image in the residue
field of `R^nr` vanishes. In positive residue characteristic this forces `p` to be the residue
characteristic; in residue characteristic zero the divisibility condition holds for every
prime. -/
theorem isIso_algebraicTraitNearbyModel_pullbackExchange (T : Type) [TopologicalSpace T]
    [CommRing T] [IsTopologicalRing T] [DiscreteTopology T] [Finite T]
    [IsDiscreteValuationRing (endStrictRing k)] [IsStrictlyHenselianLocalRing (endStrictRing k)]
    [LocallyOfFiniteType (strictChartStructure ι f)] [QuasiCompact (strictChartStructure ι f)]
    [IsSeparated (strictChartStructure ι f)]
    {R₂ : Type u} [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    [IsStrictlyHenselianLocalRing R₂] {ι' : endStrictRing k →+* R₂} [IsLocalHom ι']
    (hι' : Function.Injective ι')
    (hun : IsLocalRing.maximalIdeal R₂ = (IsLocalRing.maximalIdeal (endStrictRing k)).map ι')
    (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, (n : IsLocalRing.ResidueField (endStrictRing k)) = 0 → p ∣ n)
    (hpT : IsUnit (p : T)) {Ω₂ : Type u} [Field Ω₂] [IsAlgClosed Ω₂] {a₂ : R₂ →+* Ω₂}
    (ha₂ : Function.Injective a₂) (halg₂ : letI := a₂.toAlgebra; Algebra.IsAlgebraic R₂ Ω₂)
    {c : algebraicGenericClosure k →+* Ω₂}
    (hc : c.comp ((algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
      (endStrictRing k).subtype) = a₂.comp ι')
    {κ : Type u} [Field κ] [IsSepClosed κ] {b₂ : R₂ →+* κ}
    (hb₂ : RingHom.ker b₂ = IsLocalRing.maximalIdeal R₂)
    {Z Z' G : Scheme.{u}} {j : G ⟶ Z} {i : Z' ⟶ Z} {gt : Z ⟶ strictChart ι f}
    {gs : Z' ⟶ strictChartSpecial ι f}
    (ψ : (selfNearbyModel j i).Hom (algebraicTraitNearbyModel ι f) gt gs) (hψ : ψ.total = gt)
    (q₂ : Z ⟶ Spec (.of R₂)) (g₂ : G ⟶ Spec (.of Ω₂))
    (hMj : IsPullback j g₂ q₂ (Spec.map (CommRingCat.ofHom a₂))) (p₂ : Z' ⟶ Spec (.of κ))
    (hMi : IsPullback i p₂ q₂ (Spec.map (CommRingCat.ofHom b₂)))
    (hφ : IsPullback gt q₂ (strictChartStructure ι f) (Spec.map (CommRingCat.ofHom ι')))
    (hgen : ψ.generic ≫ pullback.snd (strictChartGenericPoint ι f)
          (Spec.map (CommRingCat.ofHom
            (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)))) =
        g₂ ≫ Spec.map (CommRingCat.ofHom c))
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
        Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f))))
    (hK : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T)) _
          ((finiteCoefficientDerivedEquivalence _ T).functor.obj
            (L(((algebraicTraitNearbyModel ι f).ε)^*⟦Profinite.continuousMapRingObj T⟧).obj
              K))) :
    IsIso ((ψ.pullbackExchange (Profinite.continuousMapRingObj T)).app K) := by
  have : IsAlgClosed (algebraicGenericClosure k) :=
    AlgebraicClosure.isAlgClosed (endGenericClosure k)
  have : @LocallyOfFiniteType (algebraicTraitNearbyModel ι f).total (endStrictTrait k)
      (strictChartStructure ι f) := ‹_›
  have : @QuasiCompact (algebraicTraitNearbyModel ι f).total (endStrictTrait k)
      (strictChartStructure ι f) := ‹_›
  have : @IsSeparated (algebraicTraitNearbyModel ι f).total (endStrictTrait k)
      (strictChartStructure ι f) := ‹_›
  rw [← hψ] at hφ
  exact isIso_pullbackExchange_app_of_isPullback_trait_finite T hι' hun p hp hpT
    (a₁ := (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
      (endStrictRing k).subtype)
    (injective_strictRing_algebraicGenericClosure k) ha₂
    (isAlgebraic_strictRing_algebraicGenericClosure k) halg₂ hc hb₂ ψ
    (strictChartStructure ι f) _ (isPullback_algebraicTraitNearbyModel_j f) q₂ g₂ hMj p₂ hMi
    hφ hgen K hK

section CastModClosedProofs

open Lean Meta

/-- `abstractClosedProofDiffs a b` returns `a` with every maximal closed proof subterm at which
`a` and `b` differ replaced by a new free variable, recorded with the two proofs and the type of
the proof in `a`; it fails at any other difference. -/
private partial def abstractClosedProofDiffs (a b : Expr) :
    StateRefT (Array (FVarId × Expr × Expr × Expr) × Std.HashMap (Expr × Expr) Expr) MetaM
      Expr := do
  if a == b then return a
  if let some r := (← get).2[(a, b)]? then return r
  let r ← go
  modify fun s => (s.1, s.2.insert (a, b) r)
  return r
where
  go : StateRefT (Array (FVarId × Expr × Expr × Expr) × Std.HashMap (Expr × Expr) Expr) MetaM
      Expr := do
    let a' := a.consumeMData
    let b' := b.consumeMData
    if a' == b' then return a
    if !a'.hasLooseBVars && !b'.hasLooseBVars && (← isProof a') then
      let p ← mkFreshFVarId
      let ty ← instantiateMVars (← inferType a')
      modify fun s => (s.1.push (p, a', b', ty), s.2)
      return .fvar p
    match a', b' with
    | .app f₁ x₁, .app f₂ x₂ =>
      return .app (← abstractClosedProofDiffs f₁ f₂) (← abstractClosedProofDiffs x₁ x₂)
    | .lam n t₁ c₁ bi, .lam _ t₂ c₂ _ =>
      return .lam n (← abstractClosedProofDiffs t₁ t₂) (← abstractClosedProofDiffs c₁ c₂) bi
    | .forallE n t₁ c₁ bi, .forallE _ t₂ c₂ _ =>
      return .forallE n (← abstractClosedProofDiffs t₁ t₂) (← abstractClosedProofDiffs c₁ c₂) bi
    | .proj s i e₁, .proj _ j e₂ =>
      if i == j then return .proj s i (← abstractClosedProofDiffs e₁ e₂)
      throwError "exact_mod_closed_proofs: the projections{indentExpr a'}\nand{indentExpr b'}\n\
        differ"
    | _, _ =>
      throwError "exact_mod_closed_proofs: the subterms{indentExpr a'}\nof the goal and\
        {indentExpr b'}\nof the type of the term differ and are not closed proofs"

end CastModClosedProofs

/-- `exact_mod_closed_proofs e` closes the main goal `G` with a term `e : G'` when `G` and `G'`
are the same expression except at closed proof subterms (proofs with no loose bound variables).
With `r₁, …, rₙ` the differing proofs of `G` and `q₁, …, qₙ` those of `G'`, it adds an auxiliary
motive `M` with `M r₁ … rₙ` unfolding to `G` and `M q₁ … qₙ` unfolding to `G'`, the `i`-th hole
having the type of `rᵢ`, and closes the goal with `Eq.mp (Eq.refl (M r₁ … rₙ)) e`. The kernel
then compares `M r₁ … rₙ` with `M q₁ … qₙ` through the arguments, by proof irrelevance, which
checks that the type of each `qᵢ` is definitionally equal to that of `rᵢ`. Unlike the Library
tactic `exact_mod_proofs` (`Langlands.Tactic.ExactModProofs`), it does not require the types of
`rᵢ` and `qᵢ` to agree syntactically, and leaves their comparison to the kernel. -/
local elab "exact_mod_closed_proofs " e:term : tactic =>
    Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let G ← Lean.instantiateMVars (← g.getType)
  let pf ← Lean.instantiateMVars (← Lean.Elab.Tactic.elabTerm e none)
  if pf.hasMVar then
    Lean.throwError "exact_mod_closed_proofs: the term{Lean.indentExpr pf}\nhas unassigned \
      metavariables"
  let G' ← Lean.instantiateMVars (← Lean.Meta.inferType pf)
  if G == G' then
    g.assign pf
    Lean.Elab.Tactic.replaceMainGoal []
    return
  let (body, holes, _) ← (abstractClosedProofDiffs G G').run (#[], {})
  let ps := holes.map fun h => Lean.Expr.fvar h.1
  let mut motive := body.abstract ps
  for h in holes.reverse, i in (List.range holes.size).reverse do
    motive := .lam (.mkSimple s!"h{i}") h.2.2.2 motive .default
  let M ← Lean.Meta.mkAuxDefinition (← Lean.mkAuxDeclName `_motive)
    (← Lean.Meta.inferType motive) motive (zetaDelta := true) (compile := false)
  let Mr := Lean.mkAppN M (holes.map (·.2.1))
  let Mq := Lean.mkAppN M (holes.map (·.2.2.1))
  let u ← Lean.Meta.getLevel G
  let h := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.mkLevelSucc u]) (Lean.mkSort u) Mr
  g.assign (Lean.mkApp4 (Lean.mkConst ``Eq.mp [u]) Mq G h pf)
  Lean.Elab.Tactic.replaceMainGoal []

/-- `exists_algebraicChartVanishingTriangle_hom_of_isIso` for the finite coefficients `T`, with
the conclusion of `VanishingCyclesTraitChangeStatement`. -/
theorem exists_algebraicChartVanishingTriangle_hom_finite (T : Type) [TopologicalSpace T]
    [CommRing T] [IsTopologicalRing T] [DiscreteTopology T] [Finite T]
    {Z Z' G : Scheme.{u}} (j : G ⟶ Z) (i : Z' ⟶ Z) {gt : Z ⟶ strictChart ι f}
    {gs : Z' ⟶ strictChartSpecial ι f}
    (ψ : (selfNearbyModel j i).Hom (algebraicTraitNearbyModel ι f) gt gs) (hψ : ψ.total = gt)
    (sq : CommSq i gs gt (algebraicTraitNearbyModel ι f).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
        Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f))))
    (hK : IsIso ((ψ.pullbackExchange (Profinite.continuousMapRingObj T)).app K)) :
      ∃ θ : (L((gs)^*⟦Profinite.continuousMapRingObj T⟧)).mapTriangle.obj
          (algebraicChartVanishingTriangle (Profinite.continuousMapRingObj T) f K) ⟶
        chosenCoconeTriangle (selfModelSpecialization (Profinite.continuousMapRingObj T) j i
          (L((gt)^*⟦Profinite.continuousMapRingObj T⟧).obj K)),
        θ.hom₁ = (pullbackSquareComparison (Profinite.continuousMapRingObj T) sq).hom.app K ∧
          θ.hom₂ = (ψ.pullbackExchange (Profinite.continuousMapRingObj T)).app K ∧
          IsIso θ.hom₂ ∧ IsIso θ.hom₃ := by
  revert K hK
  exact_mod_closed_proofs
    exists_algebraicChartVanishingTriangle_hom_of_isIso (Profinite.continuousMapRingObj T) f j i
      ψ hψ sq

/-- **Change of strictly henselian trait for vanishing cycles, finite coefficients** (SGA 4½,
*Th. finitude*, Prop. 3.7). -/
theorem vanishingCyclesTraitChange : VanishingCyclesTraitChangeStatement.{u} := by
  intro T _ _ _ _ _ k _ _ _ A _ ι X f _ _ _ R₂ _ _ _ _ ι' _ hι' hun p _ hp hpT Ω₂ _ _ a₂ ha₂
    halg₂ c hc κ _ _ b₂ hb₂ Z Z' G j i gt gs ψ hψ sq q₂ g₂ hMj p₂ hMi hφ hgen K hK
  have h := exists_algebraicChartVanishingTriangle_hom_finite f T j i ψ hψ sq K
    (isIso_algebraicTraitNearbyModel_pullbackExchange f T hι' hun p hp hpT ha₂ halg₂ hc hb₂ ψ hψ
      q₂ g₂ hMj p₂ hMi hφ hgen K hK)
  beta_reduce at h
  exact_mod_proofs h

end Langlands.Henniart.Laumon
