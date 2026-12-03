import Langlands.Correspondence.Laumon.StrictChartNearbyConstructibleProof
import Langlands.Correspondence.Laumon.NearbyGenericFibreIso
import WeilConjectures.SixFunctors.NearbyCycles.TraitChange
import WeilConjectures.TraceFormula.Specialization.NearbySmoothUnit
import WeilConjectures.Tactic.ExactModProofs

/-!
# Smooth specialization of the unit on strict charts

The specialization unit of a smooth strict chart is invertible for rational ℓ-adic
coefficients. The proof transports smooth specialization from the completed trait.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] ModuleRingedComparison.compactInternalHasDerivedCategory
  ModuleRingedComparison.compactInternalDerivedCategory
  ModuleRingedComparison.compactInternalDerivedMonoidal
  ModuleRingedComparison.compactInternalDerivedMonoidalStruct

namespace Langlands.Henniart.Laumon

private theorem isIso_of_exchange_unit_square {C : Type*} [Category* C] {A B D E F : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ E} {d : E ⟶ F} {e : F ⟶ D}
    (h : a ≫ b = c ≫ d ≫ e)
    (hb : IsIso b) (hc : IsIso c) (hd : IsIso d) (he : IsIso e) :
    IsIso a := by
  have : IsIso (a ≫ b) := h.symm ▸ (inferInstance : IsIso (c ≫ d ≫ e))
  exact IsIso.of_isIso_comp_right a b

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_unit_of_isIso_exchange
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y S : Scheme.{u}} {M : NearbyCyclesModel X S} {N : NearbyCyclesModel Y S}
    {g : X ⟶ Y} (φ : M.Hom N g (𝟙 S))
    (hM : IsIso (M.unit Λ)) (hφ : IsIso ((φ.pullbackExchange Λ).app (𝟙_ _))) :
    IsIso (N.unit Λ) :=
  isIso_of_isIso_map_leftDerivedUpperStar Λ (𝟙 S) (N.unit Λ)
    (isIso_of_exchange_unit_square (φ.map_unit_comp_pullbackExchange_app Λ) hφ
      (leftDerivedUpperStarUnitIso Λ (𝟙 S)).isIso_hom hM
      ((M.nearbyCycles Λ).mapIso (leftDerivedUpperStarUnitIso Λ g)).isIso_inv)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 120000 in
private theorem isIso_algebraicGenericFibreExchange
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {κ : Type u} [Field κ] {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    IsIso ((algebraicGenericFibreHom ι f).pullbackExchange Λ) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 (fun K ↦ ?_)
  have h := isIso_algebraicGenericFibreHom_pullbackExchange_app ι f Λ K
  cast_proofs h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 120000 in
private theorem isIso_unit_traitNearbyModel_of_isIso_algebraic
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {κ : Type u} [Field κ] {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (h : IsIso ((algebraicTraitNearbyModel ι f).unit Λ)) :
    IsIso ((traitNearbyModel ι f).unit Λ) := by
  have := isIso_algebraicGenericFibreExchange Λ ι f
  have hφ : IsIso (((algebraicGenericFibreHom ι f).pullbackExchange Λ).app (𝟙_ _)) :=
    NatIso.isIso_app_of_isIso _ _
  have transfer := isIso_unit_of_isIso_exchange Λ (M := algebraicTraitNearbyModel ι f)
    (N := traitNearbyModel ι f) (g := 𝟙 (strictChart ι f)) (algebraicGenericFibreHom ι f)
  have hs := transfer (by cast_proofs h) (by cast_proofs hφ)
  cast_proofs hs

section Rational

variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 120000 in
private theorem isIso_rational_unit_of_isIso_exchange
    {X Y S : Scheme.{u}} {M : NearbyCyclesModel X S} {N : NearbyCyclesModel Y S}
    {g : X ⟶ Y} (φ : M.Hom N g (𝟙 S))
    (hM : IsIso (M.unit Λ)) (hφ : IsIso ((φ.pullbackExchange Λ).app (𝟙_ _))) :
    IsIso (N.unit Λ) := by
  have transfer := isIso_unit_of_isIso_exchange Λ (M := M) (N := N) (g := g) φ
  have h := transfer (by cast_proofs hM) (by cast_proofs hφ)
  cast_proofs h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 120000 in
private theorem isIso_completed_unit_of_smooth
    {k : Type u} [Field k] [IsSepClosed k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Scheme.{u}} {S : Over (Spec (.of k))} {M : NearbyCyclesModel X S.left}
    {q : M.total ⟶ trait k} [Smooth q]
    {g : M.generic ⟶ Spec (.of (traitGenericField k))}
    (hM : M.IsTraitModelOver q g) :
    IsIso (M.unit Λ) := by
  have h := hM.isIso_unit_of_smooth (ℓ := ℓ)
  cast_proofs h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 120000 in
private theorem isIso_completion_exchange_at_unit
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsStrictlyHenselianLocalRing R] {k : Type u} [Field k] [IsSepClosed k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {b : R →+* PowerSeries k} [IsLocalHom b]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {a : R →+* Ω} {c : Ω →+* traitGenericField k}
    (hb : Function.Injective b) (hun : maximalIdeal (PowerSeries k) = (maximalIdeal R).map b)
    (ha : Function.Injective a) (halg : letI := a.toAlgebra; Algebra.IsAlgebraic R Ω)
    (hc : c.comp a = (algebraMap (PowerSeries k) (traitGenericField k)).comp b)
    {Y S : Scheme.{u}} (N : NearbyCyclesModel Y S) (q : N.total ⟶ Spec (.of R))
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] (g : N.generic ⟶ Spec (.of Ω))
    (hj : IsPullback N.j g q (Spec.map (CommRingCat.ofHom a))) (s : S ⟶ Spec (.of k))
    (hi : IsPullback N.i s q
      (Spec.map (CommRingCat.ofHom ((PowerSeries.constantCoeff (R := k)).comp b))))
    {Z : Scheme.{u}} {M : NearbyCyclesModel Z S} {t : Z ⟶ Y}
    (φ : M.Hom N t (𝟙 S)) (q' : M.total ⟶ trait k)
    (g' : M.generic ⟶ Spec (.of (traitGenericField k)))
    (hM : M.IsTraitModelOver (X' := Over.mk s) q' g')
    (ht : IsPullback φ.total q' q (Spec.map (CommRingCat.ofHom b)))
    (hγg : φ.generic ≫ g = g' ≫ Spec.map (CommRingCat.ofHom c)) :
    IsIso ((φ.pullbackExchange Λ).app (𝟙_ _)) := by
  have hker : RingHom.ker ((PowerSeries.constantCoeff (R := k)).comp b) = maximalIdeal R := by
    rw [← RingHom.comap_ker, ker_constantCoeff_eq_maximalIdeal, maximalIdeal_comap]
  have hB : boundedConstructible (condensedRingObj Λ N.generic)
      ((L((N.ε)^*⟦Λ⟧)).obj (𝟙_ _)) :=
    boundedConstructible_leftDerivedUpperStar_obj_unit Λ N.ε
  have hφ :=
    NearbyCyclesModel.Hom.isIso_pullbackExchange_app_of_isPullback_trait (ℓ := ℓ)
      (a₂ := algebraMap (PowerSeries k) (traitGenericField k))
      (b₂ := PowerSeries.constantCoeff (R := k))
      hb hun ha (algebraMap_traitGenericField_injective k) halg
      (isAlgebraic_traitGenericField k) hc hker (ker_constantCoeff_eq_maximalIdeal k)
      φ q g hj s hi q' g' hM.isPullback_j s hM.isPullback_i ht hγg (B := 𝟙_ _)
      (by cast_proofs hB)
  cast_proofs hφ

end Rational

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem isIso_geometricUnit_of_completion
    {ℓ : ℕ} [Fact ℓ.Prime]
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsStrictlyHenselianLocalRing R] {k : Type u} [Field k] [IsSepClosed k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {b : R →+* PowerSeries k} [IsLocalHom b]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {a : R →+* Ω} {c : Ω →+* traitGenericField k}
    (hb : Function.Injective b) (hun : maximalIdeal (PowerSeries k) = (maximalIdeal R).map b)
    (ha : Function.Injective a) (halg : letI := a.toAlgebra; Algebra.IsAlgebraic R Ω)
    (hc : c.comp a = (algebraMap (PowerSeries k) (traitGenericField k)).comp b)
    {Y S : Scheme.{u}} (N : NearbyCyclesModel Y S) (q : N.total ⟶ Spec (.of R))
    [hq : Smooth q] [hqc : QuasiCompact q] [hsep : IsSeparated q] (g : N.generic ⟶ Spec (.of Ω))
    (hj : IsPullback N.j g q (Spec.map (CommRingCat.ofHom a))) (s : S ⟶ Spec (.of k))
    (hi : IsPullback N.i s q
      (Spec.map (CommRingCat.ofHom ((PowerSeries.constantCoeff (R := k)).comp b)))) :
    IsIso (N.geometric.unit (Profinite.padicAlgClRingObj ℓ)) := by
  obtain ⟨Z, t, q', ht⟩ : ∃ (Z : Scheme.{u}) (t : Z ⟶ N.total) (q' : Z ⟶ trait k),
      IsPullback t q' q (Spec.map (CommRingCat.ofHom b)) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have : Smooth q' := MorphismProperty.of_isPullback (P := @Smooth) ht ‹_›
  have : QuasiCompact q' := MorphismProperty.of_isPullback (P := @QuasiCompact) ht ‹_›
  have : IsSeparated q' := MorphismProperty.of_isPullback (P := @IsSeparated) ht ‹_›
  obtain ⟨G, j', g', hj'⟩ : ∃ (G : Scheme.{u}) (j' : G ⟶ Z)
      (g' : G ⟶ Spec (.of (traitGenericField k))), IsPullback j' g' q' (traitGenericPoint k) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have hspecial : N.i ≫ q = (s ≫ traitClosedPoint k) ≫ Spec.map (CommRingCat.ofHom b) := by
    rw [hi.w, Category.assoc, traitClosedPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨i', hit, hiq⟩ : ∃ i' : S ⟶ Z, i' ≫ t = N.i ∧ i' ≫ q' = s ≫ traitClosedPoint k :=
    ⟨ht.lift _ _ hspecial, ht.lift_fst _ _ _, ht.lift_snd _ _ _⟩
  have hi' : IsPullback i' s q' (traitClosedPoint k) := by
    refine IsPullback.of_right ?_ hiq ht
    rw [hit, traitClosedPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact hi
  have hgeneric : (j' ≫ t) ≫ q = (g' ≫ Spec.map (CommRingCat.ofHom c)) ≫
      Spec.map (CommRingCat.ofHom a) := by
    rw [Category.assoc, ht.w, ← Category.assoc, hj'.w, Category.assoc, Category.assoc,
      traitGenericPoint, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hc]
  obtain ⟨γ, hγj, hγg⟩ : ∃ γ : G ⟶ N.generic, γ ≫ N.j = j' ≫ t ∧
      γ ≫ g = g' ≫ Spec.map (CommRingCat.ofHom c) :=
    ⟨hj.lift _ _ hgeneric, hj.lift_fst _ _ _, hj.lift_snd _ _ _⟩
  let M : NearbyCyclesModel Z (Over.mk s).left := ⟨Z, G, j', i', j'⟩
  let φ : M.Hom N.geometric t (𝟙 S) :=
    { total := t
      generic := γ
      comm_j := hγj
      comm_i := (Category.id_comp _).trans hit.symm
      comm_ε := hγj }
  have hM : M.IsTraitModelOver q' g' := ⟨inferInstance, inferInstance, inferInstance, hj', hi'⟩
  have : @LocallyOfFiniteType N.geometric.total _ q := inferInstanceAs (LocallyOfFiniteType q)
  have : @QuasiCompact N.geometric.total _ q := hqc
  have : @IsSeparated N.geometric.total _ q := hsep
  have hφ := isIso_completion_exchange_at_unit (ℓ := ℓ) hb hun ha halg hc N.geometric q g hj s hi
    φ q' g' hM ht hγg
  exact isIso_rational_unit_of_isIso_exchange φ (isIso_completed_unit_of_smooth hM) hφ

private theorem isIso_algebraicTraitNearbyModel_unit_of_smooth
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type u} [Field κ] [Finite κ] (hℓ : ringChar κ ≠ ℓ)
    {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A))
    [hq : Smooth (strictChartStructure ι f)] [hqc : QuasiCompact (strictChartStructure ι f)]
    [hsep : IsSeparated (strictChartStructure ι f)] :
    IsIso ((algebraicTraitNearbyModel ι f).unit (Profinite.padicAlgClRingObj ℓ)) := by
  have := isAlgClosed_endConstants κ
  have : CharP (endConstants κ) (ringChar κ) :=
    charP_of_injective_ringHom (endConstantsHom κ).injective (ringChar κ)
  have : Fact (ringChar (endConstants κ)).Prime :=
    ⟨ringChar.eq (endConstants κ) (ringChar κ) ▸ CharP.char_is_prime κ (ringChar κ)⟩
  have : Fact (ringChar (endConstants κ) ≠ ℓ) :=
    ⟨ringChar.eq (endConstants κ) (ringChar κ) ▸ hℓ⟩
  have : IsAlgClosed (algebraicGenericClosure κ) :=
    AlgebraicClosure.isAlgClosed (endGenericClosure κ)
  exact isIso_geometricUnit_of_completion (ℓ := ℓ) (hq := hq) (hqc := hqc) (hsep := hsep)
    (strictTraitCompletion_injective κ) (maximalIdeal_powerSeries_eq_map_strictTraitCompletion κ)
    (injective_strictRing_algebraicGenericClosure κ) (isAlgebraic_strictRing_algebraicGenericClosure κ)
    (algebraicCompletionHom_comp_strict κ) (algebraicTraitNearbyModel ι f) (strictChartStructure ι f)
    (pullback.snd (strictChartGenericPoint ι f) _) (isPullback_algebraicTraitNearbyModel_j f)
    (strictChartSpecialConstants ι f) (isPullback_strictChartSpecialConstants f)

set_option backward.isDefEq.respectTransparency false in
/-- Rational ℓ-adic specialization of the unit for any separated, quasi-compact smooth strict
chart over the end trait of a finite field of characteristic different from `ℓ`. -/
theorem isIso_strictChart_unit_of_smooth
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type u} [Field κ] [Finite κ] (hℓ : ringChar κ ≠ ℓ)
    {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A))
    [Smooth (strictChartStructure ι f)] [QuasiCompact (strictChartStructure ι f)]
    [IsSeparated (strictChartStructure ι f)] :
    IsIso ((traitNearbyModel ι f).unit (Profinite.padicAlgClRingObj ℓ)) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  have hM := isIso_algebraicTraitNearbyModel_unit_of_smooth hℓ ι f
  have hunit := isIso_unit_traitNearbyModel_of_isIso_algebraic Λ ι f (by cast_proofs hM)
  cast_proofs hunit

end Langlands.Henniart.Laumon
