import Langlands.Correspondence.Laumon.ChartVanishingInertia
import Langlands.Correspondence.Laumon.EndInertiaPowers
import Langlands.Correspondence.Laumon.FiniteNearbyStalkActionProof
import Langlands.Correspondence.Laumon.FiniteVanishingStalkRamificationStatement
import Mathlib.Algebra.CharP.CharAndCard

/-! # Finite-level vanishing stalk continuity from the arithmetic action -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DMod(" Λ ";" Y ")" =>
  DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab) (condensedRingObj Λ Y))

section StalkFunctor

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {Y : Scheme.{u}} {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ Y)

/-- The stalk coefficient complex as a functor, using pullback to the point, derived direct
image to `Spec ℤ`, and derived coefficient sections. -/
def pointStalkFunctor : DMod(Λ;Y) ⥤ DerivedCategory (ModuleCat.{u + 1} (MonObj.Γ Λ)) :=
  L((x)^*⟦Λ⟧) ⋙ R((toSpecZ (Spec (.of F)))_*⟦Λ⟧) ⋙
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor

/-- The cohomology in degree `n` of the stalk coefficient complex. -/
def pointStalkHomologyFunctor (n : ℤ) : DMod(Λ;Y) ⥤ ModuleCat.{u + 1} (MonObj.Γ Λ) :=
  pointStalkFunctor Λ x ⋙ DerivedCategory.homologyFunctor _ n

end StalkFunctor

section FiniteCoefficients

private theorem nsmul_id_eq_zero_of_cast {R : Type*} [Semiring R]
    {C : Type*} [Category* C] [Preadditive C] [Linear R C] (M : C) {m : ℕ}
    (hm : (m : R) = 0) : m • 𝟙 M = 0 := by
  rw [← Nat.cast_smul_eq_nsmul R, hm, zero_smul]

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

omit [DiscreteTopology T] [Finite T] in
/-- The characteristic of the coefficient ring kills the identity of each module object. -/
theorem ringChar_nsmul_id_mod {Y : Scheme.{u}}
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y)) :
    ringChar T • 𝟙 M = 0 := by
  let := modLinear (Profinite.continuousMapRingObj.{u} T) (Profinite.continuousMapConstRingHom T) Y
  exact nsmul_id_eq_zero_of_cast M (show (ringChar T : T) = 0 from ringChar.Nat.cast_ringChar)

/-- At a separably closed point, a map inducing the identity on the cohomology sheaf induces
the identity on the cohomology of the stalk coefficient complex. -/
theorem pointStalkHomologyFunctor_map_eq_id {Y : Scheme.{u}} {F : Type u} [CommRing F]
    (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F) (x : Spec (.of F) ⟶ Y)
    {C : DMod(Profinite.continuousMapRingObj T;Y)} (a : C ⟶ C) (n : ℤ)
    (h : (DerivedCategory.homologyFunctor _ n).map a = 𝟙 _) :
    (pointStalkHomologyFunctor (Profinite.continuousMapRingObj T) x n).map a = 𝟙 _ :=
  pointSectionsCohomologyMap_eq_id T hF hsep n _
    (homology_leftDerivedUpperStar_map_eq_id _ x _ n h)

end FiniteCoefficients

section Power

private theorem pow_map_eq_one_of_transfer {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : C ⥤ E) {X : C}
    (h : ∀ a : X ⟶ X, F.map a = 𝟙 _ → G.map a = 𝟙 _) (a : X ⟶ X) (m : ℕ)
    (hm : (End.of (F.map a)) ^ m = 1) : (End.of (G.map a)) ^ m = 1 := by
  have hF : F.mapEnd X ((End.of a) ^ m) = 1 := (map_pow (F.mapEnd X) _ _).trans hm
  have hG : G.mapEnd X ((End.of a) ^ m) = 1 :=
    End.ext (h _ (congrArg End.asHom hF))
  exact (map_pow (G.mapEnd X) _ _).symm.trans hG

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (B : DMod(Λ;X))
  (φ : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
      (vanishingCycles Λ (ι := endStrictRingHom k) f B) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ)

set_option maxHeartbeats 600000 in
/-- The power bound on vanishing cohomology transfers to the arithmetic action on the
stalk at a lifted rational point. -/
theorem pow_homology_rationalVanishingAction_eq_one (hφ : IsVanishingCyclesAction Λ f B φ)
    (σ : Gal(endGenericClosure k/endField k)) (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (m : ℕ) (hm : m • 𝟙 ((DerivedCategory.homologyFunctor _ n).obj
      (vanishingCycles Λ (ι := endStrictRingHom k) f B)) = 0)
    (hΨ : (DerivedCategory.homologyFunctor _ n).map
      ((strictChartModel (endStrictRingHom k) f).galoisLayerAction Λ
        (strictChartGenericPoint (endStrictRingHom k) f) (endGenericClosure k)
        (inertiaGalois σ hI) (strictChartPullback Λ (endStrictRingHom k) f B)) = 𝟙 _)
    (htransfer : ∀ a : vanishingCycles Λ (ι := endStrictRingHom k) f B ⟶
        vanishingCycles Λ (ι := endStrictRingHom k) f B,
      (DerivedCategory.homologyFunctor _ n).map a = 𝟙 _ →
      (pointStalkHomologyFunctor Λ (rationalStrictChartPoint (f := f) x₀ hx₀) n).map a = 𝟙 _) :
    (End.of ((DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ
      (vanishingCycles Λ (ι := endStrictRingHom k) f B) φ x₀ hx₀ σ))) ^ m = 1 := by
  let C := vanishingCycles Λ (ι := endStrictRingHom k) f B
  let es := strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hI
    (strictRingGalois_comp_endStrictRingHom σ)
  let a := normalizeIdentityPullback Λ es (φ σ (strictRingGalois_comp_endStrictRingHom σ))
  let H := DerivedCategory.homologyFunctor (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))) n
  let Hx := pointStalkHomologyFunctor Λ (rationalStrictChartPoint (f := f) x₀ hx₀) n
  have hh : (End.of (H.map a)) ^ m = 1 :=
    pow_normalized_vanishingAction_eq_one Λ f B φ hφ H σ hI
      (strictRingGalois_comp_endStrictRingHom σ) hΨ m hm
  have hp := pow_map_eq_one_of_transfer H Hx htransfer a m hh
  have he := rationalPointStalkAction_eq_of_mem_inertia Λ C φ x₀ hx₀ σ hI es
  exact (congrArg (fun b => (End.of ((DerivedCategory.homologyFunctor _ n).map b)) ^ m) he).trans hp

end Power

section Ramification

variable {k : Type u} [Field k] [Finite k]

/-- A left action on a finite module is discrete continuous if the actions of elements in the
inertia of an open subgroup have exponent dividing a positive integer prime to `ringChar k`. -/
theorem isDiscreteContinuousAction_of_pow_endInertia {R : Type*} [Ring R]
    {M : ModuleCat.{u + 1} R} (hM : Finite M)
    (ρ : Gal(endGenericClosure k/endField k) → (M ⟶ M)) (h1 : ρ 1 = 𝟙 M)
    (hmul : ∀ σ τ, ρ (σ * τ) = ρ τ ≫ ρ σ) (U : Subgroup Gal(endGenericClosure k/endField k))
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k))) {m : ℕ}
    (hm0 : 0 < m) (hm : m.Coprime (ringChar k))
    (hpow : ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup → (End.of (ρ σ)) ^ m = 1) :
    IsDiscreteContinuousAction ρ := by
  let ρ' : Gal(endGenericClosure k/endField k) →* End M :=
    { toFun := fun σ => End.of (ρ σ)
      map_one' := End.ext h1
      map_mul' := fun σ τ => End.ext (hmul σ τ) }
  obtain ⟨V, hV, hV'⟩ := exists_isOpen_subgroup_forall_mul_powers_endInertia k U hU hm0 hm
  refine isDiscreteContinuousAction_of_isOpen_subgroup hM ρ h1 hmul V hV ?_
  intro σ hσ hσI
  obtain ⟨a, ha, haI, b, hb, hbI, rfl⟩ := hV' σ hσ hσI
  have ha' : ρ' (a ^ m) = 1 := (map_pow ρ' a m).trans (hpow a ha haI)
  have hb' : ρ' (b ^ m) = 1 := (map_pow ρ' b m).trans (hpow b hb hbI)
  have h : ρ' (a ^ m * b ^ m) = 1 := by rw [map_mul, ha', hb', one_mul]
  exact congrArg End.asHom h

end Ramification

section StalkPowerContinuity

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
  (act : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ)

/-- At the lift of a rational point, the stalk action is continuous if the cohomology is
finite and the given semilinear maps satisfy the action laws and the prime-to-residue-characteristic
power bound on the inertia of an open subgroup. -/
theorem isDiscreteContinuousAction_homology_rationalPointStalkAction_of_pow
    (hfin : Finite (pointStalkCohomology Λ f C (rationalStrictChartPoint (f := f) x₀ hx₀) n))
    (h1 : ∀ h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp
        (endStrictRingHom k) = endStrictRingHom k,
      ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
        act 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) e) ≫
          (leftDerivedUpperStarId Λ _).hom.app C)
    (hmul : ∀ (σ σ' : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
      (hσ' : (strictRingGalois σ').comp (endStrictRingHom k) = endStrictRingHom k)
      (hσσ' : (strictRingGalois (σ * σ')).comp (endStrictRingHom k) = endStrictRingHom k),
      ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
          strictChartSpecialGalois f (σ * σ') hσσ',
        act (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (act σ' hσ') ≫ act σ hσ)
    (U : Subgroup Gal(endGenericClosure k/endField k))
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k)))
    {m : ℕ} (hm0 : 0 < m) (hm : m.Coprime (ringChar k))
    (hp : ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup →
      (End.of ((DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λ C act x₀ hx₀ σ))) ^ m = 1) :
    IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ)) :=
  isDiscreteContinuousAction_of_pow_endInertia hfin
    (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ))
    (homology_rationalPointStalkAction_one Λ C act x₀ hx₀ n h1)
    (homology_rationalPointStalkAction_mul Λ C act x₀ hx₀ n hmul) U hU hm0 hm hp

end StalkPowerContinuity

section Chart

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (B : DMod(Λ;X))
  (φ : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
      (vanishingCycles Λ (ι := endStrictRingHom k) f B) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ)

set_option maxHeartbeats 600000 in
/-- The vanishing stalk action is continuous if it has a prime-to-residue-characteristic exponent
on the inertia of an open subgroup and the stalk cohomology is finite. -/
theorem isDiscreteContinuousAction_homology_rationalVanishingAction_of_pow
    (hφ : IsVanishingCyclesAction Λ f B φ)
    (hfin : Finite (pointStalkCohomology Λ f (vanishingCycles Λ (ι := endStrictRingHom k) f B)
      (rationalStrictChartPoint (f := f) x₀ hx₀) n))
    (U : Subgroup Gal(endGenericClosure k/endField k))
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k))) {m : ℕ}
    (hm0 : 0 < m) (hm : m.Coprime (ringChar k))
    (hp : ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup →
      (End.of ((DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ
        (vanishingCycles Λ (ι := endStrictRingHom k) f B) φ x₀ hx₀ σ))) ^ m = 1) :
    IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f B) φ x₀ hx₀ σ)) :=
  isDiscreteContinuousAction_homology_rationalPointStalkAction_of_pow Λ
    (vanishingCycles Λ (ι := endStrictRingHom k) f B) φ x₀ hx₀ n
    hfin hφ.unit_law hφ.mul_law U hU hm0 hm hp

end Chart

set_option maxHeartbeats 1000000 in
/-- For a locally finite-type, quasi-compact chart, equivariant maps on the vanishing cycles
have finite, continuous stalk cohomology at finite levels if nearby cycles preserve bounded
constructible complexes at those levels. -/
theorem isFiniteVanishingStalkContinuous_of_ramification {k : Type u} [Field k] [Finite k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) [LocallyOfFiniteType f] [QuasiCompact f]
    (hP : StrictChartNearbyConstructibleStatement.{u}) (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (hS : S.IsEquivariant) :
    IsFiniteVanishingStalkContinuous S := by
  intro T _ _ _ _ _ hT B hB x₀ hx₀ n
  let ι := endStrictRingHom k
  let Λ := Profinite.continuousMapRingObj.{u} T
  have hΨ := preservesBoundedConstructible_of_strictChartNearbyConstructible hP f T hT
  have hfin := finite_vanishingStalkCohomology T f hΨ B hB x₀ hx₀ n
  refine ⟨hfin, ?_⟩
  have := quasiCompact_strictChartModel_j ι f
  have := quasiSeparated_strictChartModel_j ι f
  have := compactSpace_strictChartSpecial ι f (quasiCompact_strictChartStructure ι f)
  have := quasiSeparatedSpace_strictChartSpecial ι f (locallyOfFiniteType_strictChartStructure ι f)
  let K := strictChartPullback Λ ι f B
  have hK : boundedConstructible (condensedRingObj Λ (strictChart ι f)) K :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ (strictChartProjection ι f) B hB
  obtain ⟨E, hE⟩ := exists_forall_homology_strictChart_galoisLayerAction_eq_id ι f T hΨ K hK n
  obtain ⟨A, hA⟩ := exists_finset_forall_inertiaGalois_eq E
  let F := IntermediateField.adjoin (endField k) (A : Set (endGenericClosure k))
  let U := F.fixingSubgroup
  have : Algebra.IsIntegral (endField k) (endGenericClosure k) := by
    set_option synthInstance.maxHeartbeats 200000 in infer_instance
  have hU : IsOpen (U : Set Gal(endGenericClosure k/endField k)) :=
    Subgroup.isOpen_of_mem_nhds U (fixingSubgroup_adjoin_mem_nhds_one A)
  have hp := CharP.char_is_prime k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have hm0 : 0 < ringChar T := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite T)
  have hm : (ringChar T).Coprime (ringChar k) :=
    (hp.coprime_iff_not_dvd.mpr ((isUnit_iff_not_dvd_char T (ringChar k)).mp hT)).symm
  let C := vanishingCycles Λ (ι := ι) f B
  have hφ := hS.1 Λ B
  refine isDiscreteContinuousAction_homology_rationalVanishingAction_of_pow Λ B (S.act Λ B)
    x₀ hx₀ n hφ hfin U hU hm0 hm ?_
  intro σ hσ hI
  have hfix : ∀ a ∈ A, σ a = a := fun a ha =>
    (IntermediateField.mem_fixingSubgroup_iff F σ).1 hσ a (IntermediateField.subset_adjoin _ _ ha)
  exact pow_homology_rationalVanishingAction_eq_one Λ B (S.act Λ B) x₀ hx₀ n hφ σ hI
    (ringChar T) (ringChar_nsmul_id_mod T ((DerivedCategory.homologyFunctor _ n).obj C))
    (hE _ (hA σ hI hfix))
    (fun a h => pointStalkHomologyFunctor_map_eq_id T (isField_strictResidueRing (k := k))
      (isSepClosed_strictResidueRing (k := k)) (rationalStrictChartPoint (f := f) x₀ hx₀) a n h)

/-- The finite-level nearby and vanishing stalk theorem follows from the functorial, equivariant
and coefficient-compatible maps on the vanishing cycles over the separable generic closure. -/
theorem finiteNearbyVanishingStalkActionFromMaps :
    FiniteNearbyVanishingStalkActionFromMapsStatement.{u} := by
  intro hMaps k _ _ X f _ _
  refine ⟨finiteNearbyStalkAction k X f, ?_⟩
  obtain ⟨S, hF, hE, hC⟩ := hMaps k (endRing k) (endStrictRingHom k) X f
  obtain ⟨S', hS', _⟩ := VanishingCyclesMaps.exists_isSystem_act_eq S hF hE hC
  exact ⟨S', hS', isFiniteVanishingStalkContinuous_of_ramification f strictChartNearbyConstructible
    S' hS'.2.1⟩

end Langlands.Henniart.Laumon
