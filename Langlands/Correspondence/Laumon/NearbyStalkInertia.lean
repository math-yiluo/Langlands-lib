import Langlands.Correspondence.Laumon.NearbyCyclesGaloisProof
import Langlands.Correspondence.Laumon.FiniteStalkSections
import Langlands.Correspondence.Laumon.EndConstantsGalois
import WeilConjectures.SixFunctors.NearbyCycles.GaloisContinuityGenerated
import WeilConjectures.SixFunctors.NearbyCycles.BoundedConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ConstructibleGenerated
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.BoundedConstructibleFinite
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar

/-!
# The inertia group on the stalks of the nearby cycles

On an element `σ` of the inertia group, which fixes the maximal unramified subextension `K^nr`,
the action `rationalNearbyStalkAction` on the stalk coefficient complex at the lift of a rational
point is the image of the Galois-layer action `galoisLayerAction` of `σ` on the nearby cycles
under the stalk and section functors (`rationalNearbyStalkAction_eq_of_mem_inertia`).

With finite coefficients, if the nearby cycles of the chart preserve bounded constructible
complexes, an open subgroup of the inertia group acts trivially on the stalk cohomology: there is
a finite set `S` such that every element of the inertia group fixing `S` acts trivially
(`exists_finset_forall_homology_rationalNearbyStalkAction_eq_id`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Coherence

variable {Y Z : Scheme.{u}}

set_option maxHeartbeats 400000 in
/-- The pullback comparison of a square with `T = 𝟙` and `s = 𝟙`, followed by `Lx^*` of a map
`Ls^* K ⟶ K` that is the identity isomorphism `L(𝟙)^* ≅ 𝟭` followed by `ψ`, is the identity
isomorphism followed by `Lx^* ψ`. -/
theorem pullbackSquareComparison_hom_app_comp_map_of_eq_id_comp {x : Y ⟶ Z} {T : Y ⟶ Y}
    {s : Z ⟶ Z} (hT : T = 𝟙 Y) (hs : s = 𝟙 Z) (hx : CommSq x T s x)
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))} (act : L((s)^*⟦Λ⟧).obj K ⟶ K) (ψ : K ⟶ K)
    (hact : act = eqToHom (by rw [hs] : L((s)^*⟦Λ⟧).obj K = L((𝟙 Z)^*⟦Λ⟧).obj K) ≫
      (leftDerivedUpperStarId Λ Z).hom.app K ≫ ψ) :
    (pullbackSquareComparison Λ hx).hom.app K ≫ L((x)^*⟦Λ⟧).map act =
      (eqToHom (by rw [hT] : L((T)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj K) =
          L((𝟙 Y)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj K)) ≫
        (leftDerivedUpperStarId Λ Y).hom.app (L((x)^*⟦Λ⟧).obj K)) ≫ L((x)^*⟦Λ⟧).map ψ := by
  subst hT hs hact
  have h := pullbackSquareComparison_hom_app_comp_map_of_eq_id Λ rfl rfl hx
    ((leftDerivedUpperStarId Λ Z).hom.app K) (by rw [eqToHom_refl, Category.id_comp])
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  rw [Functor.map_comp, ← Category.assoc, h]

variable {Y : Scheme.{u}}

set_option maxHeartbeats 400000 in
/-- The adjoint of `Lπ^* Rπ_* St ≅ LT^* Lπ^* Rπ_* St ⟶ LT^* St ⟶ St`, where `T` equals the
identity and the last map is the identity isomorphism `L(𝟙)^* ≅ 𝟭` followed by `φ`, is `Rπ_* φ`,
for `π : Y ⟶ Spec ℤ`. -/
theorem homEquiv_comp_eq_map_of_eq_id {T : Y ⟶ Y} (hT : T ≫ toSpecZ Y = toSpecZ Y)
    (eT : T = 𝟙 Y)
    {St : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))} (a : L((T)^*⟦Λ⟧).obj St ⟶ St) (φ : St ⟶ St)
    (ha : a = (eqToHom (by rw [eT] : L((T)^*⟦Λ⟧).obj St = L((𝟙 Y)^*⟦Λ⟧).obj St) ≫
      (leftDerivedUpperStarId Λ Y).hom.app St) ≫ φ) :
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _
        ((leftDerivedUpperStarCompOfEq Λ hT).hom.app (R((toSpecZ Y)_*⟦Λ⟧).obj St) ≫
          L((T)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).counit.app St) ≫
          a) = R((toSpecZ Y)_*⟦Λ⟧).map φ := by
  subst ha
  have h := homEquiv_eq_id_of_eq_id Λ hT eT (St := St) _ rfl
  have h2 := (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv_naturality_right
    ((leftDerivedUpperStarCompOfEq Λ hT).hom.app (R((toSpecZ Y)_*⟦Λ⟧).obj St) ≫
      L((T)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).counit.app St) ≫
      (eqToHom (by rw [eT] : L((T)^*⟦Λ⟧).obj St = L((𝟙 Y)^*⟦Λ⟧).obj St) ≫
        (leftDerivedUpperStarId Λ Y).hom.app St)) φ
  simp only [Category.assoc] at h2 ⊢
  rw [h2]
  exact (congrArg (fun g => g ≫ R((toSpecZ Y)_*⟦Λ⟧).map φ) h).trans (Category.id_comp _)

end Coherence

section Homology

set_option maxHeartbeats 400000 in
/-- An endomorphism acting trivially on the `n`-th cohomology sheaf still does so after derived
pullback, the pullback of module objects being exact. -/
theorem homology_leftDerivedUpperStar_map_eq_id {W Z : Scheme.{u}} (g : W ⟶ Z)
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))} (a : K ⟶ K) (n : ℤ)
    (ha : (DerivedCategory.homologyFunctor _ n).map a = 𝟙 _) :
    (DerivedCategory.homologyFunctor _ n).map (L((g)^*⟦Λ⟧).map a) = 𝟙 _ := by
  have h := (leftDerivedUpperStarHomologyIso Λ g n).hom.naturality a
  simp only [Functor.comp_map, ha] at h
  rw [CategoryTheory.Functor.map_id] at h
  have h' := (Category.id_comp _).symm.trans h
  exact (cancel_epi _).1 (h'.symm.trans (Category.comp_id _).symm)

set_option maxHeartbeats 400000 in
/-- If `σ` acts trivially on the `n`-th cohomology sheaf of the nearby cycles of `L(𝟙)^* C`, it
acts trivially on that of `C`: the Galois-layer action is natural and `L(𝟙)^* C ≅ C`. -/
theorem homology_galoisLayerAction_eq_id_of_id {X X' : Scheme.{u}}
    (N : NearbyCyclesModel X X') {L : Type u} [Field L] (h : N.generic ⟶ Spec (.of L))
    (Ω : Type u) [Field Ω] [Algebra L Ω] (σ : Ω ≃ₐ[L] Ω)
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ)
    (hC : (DerivedCategory.homologyFunctor _ n).map
      (N.galoisLayerAction Λ h Ω σ (L((𝟙 X)^*⟦Λ⟧).obj C)) = 𝟙 _) :
    (DerivedCategory.homologyFunctor _ n).map (N.galoisLayerAction Λ h Ω σ C) = 𝟙 _ := by
  have hn := congrArg (DerivedCategory.homologyFunctor _ n).map
    (N.galoisLayerAction_naturality Λ h Ω σ ((leftDerivedUpperStarId Λ X).hom.app C))
  rw [Functor.map_comp, Functor.map_comp, hC, Category.id_comp] at hn
  exact (cancel_epi _).1 (hn.symm.trans (Category.comp_id _).symm)

end Homology

section Inertia

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

set_option maxHeartbeats 400000 in
/-- **The inertia group on the stalk.** For `σ` fixing the maximal unramified subextension and a
point `x` of the special fibre on which `σ` acts through a ring map `τ` equal to the identity,
the action of `σ` on the coefficient complex of the stalk at `x` is the image of the
Galois-layer action of `σ` on the nearby cycles under `RΓ ∘ Rπ_* ∘ Lx^*`. -/
theorem arithmeticNearbyStalkAction_eq_of_mem_inertia
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hτ : τ = RingHom.id F) :
    arithmeticNearbyStalkAction Λ B x σ hσ τ hx =
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map
          (L((x)^*⟦Λ⟧).map
            ((strictChartModel ι f).galoisLayerAction Λ (strictChartGenericPoint ι f)
              (endGenericClosure k) (inertiaGalois σ hI) (strictChartPullback Λ ι f B)))) := by
  have htr := (arithmeticNearbyStalkTransport_eq Λ B x σ hσ τ hx).trans
    (pullbackSquareComparison_hom_app_comp_map_of_eq_id_comp Λ (specMap_ofHom_eq_id_of_eq hτ)
      (strictChartSpecialGalois_of_mem_fixingSubgroup σ hI hσ) (CommSq.mk hx)
      (nearbyCyclesAction Λ f B σ hσ)
      ((strictChartModel ι f).galoisLayerAction Λ (strictChartGenericPoint ι f)
        (endGenericClosure k) (inertiaGalois σ hI) (strictChartPullback Λ ι f B))
      (nearbyCyclesAction_of_mem_fixingSubgroup Λ B σ hI hσ))
  unfold arithmeticNearbyStalkAction
  exact congrArg (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    (homEquiv_comp_eq_map_of_eq_id Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))
      (specMap_ofHom_eq_id_of_eq hτ) _ _ htr)

set_option maxHeartbeats 400000 in
/-- **The inertia group on the stalk at a rational point.** For `σ` fixing the maximal
unramified subextension, the action of `σ` on the stalk coefficient complex at the lift `x` of a
rational point is the image of the Galois-layer action of `σ` on the nearby cycles `Ψ(B^nr)` under
`RΓ ∘ Rπ_* ∘ Lx^*`. -/
theorem rationalNearbyStalkAction_eq_of_mem_inertia {f : X ⟶ Spec (.of (endRing k))}
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) :
    rationalNearbyStalkAction (f := f) Λ B x₀ hx₀ σ =
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        (R((toSpecZ (Spec (.of (strictResidueRing k))))_*⟦Λ⟧).map
          (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
            ((strictChartModel (endStrictRingHom k) f).galoisLayerAction Λ
              (strictChartGenericPoint (endStrictRingHom k) f) (endGenericClosure k)
              (inertiaGalois σ hI) (strictChartPullback Λ (endStrictRingHom k) f B)))) :=
  arithmeticNearbyStalkAction_eq_of_mem_inertia Λ B (rationalStrictChartPoint (f := f) x₀ hx₀) σ
    hI (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ)
    ((mem_fixingSubgroup_iff_strictResidueGalois_eq_id σ).1 hI)

set_option maxHeartbeats 200000 in
/-- For `σ` in the inertia group, the map induced by `σ` on `Hⁿ` of the stalk coefficient complex at
the lift of a rational point is the map induced on `Hⁿ RΓ(Spec ℤ, Rπ_* -)` by the stalk of the
Galois-layer action of `σ` on the nearby cycles. -/
theorem homology_rationalNearbyStalkAction_eq_of_mem_inertia
    {f : X ⟶ Spec (.of (endRing k))}
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map (rationalNearbyStalkAction (f := f) Λ B x₀ hx₀ σ) =
      pointSectionsCohomologyMap Λ
        (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
          ((strictChartModel (endStrictRingHom k) f).galoisLayerAction Λ
            (strictChartGenericPoint (endStrictRingHom k) f) (endGenericClosure k)
            (inertiaGalois σ hI) (strictChartPullback Λ (endStrictRingHom k) f B))) n :=
  congrArg _ (rationalNearbyStalkAction_eq_of_mem_inertia Λ B x₀ hx₀ σ hI)

set_option maxHeartbeats 200000 in
/-- For `σ` in the inertia group, if the stalk of the Galois-layer action of `σ` on the nearby
cycles acts trivially on `Hⁿ RΓ(Spec ℤ, Rπ_* -)`, then `σ` acts trivially on `Hⁿ` of the stalk
coefficient complex at the lift of a rational point. -/
theorem homology_rationalNearbyStalkAction_eq_id_of_mem_inertia
    {f : X ⟶ Spec (.of (endRing k))}
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) (n : ℤ)
    (h : pointSectionsCohomologyMap Λ
        (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
          ((strictChartModel (endStrictRingHom k) f).galoisLayerAction Λ
            (strictChartGenericPoint (endStrictRingHom k) f) (endGenericClosure k)
            (inertiaGalois σ hI) (strictChartPullback Λ (endStrictRingHom k) f B))) n = 𝟙 _) :
    (DerivedCategory.homologyFunctor _ n).map (rationalNearbyStalkAction (f := f) Λ B x₀ hx₀ σ) =
      𝟙 _ :=
  (homology_rationalNearbyStalkAction_eq_of_mem_inertia Λ B x₀ hx₀ σ hI n).trans h

end Inertia

section Generated

variable {k : Type u} [Field k]

/-- The residue ring `R^nr/(t)` of the strict target trait is a field. -/
theorem isField_strictResidueRing : IsField (strictResidueRing k) :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (strictMaximalIdeal_isMaximal k)

/-- The geometric point `s̄` has a single point. -/
theorem subsingleton_strictResidueSpec (k : Type u) [Field k] : Subsingleton ↥(Spec (.of (strictResidueRing k))) :=
  letI := (isField_strictResidueRing (k := k)).toField
  let uniq := @PrimeSpectrum.instUnique (strictResidueRing k) _
  ⟨fun a a' ↦ (uniq.uniq a).trans (uniq.uniq a').symm⟩

/-- For a finite field `k`, the residue field `R^nr/(t)` is separably closed: it is identified
with the algebraically closed field of constants. -/
theorem isSepClosed_strictResidueRing [Finite k] :
    letI := (isField_strictResidueRing (k := k)).toField; IsSepClosed (strictResidueRing k) := by
  let := (isField_strictResidueRing (k := k)).toField
  have := isAlgClosed_endConstants k
  have : IsAlgClosed (strictResidueRing k) :=
    IsAlgClosed.of_ringEquiv (endConstants k) _ (strictConstantsResidueEquiv k)
  infer_instance

/-- The extension `Ω_s / K^nr` is Galois. -/
theorem isGalois_endUnramifiedField :
    IsGalois (endUnramifiedField k) (endGenericClosure k) :=
  IsGalois.tower_top_intermediateField _

variable {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))
  (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

set_option maxHeartbeats 200000 in
/-- The pullback to the generic fibre `X^nr_η` of a bounded constructible complex on `X^nr` with
finite coefficients is bounded below of étale origin. -/
theorem plusEtaleOrigin_strictChartGeneric
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f))))
    (hC : boundedConstructible _ C) :
    DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T))
      (strictChartModel ι f).generic
      ((finiteCoefficientDerivedEquivalence (strictChartModel ι f).generic T).functor.obj
        (L(((strictChartModel ι f).ε)^*⟦Profinite.continuousMapRingObj T⟧).obj C)) :=
  (isEtaleOrigin_of_isConstructible T
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ C hC)).plusEtaleOrigin

set_option maxHeartbeats 200000 in
/-- If the nearby cycles over `Ω_s` preserve bounded constructible complexes with finite
coefficients and the special fibre is quasi-compact and quasi-separated, the cohomology sheaves of
`Ψ(L(𝟙)^* C)` are generated by finitely many finitely presentable objects. -/
theorem isGeneratedByFinitelyPresentable_homology_traitNearbyCycles
    [CompactSpace (strictChartSpecial ι f)] [QuasiSeparatedSpace (strictChartSpecial ι f)]
    (hΨ : (traitNearbyModel ι f).PreservesBoundedConstructible
      (Profinite.continuousMapRingObj T))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f))))
    (hC : boundedConstructible _ C) (n : ℤ) :
    IsGeneratedByFinitelyPresentable.{u} ((DerivedCategory.homologyFunctor _ n).obj
      ((((strictChartModel ι f).galoisLayer (strictChartGenericPoint ι f)
        (endGenericClosure k)).nearbyCycles (Profinite.continuousMapRingObj T)).obj
        (L((𝟙 (strictChart ι f))^*⟦Profinite.continuousMapRingObj T⟧).obj C))) :=
  isGeneratedByFinitelyPresentable_homology_of_boundedConstructible T
    (hΨ _ (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ (𝟙 _) C hC)) n

set_option maxHeartbeats 400000 in
/-- **The subgroup fixing a finite layer over `K^nr` acts trivially.** Under the hypotheses of
`isGeneratedByFinitelyPresentable_homology_traitNearbyCycles`, for a bounded constructible `C` on
`X^nr` there is a finite Galois subextension `L'` of `Ω_s / K^nr` such that every element of
`Gal(Ω_s/K^nr)` fixing `L'` acts trivially on `Hⁿ(Ψ C)`. -/
theorem exists_forall_homology_strictChart_galoisLayerAction_eq_id
    [QuasiCompact (strictChartModel ι f).j] [QuasiSeparated (strictChartModel ι f).j]
    [CompactSpace (strictChartSpecial ι f)] [QuasiSeparatedSpace (strictChartSpecial ι f)]
    (hΨ : (traitNearbyModel ι f).PreservesBoundedConstructible
      (Profinite.continuousMapRingObj T))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f))))
    (hC : boundedConstructible _ C) (n : ℤ) :
    ∃ L' : FiniteGaloisIntermediateField (endUnramifiedField k) (endGenericClosure k),
      ∀ σ : endGenericClosure k ≃ₐ[endUnramifiedField k] endGenericClosure k,
        (∀ x : L', σ x = x) →
        (DerivedCategory.homologyFunctor _ n).map
          ((strictChartModel ι f).galoisLayerAction (Profinite.continuousMapRingObj T)
            (strictChartGenericPoint ι f) (endGenericClosure k) σ C) = 𝟙 _ := by
  have := isGalois_endUnramifiedField (k := k)
  obtain ⟨L', hL'⟩ :=
    (strictChartModel ι f).exists_forall_homology_galoisLayerAction_eq_id_of_isGenerated
      (strictChartGenericPoint ι f) (endGenericClosure k) T C
      (plusEtaleOrigin_strictChartGeneric ι f T C hC) n
      (isGeneratedByFinitelyPresentable_homology_traitNearbyCycles ι f T hΨ C hC n)
  exact ⟨L', fun σ hσ => homology_galoisLayerAction_eq_id_of_id _ _ _ _ _ _ n (hL' σ hσ)⟩

/-- For a finite Galois subextension `L'` of `Ω_s / K^nr`, there is a finite set `S ⊆ Ω_s` such
that the image in `Gal(Ω_s/K^nr)` of an element of the inertia group fixing `S` fixes `L'`. -/
theorem exists_finset_forall_inertiaGalois_eq
    (L' : FiniteGaloisIntermediateField (endUnramifiedField k) (endGenericClosure k)) :
    ∃ S : Finset (endGenericClosure k), ∀ (σ : Gal(endGenericClosure k/endField k))
      (hI : σ ∈ (endUnramifiedField k).fixingSubgroup), (∀ s ∈ S, σ s = s) →
      ∀ x : L', inertiaGalois σ hI x = x := by
  obtain ⟨S, hS⟩ := exists_finset_forall_mem_fixingSubgroup L'.toIntermediateField
  refine ⟨S, fun σ hI hσS => ?_⟩
  have hmem := hS (inertiaGalois σ hI) (fun s hs => by
    simp only [inertiaGalois, IntermediateField.coe_fixingSubgroupEquiv_apply]
    exact hσS s hs)
  exact fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2

variable {f' : X ⟶ Spec (.of (endRing k))}

set_option maxHeartbeats 400000 in
/-- **An open subgroup of inertia acts trivially on the stalk cohomology.** Suppose the nearby
cycles of the chart preserve bounded constructible complexes with coefficients in the finite
discrete ring `T`, the special fibre is quasi-compact and quasi-separated and the generic
fibre inclusion is quasi-compact and quasi-separated. Then for a bounded constructible `B` and a
rational point `x₀` there is a finite set `S ⊆ Ω_s` such that every element of the inertia group
fixing `S` acts trivially on `Hⁿ` of the stalk coefficient complex at the lift of `x₀`. -/
theorem exists_finset_forall_homology_rationalNearbyStalkAction_eq_id [Finite k]
    [QuasiCompact (strictChartModel (endStrictRingHom k) f').j]
    [QuasiSeparated (strictChartModel (endStrictRingHom k) f').j]
    [CompactSpace (strictChartSpecial (endStrictRingHom k) f')]
    [QuasiSeparatedSpace (strictChartSpecial (endStrictRingHom k) f')]
    (hΨ : (traitNearbyModel (endStrictRingHom k) f').PreservesBoundedConstructible
      (Profinite.continuousMapRingObj T))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)))
    (hB : boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) B)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f' = Spec.map (CommRingCat.ofHom (endResidue k)))
    (n : ℤ) :
    ∃ S : Finset (endGenericClosure k), ∀ σ : Gal(endGenericClosure k/endField k),
      σ ∈ (endUnramifiedField k).fixingSubgroup → (∀ s ∈ S, σ s = s) →
      (DerivedCategory.homologyFunctor _ n).map
        (rationalNearbyStalkAction (Profinite.continuousMapRingObj T) B x₀ hx₀ σ) = 𝟙 _ := by
  obtain ⟨L', hL'⟩ := exists_forall_homology_strictChart_galoisLayerAction_eq_id
    (endStrictRingHom k) f' T hΨ
    (strictChartPullback (Profinite.continuousMapRingObj T) (endStrictRingHom k) f' B)
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ B hB) n
  obtain ⟨S, hS⟩ := exists_finset_forall_inertiaGalois_eq L'
  refine ⟨S, fun σ hI hσS => ?_⟩
  have h1 := hL' _ (hS σ hI hσS)
  have h2 := homology_leftDerivedUpperStar_map_eq_id (Profinite.continuousMapRingObj T)
    (rationalStrictChartPoint (f := f') x₀ hx₀) _ n h1
  have h3 := pointSectionsCohomologyMap_eq_id T (isField_strictResidueRing (k := k))
    (isSepClosed_strictResidueRing (k := k)) n _ h2
  exact homology_rationalNearbyStalkAction_eq_id_of_mem_inertia
    (Profinite.continuousMapRingObj T) B x₀ hx₀ σ hI n h3

end Generated

end Langlands.Henniart.Laumon
