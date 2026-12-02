import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction
import Langlands.Correspondence.Laumon.SplitCoverTrivial
import Langlands.Geometry.FieldEtaleStalkChange
import WeilConjectures.SixFunctors.Finite.Stalk
import WeilConjectures.AlgebraicGeometry.NormalizationCover

/-!
# The generic rank of a finite direct image

This file proves `TorsionGenericRankFiniteLowerStarStatement`: for a finite morphism
`f : D ⟶ C` of integral schemes, étale over a nonempty open `U ⊆ C` whose preimage
`V = f⁻¹(U)` is nonempty, a field `Λ` and an étale sheaf `G` of `Λ`-modules on `V`,

`rank((f|_U)_* G) = [K(D) : K(C)] · rank(G)`,

where the rank `torsionGenericRank` (module `Langlands.Correspondence.Laumon.EulerPoincare`) is
the dimension of the stalk at the geometric generic point `Spec K^sep ⟶ U`. This is the
computation of the generic rank of `f_* G` in Raynaud's proof of Lemme 1 (Raynaud 1965, §4).

The proof computes the stalk at the geometric generic point `ȳ : Spec Ω ⟶ U` for an algebraic
closure `Ω` of `K(C)`:

* the rank may be computed at `ȳ` instead of at `Spec K(C)^sep ⟶ U`: both stalks are the stalk of
  the pullback of the sheaf to `Spec K(C)`, and the étale stalk over a field does not change
  under an extension of separably closed fields (`genericSheafFiberIso`);
* the stalk of `(f|_U)_* G` at `ȳ` is the product of the stalks of `G` at the geometric points
  of `V` over `ȳ` (`AlgebraicGeometry.Etale.stalkIsoPi`);
* these geometric points lie over the generic point of `D`
  (`geometricFiber_apply_closedPoint`), so they factor through `Spec K(D) ⟶ V`
  (`exists_eq_SpecMap_comp_curveGenericPoint`), and they correspond bijectively to the
  `K(C)`-embeddings `K(D) ⟶ Ω` (`algHomToGeometricFiber_bijective`);
* the extension `K(D)/K(C)` is finite and separable, since `f` is finite and étale over `U`, so
  there are `[K(D) : K(C)]` such embeddings (`natCard_geometricFiber`);
* each factor is the stalk of `G` at a geometric generic point of `V`, of dimension `rank(G)`.

## Main results

* `genericSheafFiberIso`, `torsionGenericRank_eq_finrank_sheafFiber`: the rank of an étale sheaf
  on `U` is the dimension of its stalk at the geometric generic point `Spec M ⟶ U` for any
  separably closed field `M` over `K(C)`.
* `exists_eq_SpecMap_comp_curveGenericPoint`: a geometric point of `U` over the generic point
  of `C` factors through `Spec K(C) ⟶ U`.
* `curveGenericPoint_comp_morphismRestrict`: the generic point of `f⁻¹(U)` maps to the generic
  point of `U` through the map of function fields `K(C) ⟶ K(D)`.
* `algHomToGeometricFiber_bijective`, `natCard_geometricFiber`: the geometric points of `f⁻¹(U)`
  over `Spec Ω ⟶ U` are the `K(C)`-embeddings `K(D) ⟶ Ω`, and there are `[K(D) : K(C)]` of them.
* `torsionGenericRankFiniteLowerStar`: the proof of `TorsionGenericRankFiniteLowerStarStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Etale

section GenericStalk

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

set_option synthInstance.maxHeartbeats 400000 in
/-- The stalk of an étale sheaf on `U` at the geometric generic point `Spec M ⟶ U` given by a
separably closed field `M` over `K(C)` is isomorphic to its stalk at the geometric generic point
`Spec K(C)^sep ⟶ U`. -/
def genericSheafFiberIso (M : Type u) [Field M] [IsSepClosed M] [Algebra C.functionField M]
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    ((Scheme.pointSmallEtale (Scheme.specAlgebraMap C.functionField M ≫
        curveGenericPoint C U)).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F ≅
      ((Scheme.pointSmallEtale (curveGeometricGenericPoint U)).sheafFiber
        (A := ModuleCat.{u + 1} Λ)).obj F :=
  let K := C.functionField
  let Ks := SeparableClosure K
  let ι : Ks →ₐ[K] M := IsSepClosed.lift
  let η := curveGenericPoint C U
  let e1 := (Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) η
    (Scheme.specAlgebraMap K Ks)).app F
  let e2 := (Geometry.FieldEtaleStalkChange.sheafFiberIso K Ks M ι
    (ModuleCat.{u + 1} Λ)).app ((η)^*[ModuleCat.{u + 1} Λ].obj F)
  let e3 := (Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) η
    (Scheme.specAlgebraMap K M)).app F
  (e1.symm ≪≫ e2 ≪≫ e3).symm

/-- The rank of an étale sheaf `F` on `U` is the dimension of its stalk at any geometric generic
point `Spec M ⟶ U` with `M` separably closed. -/
theorem torsionGenericRank_eq_finrank_sheafFiber (M : Type u) [Field M] [IsSepClosed M]
    [Algebra C.functionField M]
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    torsionGenericRank Λ U F = Module.finrank Λ
      (((Scheme.pointSmallEtale (Scheme.specAlgebraMap C.functionField M ≫
        curveGenericPoint C U)).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F) :=
  (genericSheafFiberIso Λ U M F).toLinearEquiv.finrank_eq.symm

end GenericStalk

section GenericPoint

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- Morphisms out of `Spec K(C)` into `U` through the generic point are determined by the map of
fields: the generic point `Spec K(C) ⟶ U` is a monomorphism. -/
instance mono_curveGenericPoint : Mono (curveGenericPoint C U) := by
  have h : curveGenericPoint C U ≫ U.ι = C.fromSpecStalk (genericPoint C) := by
    unfold curveGenericPoint
    exact Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  have : Mono (C.fromSpecStalk (genericPoint C)) := inferInstance
  rw [← h] at this
  exact mono_of_mono _ U.ι

/-- A morphism `Spec Ω ⟶ U` through the generic point of `U` determines the map of fields
`K(C) ⟶ Ω`. -/
theorem SpecMap_comp_curveGenericPoint_injective {Ω : CommRingCat.{u}}
    {a b : C.functionField ⟶ Ω}
    (h : Spec.map a ≫ curveGenericPoint C U = Spec.map b ≫ curveGenericPoint C U) : a = b :=
  Spec.map_injective ((cancel_mono _).1 h)

set_option backward.isDefEq.respectTransparency false in
/-- A geometric point `t : Spec Ω ⟶ U` lying over the generic point of `C` factors through the
generic point `Spec K(C) ⟶ U`. -/
theorem exists_eq_SpecMap_comp_curveGenericPoint {Ω : Type u} [Field Ω]
    (t : Spec (.of Ω) ⟶ U) (ht : U.ι (t (IsLocalRing.closedPoint Ω)) = genericPoint C) :
    ∃ ψ : C.functionField ⟶ CommRingCat.of Ω, t = Spec.map ψ ≫ curveGenericPoint C U := by
  have key : ∀ (x : U) (φ : (U : Scheme).presheaf.stalk x ⟶ CommRingCat.of Ω),
      U.ι x = genericPoint C →
      ∃ ψ : C.functionField ⟶ CommRingCat.of Ω,
        Spec.map φ ≫ (U : Scheme).fromSpecStalk x = Spec.map ψ ≫ curveGenericPoint C U := by
    rintro ⟨x, hxU⟩ φ hx
    rw [Scheme.Opens.ι_apply] at hx
    subst hx
    refine ⟨U.ι.stalkMap ⟨genericPoint C, hxU⟩ ≫ φ, ?_⟩
    simp only [curveGenericPoint, Scheme.Opens.fromSpecStalkOfMem, Spec.map_comp, Spec.map_inv,
      Category.assoc, IsIso.hom_inv_id_assoc]
  obtain ⟨ψ, hψ⟩ := key _ (Scheme.stalkClosedPointTo t) ht
  exact ⟨ψ, (Scheme.Spec_stalkClosedPointTo_fromSpecStalk t).symm.trans hψ⟩

end GenericPoint

section Fiber

variable {C D : Scheme.{u}} [IsIntegral C] [IsIntegral D] (f : D ⟶ C) (U : C.Opens) [Nonempty U]
  [Nonempty (f ⁻¹ᵁ U)] (hgen : f (genericPoint D) = genericPoint C)

/-- The generic point of `f⁻¹(U)` lies over the generic point of `U`, through the map of
function fields `K(C) ⟶ K(D)`. -/
@[reassoc]
theorem curveGenericPoint_comp_morphismRestrict :
    curveGenericPoint D (f ⁻¹ᵁ U) ≫ (f ∣_ U) =
      Spec.map (f.functionFieldMap hgen) ≫ curveGenericPoint C U := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι]
  unfold curveGenericPoint
  rw [Scheme.Opens.fromSpecStalkOfMem_ι_assoc, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Hom.functionFieldMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

variable [IsFinite f] (Ω : Type u) [Field Ω] [Algebra C.functionField Ω]

omit [Nonempty (f ⁻¹ᵁ U)] in
set_option backward.isDefEq.respectTransparency false in
/-- A geometric point of `f⁻¹(U)` over the geometric generic point `Spec Ω ⟶ U` lies over the
generic point of `D`. -/
theorem geometricFiber_apply_closedPoint (t : (f ∣_ U).GeometricFiber
      (Scheme.specAlgebraMap C.functionField Ω ≫ curveGenericPoint C U)) :
    (f ⁻¹ᵁ U).ι (t.1 (IsLocalRing.closedPoint Ω)) = genericPoint D := by
  apply Scheme.Hom.eq_genericPoint_of_apply_eq f
  have h1 : f ((f ⁻¹ᵁ U).ι (t.1 (IsLocalRing.closedPoint Ω))) =
      U.ι ((f ∣_ U) (t.1 (IsLocalRing.closedPoint Ω))) := by
    rw [← Scheme.Hom.comp_apply (f ⁻¹ᵁ U).ι f, ← Scheme.Hom.comp_apply (f ∣_ U) U.ι,
      morphismRestrict_ι]
  have h2 : (f ∣_ U) (t.1 (IsLocalRing.closedPoint Ω)) =
      curveGenericPoint C U (Spec.map (CommRingCat.ofHom (algebraMap C.functionField Ω))
        (IsLocalRing.closedPoint Ω)) := by
    rw [← Scheme.Hom.comp_apply, t.2]
    rfl
  rw [h1, h2, Spec_closedPoint, ← Scheme.Hom.comp_apply]
  unfold curveGenericPoint
  rw [Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]

/-- The geometric point `Spec Ω ⟶ f⁻¹(U)` over the geometric generic point `Spec Ω ⟶ U` given by
a `K(C)`-embedding `ψ : K(D) ⟶ Ω`: `Spec ψ` followed by the generic point of `f⁻¹(U)`. -/
def algHomToGeometricFiber :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    (D.functionField →ₐ[C.functionField] Ω) →
      (f ∣_ U).GeometricFiber (Scheme.specAlgebraMap C.functionField Ω ≫ curveGenericPoint C U) :=
  letI := (f.functionFieldMap hgen).hom.toAlgebra
  fun ψ ↦ ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ curveGenericPoint D (f ⁻¹ᵁ U), by
    rw [Category.assoc, curveGenericPoint_comp_morphismRestrict f U hgen, ← Spec.map_comp_assoc,
      Scheme.specAlgebraMap]
    congr 2
    ext x
    exact ψ.commutes x⟩

/-- The geometric points of `f⁻¹(U)` over the geometric generic point `Spec Ω ⟶ U` are the
`K(C)`-embeddings `K(D) ⟶ Ω`. -/
theorem algHomToGeometricFiber_bijective :
    Function.Bijective (algHomToGeometricFiber f U hgen Ω) := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  refine ⟨fun ψ₁ ψ₂ h ↦ ?_, fun t ↦ ?_⟩
  · have h' := SpecMap_comp_curveGenericPoint_injective (f ⁻¹ᵁ U) (congrArg Subtype.val h)
    ext x
    exact congrArg (fun φ : D.functionField ⟶ CommRingCat.of Ω ↦ φ.hom x) h'
  · obtain ⟨ψ, hψ⟩ := exists_eq_SpecMap_comp_curveGenericPoint (f ⁻¹ᵁ U) t.1
      (geometricFiber_apply_closedPoint f U Ω t)
    have hc : f.functionFieldMap hgen ≫ ψ =
        CommRingCat.ofHom (algebraMap C.functionField Ω) := by
      apply SpecMap_comp_curveGenericPoint_injective U
      rw [Spec.map_comp, Category.assoc, ← curveGenericPoint_comp_morphismRestrict f U hgen,
        ← Category.assoc, ← hψ]
      exact t.2
    refine ⟨{ toRingHom := ψ.hom, commutes' := fun r ↦ ?_ }, ?_⟩
    · exact congrArg (fun φ : C.functionField ⟶ CommRingCat.of Ω ↦ φ.hom r) hc
    · apply Subtype.ext
      exact hψ.symm

/-- **The degree of a finite étale cover as the number of geometric points over the generic
point.** For a finite morphism `f : D ⟶ C` of integral schemes, étale over `U` with nonempty
preimage, and `Ω` algebraically closed over `K(C)`, the number of geometric points of `f⁻¹(U)`
over the geometric generic point `Spec Ω ⟶ U` is `[K(D) : K(C)]`. -/
theorem natCard_geometricFiber [IsAlgClosed Ω] [Etale (f ∣_ U)] :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    Nat.card ((f ∣_ U).GeometricFiber
      (Scheme.specAlgebraMap C.functionField Ω ≫ curveGenericPoint C U)) =
      Module.finrank C.functionField D.functionField := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional C.functionField D.functionField :=
    Scheme.Hom.finiteDimensional_functionField f hgen
  have : Algebra.IsSeparable C.functionField D.functionField := by
    set V := f ⁻¹ᵁ U
    have hV : V.ι (genericPoint V) = genericPoint D := genericPoint_eq_of_isOpenImmersion V.ι
    have hVf : (V.ι ≫ f) (genericPoint V) = genericPoint C := by
      rw [Scheme.Hom.comp_apply, hV, hgen]
    have : FormallyUnramified (V.ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
    have : LocallyOfFiniteType (V.ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
    have hs := isSeparable_functionFieldMap (V.ι ≫ f) hVf
    let := ((V.ι ≫ f).functionFieldMap hVf).hom.toAlgebra
    refine Algebra.IsSeparable.of_algHom (f :=
      ({ toRingHom := (V.ι.functionFieldMap hV).hom, commutes' := fun k ↦ ?_ } :
        D.functionField →ₐ[C.functionField] V.toScheme.functionField))
    change (V.ι.functionFieldMap hV).hom ((f.functionFieldMap hgen).hom k) =
      ((V.ι ≫ f).functionFieldMap hVf).hom k
    rw [functionFieldMap_comp V.ι f hV hgen]
    rfl
  rw [← Nat.card_eq_of_bijective _ (algHomToGeometricFiber_bijective f U hgen Ω)]
  exact AlgHom.natCard_of_splits _ _ _ (fun _ ↦ IsAlgClosed.splits _)

end Fiber

section Main

set_option synthInstance.maxHeartbeats 400000 in
/-- **The generic rank of a finite direct image** (Raynaud 1965, §4, proof of Lemme 1). For a
finite morphism `f : D ⟶ C` of integral schemes, étale over a nonempty open `U ⊆ C` with
nonempty preimage, a field `Λ` and an étale sheaf `G` of `Λ`-modules on `f⁻¹(U)`, the rank of
`(f|_U)_* G` is `[K(D) : K(C)] · rank(G)`. -/
theorem torsionGenericRankFiniteLowerStar : TorsionGenericRankFiniteLowerStarStatement.{u} := by
  intro C D _ _ f _ U _ _ _ hgen Λ _ G
  let := (f.functionFieldMap hgen).hom.toAlgebra
  let Ω := AlgebraicClosure C.functionField
  let V := f ⁻¹ᵁ U
  let y := Scheme.specAlgebraMap C.functionField Ω ≫ curveGenericPoint C U
  let S := ((Scheme.pointSmallEtale (curveGeometricGenericPoint V)).sheafFiber
    (A := ModuleCat.{u + 1} Λ)).obj G
  have factor : ∀ t : (f ∣_ U).GeometricFiber y,
      Nonempty (((Scheme.pointSmallEtale t.1).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj G ≅ S) := by
    intro t
    obtain ⟨ψ, rfl⟩ := (algHomToGeometricFiber_bijective f U hgen Ω).2 t
    let := ψ.toRingHom.toAlgebra
    exact ⟨genericSheafFiberIso Λ V Ω G⟩
  have := Fintype.ofFinite ((f ∣_ U).GeometricFiber y)
  let e := Etale.stalkIsoPi (ModuleCat.{u + 1} Λ) (f ∣_ U) y G ≪≫
    ModuleCat.piIsoPi.{u + 1, u, u + 1} _
  let e' : (∀ t : (f ∣_ U).GeometricFiber y,
      ((Scheme.pointSmallEtale t.1).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj G) ≃ₗ[Λ]
      ((f ∣_ U).GeometricFiber y → S) :=
    LinearEquiv.piCongrRight fun t ↦ (factor t).some.toLinearEquiv
  rw [torsionGenericRank_eq_finrank_sheafFiber Λ U Ω, e.toLinearEquiv.finrank_eq,
    e'.finrank_eq, Module.finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul,
    Cardinal.toNat_natCast, Cardinal.toNat_lift, ← Nat.card_eq_fintype_card,
    natCard_geometricFiber f U hgen Ω]
  rfl

end Main

end Langlands.Henniart.Laumon
