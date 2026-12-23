import Langlands.Geometry.Perverse.AffineArtin
import Langlands.Geometry.Perverse.AffineArtinIntegral
import Langlands.Geometry.Perverse.AffineArtinScalar
import Langlands.Geometry.Perverse.GeometricEvaluationProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarEllAdicBound

/-! # Relative affine Artin vanishing with condensed algebraic closure coefficients -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PadicAlgCl
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

section

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}}
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
  (d r : ℕ) (hd : topologicalKrullDim Y ≤ (d : ℕ∞))
  (hr : topologicalKrullDim (closure {s.base (IsLocalRing.closedPoint Ω)} : Set X) = r)

set_option maxHeartbeats 1500000 in
include a hd hr in
/-- Pass the integral affine bound to a finite extension of the coefficient field. -/
theorem affineArtinSubfield (E : FiniteIntermediateField ℓ)
    (K : ProEtale.BoundedConstructible (ProEtale.condensedRingObj
      (Profinite.continuousMapRingObj E.1) Y)) (b : ℤ) (hb : K.obj.IsLE b) :
    ((L((s)^*⟦Profinite.continuousMapRingObj E.1⟧)).obj
      ((R((f)_*⟦Profinite.continuousMapRingObj E.1⟧)).obj K.obj)).IsLE (b + (↑d - ↑r)) := by
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (f ≫ a)
  obtain ⟨M, ⟨e⟩⟩ := ProEtale.exists_boundedConstructibleExtendScalars_obj_iso Y ℓ E K
  have (W : Scheme.{u}) : PreservesFiniteLimits (Mod.extendScalars
      (ProEtale.coefficientMap (ProEtale.padicIntegersRingObjToContinuousMapRingObj ℓ E) W)) :=
    ProEtale.preservesFiniteLimits_extendScalars_padicIntegersToPadicSubfield ℓ E W
  exact isLE_pull_push_of_extendScalars (ProEtale.padicIntegersRingObjToContinuousMapRingObj ℓ E)
    f s b _ (fun N n _ ↦ isIso_derivedPushHom_app_padicIntegers_of_isGE ℓ E f N n)
    (fun N hN ↦ affineArtinIntegral ℓ E a f s d r hd hr N b hN) M K
    ((ProEtale.boundedConstructible _).ι.mapIso e) hb

set_option maxHeartbeats 1500000 in
include a hd hr in
/-- At a point whose closure has dimension `r`, an affine direct image
increases the ordinary upper bound by at most the signed difference `d - r`. -/
theorem affineArtinAlgCl (K : Db ℓ Y) (b : ℤ) (hb : K.obj.IsLE b) :
    ((L((s)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj
      ((R((f)_*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj K.obj)).IsLE (b + (↑d - ↑r)) := by
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (f ≫ a)
  obtain ⟨E, M, ⟨e⟩⟩ := ProEtale.constructibleCocone_essSurjObj Y ℓ K
  have (W : Scheme.{u}) : PreservesFiniteLimits (Mod.extendScalars
      (ProEtale.coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) W)) :=
    preservesFiniteLimits_extendScalars_padicSubfieldRingObjToPadicAlgCl ℓ W E
  exact isLE_pull_push_of_extendScalars (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
    f s b _ (fun N n _ ↦ isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE ℓ E f N n)
    (fun N hN ↦ affineArtinSubfield ℓ a f s d r hd hr E N b hN) M K
    ((ProEtale.boundedConstructible _).ι.mapIso e) hb

end

set_option maxHeartbeats 1500000 in
private theorem stalkDegree_le (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (K : Db ℓ X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (x : X) (hx : s (IsLocalRing.closedPoint Ω) = x) (i n : ℤ)
    (hi : ¬ IsZero ((stalk ℓ X x i).obj K))
    (hb : ((L((s)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj K.obj).IsLE n) : i ≤ n := by
  by_contra! hlt
  have hz := DerivedCategory.isZero_of_isLE
    ((L((s)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj K.obj) n i hlt
  apply hi
  apply (isZero_fiber_iff ℓ X x ((ordinary ℓ X i).obj K) (K.property.2 i)).mpr
  rw [← hx]
  exact mem_stalkZeroLocus_of_isZero_upperStar (K.property.2 i) s
    (hz.of_iso ((leftDerivedUpperStarHomologyIso (Profinite.padicAlgClRingObj ℓ) s i).app K.obj))

set_option maxHeartbeats 3000000 in
/-- Relative affine Artin vanishing in a single ordinary degree. -/
theorem affineArtin : AffineArtinStatement.{u} := by
  intro k _ hk ℓ _ hne X Y a _ _ _ f _ _ h K b d _ hb hd x i hi
  have : Fact (ringChar k).Prime := by
    constructor
    rcases hk with hf | ⟨k₀, hk₀, hfin, ha, halg⟩
    · exact CharP.prime_ringChar k
    · rw [← Algebra.ringChar_eq k₀ k]
      exact CharP.prime_ringChar k₀
  have : Fact (ringChar k ≠ ℓ) := ⟨hne⟩
  obtain ⟨D, hD⟩ := Etale.exists_topologicalKrullDim_le_of_locallyOfFiniteType a
  have : Nonempty (closure {x} : Set X) := ⟨⟨x, subset_closure rfl⟩⟩
  obtain ⟨r, -, hr⟩ := exists_topologicalKrullDim_eq_natCast (X := (closure {x} : Set X))
    (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le.trans hD)
  let Ω := AlgebraicClosure (X.residueField x)
  let s := geometricPoint X x
  have hs : s.base (IsLocalRing.closedPoint Ω) = x := geometricPoint_apply X x _
  let N : Db ℓ X := ⟨(R((f)_*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj K.obj, h K⟩
  have hle := stalkDegree_le ℓ N s x hs i (b + ((d : ℤ) - r)) hi
    (affineArtinAlgCl ℓ a f s d r hd (by rw [hs, hr]) K b hb)
  refine ⟨by omega, ?_⟩
  rw [hr]
  exact_mod_cast (show r ≤ (b + d - i).toNat by omega)

end Langlands.Geometry.Perverse
