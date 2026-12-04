import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceLocal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralLisseDerivedAux
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.WeilSheaf.CondensedModelBoundedConstructible

/-! # Pro-étale locality of the Frobenius sequence

Weakly étale pullback compares the Frobenius complexes using the base-change mate
in the categories of automorphisms. Exactness and pushforward acyclicity descend
along a pro-étale cover. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
/-- Exactness and the outer mono and epi conditions of the Frobenius complex hold after
weakly étale pullback if the pulled-back module has the Frobenius property. -/
theorem frobeniusSequence_map_exact_of_weaklyEtale {U : Scheme.{u}} (v : U ⟶ X)
    [WeaklyEtale v]
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (h : IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ (v ≫ t))
      (upperStarLowerStarAdjunction Λ (v ≫ t).geometricFiberProj) ((v)^*⟦Λ⟧.obj M)) :
    ((IsoAlgebra.frobeniusShortComplex (geometricFiberProjLowerStarFrobeniusIso Λ t)
      (upperStarLowerStarAdjunction Λ t.geometricFiberProj) M).map (v)^*⟦Λ⟧).Exact ∧
      Mono ((v)^*⟦Λ⟧.map ((upperStarLowerStarAdjunction Λ t.geometricFiberProj).unit.app M)) ∧
      Epi ((v)^*⟦Λ⟧.map (IsoAlgebra.frobAut (geometricFiberProjLowerStarFrobeniusIso Λ t)
        (upperStarLowerStarAdjunction Λ t.geometricFiberProj) M - 𝟙 _)) := by
  let e := geometricFiberProjLowerStarFrobeniusIso Λ t
  let e' := geometricFiberProjLowerStarFrobeniusIso Λ (v ≫ t)
  let adj := upperStarLowerStarAdjunction Λ t.geometricFiberProj
  let adj' := upperStarLowerStarAdjunction Λ (v ≫ t).geometricFiberProj
  have hζ := upperStarWeilCompatible Λ v (rfl : v ≫ t = v ≫ t)
  let B := IsoAlgebra.baseChangeLift adj adj' hζ M
  have hsq := Scheme.Hom.isPullback_geometricFiberMap v (rfl : v ≫ t = v ≫ t)
  have : WeaklyEtale (Scheme.Hom.geometricFiberMap v (rfl : v ≫ t = v ≫ t)) :=
    MorphismProperty.of_isPullback (P := @WeaklyEtale) hsq.flip ‹WeaklyEtale v›
  let ζ := geometricFiberUpperStarComparison Λ v (rfl : v ≫ t = v ≫ t)
  let θ := (lowerStarBaseChangeIso Λ hsq).app ((t.geometricFiberProj)^*⟦Λ⟧.obj M) ≪≫
    ((v ≫ t).geometricFiberProj)_*⟦Λ⟧.mapIso (ζ.app M).symm
  have hcomp : ζ.hom =
      (upperStarSquareComparison Λ hsq.toCommSq).hom :=
    upperStarSquareComparison_flip_inv (Λ := Λ) hsq.toCommSq
  have hB : B.hom.f = θ.hom := by
    refine (IsoAlgebra.baseChangeLift_hom_f adj adj' hζ M).trans ?_
    change _ = (lowerStarBaseChange Λ hsq.toCommSq).app
      ((t.geometricFiberProj)^*⟦Λ⟧.obj M) ≫ ((v ≫ t).geometricFiberProj)_*⟦Λ⟧.map (ζ.inv.app M)
    rw [lowerStarBaseChange_eq, Adjunction.exchangeRight_eq_mateEquiv, ← hcomp]
  have hu : (v)^*⟦Λ⟧.map (adj.unit.app M) ≫ θ.hom = adj'.unit.app ((v)^*⟦Λ⟧.obj M) :=
    (congrArg ((v)^*⟦Λ⟧.map (adj.unit.app M) ≫ ·) hB.symm).trans
      (congrArg (fun f ↦ f.hom.f) (IsoAlgebra.unit_baseChangeLift adj adj' hζ M))
  have hψ : (v)^*⟦Λ⟧.map (IsoAlgebra.frobAut e adj M) ≫ θ.hom =
      θ.hom ≫ IsoAlgebra.frobAut e' adj' ((v)^*⟦Λ⟧.obj M) :=
    (congrArg ((v)^*⟦Λ⟧.map (IsoAlgebra.frobAut e adj M) ≫ ·) hB.symm).trans
      ((IsoAlgebra.frobAut_baseChangeLift adj adj' hζ M).trans
        (congrArg (· ≫ IsoAlgebra.frobAut e' adj' ((v)^*⟦Λ⟧.obj M)) hB))
  exact IsoAlgebra.frobeniusSequence_map_exact e adj e' adj' (v)^*⟦Λ⟧ M θ hu hψ h

/-- A condensed module object satisfies the Frobenius sequence along `t` if its pullback
along each member of a pro-étale cover satisfies the sequence over that member. -/
theorem frobeniusSequence_of_proetaleCover
    (𝒰 : Scheme.Cover.{u} Scheme.proetalePrecoverage X)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (h : ∀ i, IsoAlgebra.frobeniusSequence
      (geometricFiberProjLowerStarFrobeniusIso Λ (𝒰.f i ≫ t))
      (upperStarLowerStarAdjunction Λ (𝒰.f i ≫ t).geometricFiberProj) ((𝒰.f i)^*⟦Λ⟧.obj M)) :
    IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ t)
      (upperStarLowerStarAdjunction Λ t.geometricFiberProj) M := by
  let Φ (i : 𝒰.I₀) := (𝒰.f i)^*⟦Λ⟧
  let Ψ (i : 𝒰.I₀) := (Scheme.Hom.geometricFiberMap (𝒰.f i) (rfl : 𝒰.f i ≫ t = 𝒰.f i ≫ t))^*⟦Λ⟧
  let R := (t.geometricFiberProj)_*⟦Λ⟧
  let R' (i : 𝒰.I₀) := ((𝒰.f i ≫ t).geometricFiberProj)_*⟦Λ⟧
  let hsq (i : 𝒰.I₀) := Scheme.Hom.isPullback_geometricFiberMap (𝒰.f i)
    (rfl : 𝒰.f i ≫ t = 𝒰.f i ≫ t)
  have (i : 𝒰.I₀) : WeaklyEtale (𝒰.f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ 𝒰.mem₀ (.mk i)
  have (i : 𝒰.I₀) : WeaklyEtale
      (Scheme.Hom.geometricFiberMap (𝒰.f i) (rfl : 𝒰.f i ≫ t = 𝒰.f i ≫ t)) :=
    MorphismProperty.of_isPullback (P := @WeaklyEtale) (hsq i).flip (inferInstance : WeaklyEtale (𝒰.f i))
  have hΦ : ∀ A, (∀ i, IsZero ((Φ i).obj A)) → IsZero A :=
    fun _ ↦ isZero_of_forall_isZero_upperStar_cover (Λ := Λ) 𝒰
  have hloc (i : 𝒰.I₀) := frobeniusSequence_map_exact_of_weaklyEtale Λ t (𝒰.f i) M (h i)
  refine IsoAlgebra.frobeniusSequence_of_forall_map _
    (upperStarLowerStarAdjunction Λ t.geometricFiberProj) Φ hΦ M (fun i ↦ (hloc i).1)
    (fun i ↦ (hloc i).2.1) (fun i ↦ (hloc i).2.2) ?_
  have : PreservesLimitsOfSize.{0, 0} R :=
    (upperStarLowerStarAdjunction Λ t.geometricFiberProj).rightAdjoint_preservesLimits
  have (i : 𝒰.I₀) : PreservesFiniteLimits (R' i) := by
    have : PreservesLimitsOfSize.{0, 0} (R' i) :=
      (upperStarLowerStarAdjunction Λ (𝒰.f i ≫ t).geometricFiberProj).rightAdjoint_preservesLimits
    infer_instance
  let β (i : 𝒰.I₀) : R ⋙ Φ i ≅ Ψ i ⋙ R' i := lowerStarBaseChangeIso Λ (hsq i)
  refine IsoAlgebra.rightAcyclic_of_forall_map Φ hΦ R R' Ψ β ?_ ?_
  · intro i I _
    have := Injective.injective_of_adjoint (weaklyEtaleLowerShriekUpperStarAdjunction Λ
      (Scheme.Hom.geometricFiberMap (𝒰.f i) (rfl : 𝒰.f i ≫ t = 𝒰.f i ≫ t))) I
    exact Functor.rightAcyclic_of_injective ((Ψ i).obj I)
  · intro i
    exact (R' i).rightAcyclic.prop_of_iso
      ((geometricFiberUpperStarComparison Λ (𝒰.f i) (rfl : 𝒰.f i ≫ t = 𝒰.f i ≫ t)).app M)
      (h i).2.2

/-- The Frobenius sequence for regular modules on schemes over `k` implies the
Frobenius sequence for pro-étale locally free module objects of finite rank. -/
theorem frobeniusSequence_of_isLocallyFree
    (hreg : ∀ (U : Scheme.{u}) (s : U ⟶ Spec (.of k)), IsoAlgebra.frobeniusSequence
      (geometricFiberProjLowerStarFrobeniusIso Λ s)
      (upperStarLowerStarAdjunction Λ s.geometricFiberProj) (Mod.regular (condensedRingObj Λ U)))
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (hM : IsLocallyFree (condensedRingObj Λ X) M) :
    IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ t)
      (upperStarLowerStarAdjunction Λ t.geometricFiberProj) M := by
  obtain ⟨𝒰, h𝒰⟩ := hM
  refine frobeniusSequence_of_proetaleCover Λ t 𝒰 M fun i ↦ ?_
  obtain ⟨n, ⟨e⟩⟩ := (isFree_mapMod_iff Λ (𝒰.f i) M).1 (h𝒰 i)
  let s := 𝒰.f i ≫ t
  let P := IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ s)
    (upperStarLowerStarAdjunction Λ s.geometricFiberProj)
  have hfree : P (Mod.finiteFree (condensedRingObj Λ (𝒰.X i)) n) :=
    P.prop_biproduct_of_extensions _ (fun _ ↦ hreg (𝒰.X i) s)
  exact P.prop_of_iso e.symm hfree

end Langlands.Henniart.Laumon
