import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.CondensedIntegralBaseChange
import Langlands.AlgebraicGeometry.CondensedRightDerivedBaseChange
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceLocal
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs
import WeilConjectures.AlgebraicGeometry.ProEtaleModuleConstructiblePullback
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleStratum
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Constructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.OpenClosed
import WeilConjectures.Tactic.ExactModProofs

/-! # The Frobenius sequence and open extension by zero -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Recollement

open Langlands.IsoAlgebra

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasInjectiveResolutions D] {L : C ⥤ D} {R : D ⥤ C} {T : D ⥤ D}
  [T.IsEquivalence] [R.Additive] (e : L ⋙ T ≅ L) (a : L ⊣ R)
  {Copen Cclosed : Type*} [Category* Copen] [Abelian Copen] [Category* Cclosed] [Abelian Cclosed]

private theorem frobeniusSequence_of_open_exact_and_closed_zero
    (G : C ⥤ Copen) (I : C ⥤ Cclosed)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    (hjoint : ∀ M : C, IsZero (G.obj M) → IsZero (I.obj M) → IsZero M) (M : C)
    (hopen : ((frobeniusShortComplex e a M).map G).Exact ∧
      Mono (G.map (a.unit.app M)) ∧ Epi (G.map (frobAut e a M - 𝟙 _)))
    (hclosed : IsZero (I.obj M)) (hclosed' : IsZero (I.obj (R.obj (L.obj M))))
    (hacyc : R.rightAcyclic (L.obj M)) : frobeniusSequence e a M := by
  let S := frobeniusShortComplex e a M
  have hS₀ : (S.map I).Exact := ShortComplex.exact_of_isZero_X₂ _ hclosed'
  have hex : S.Exact :=
    (ShortComplex.exact_iff_isZero_homology _).2 (hjoint _
      (((ShortComplex.exact_iff_isZero_homology _).1 hopen.1).of_iso (S.mapHomologyIso G).symm)
      (((ShortComplex.exact_iff_isZero_homology _).1 hS₀).of_iso (S.mapHomologyIso I).symm))
  let η := a.unit.app M
  have : Mono (G.map η) := hopen.2.1
  have : Mono (I.map η) := ⟨fun g h _ ↦ hclosed.eq_of_tgt g h⟩
  have hmono : Mono η := Preadditive.mono_of_isZero_kernel _ (hjoint _
    ((isZero_kernel_of_mono (G.map η)).of_iso (PreservesKernel.iso G η))
    ((isZero_kernel_of_mono (I.map η)).of_iso (PreservesKernel.iso I η)))
  let δ := frobAut e a M - 𝟙 _
  have : Epi (G.map δ) := hopen.2.2
  have : Epi (I.map δ) := ⟨fun g h _ ↦ hclosed'.eq_of_src g h⟩
  have hepi : Epi δ := Preadditive.epi_of_isZero_cokernel _ (hjoint _
    ((isZero_cokernel_of_epi (G.map δ)).of_iso (PreservesCokernel.iso G δ))
    ((isZero_cokernel_of_epi (I.map δ)).of_iso (PreservesCokernel.iso I δ)))
  exact (frobeniusSequence_iff e a M).2
    ⟨(unitIsoLocus_ofCompIsoAdjunction_iff e a M).2 ⟨hex, hmono⟩,
      (transportAutSubIdEpi_iff e a M).2 hepi, hacyc⟩

end Recollement

section GeometricBaseChange

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {X V : Scheme.{u}} (t : X ⟶ Spec (.of k)) (v : V ⟶ X)

private abbrev Modules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

private abbrev fiberSquare := Scheme.Hom.isPullback_geometricFiberMap v (rfl : v ≫ t = v ≫ t)

/-- The comparison of pullbacks around the geometric-fibre square of `v`. -/
private def geometricFiberComparison :
    (v)^*⟦Λ⟧ ⋙ ((v ≫ t).geometricFiberProj)^*⟦Λ⟧ ≅
      (t.geometricFiberProj)^*⟦Λ⟧ ⋙ (Scheme.Hom.geometricFiberMap v (rfl : v ≫ t = v ≫ t))^*⟦Λ⟧ :=
  geometricFiberUpperStarComparison Λ v (rfl : v ≫ t = v ≫ t)

set_option maxHeartbeats 1000000 in
/-- Geometric-fibre base change in degree `n`, stated with explicit pullbacks. -/
private theorem geometricFiberBaseChange_apply (M : Modules Λ X)
    (hbc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj v
      (v ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap v (rfl : v ≫ t = v ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj M)) (n : ℕ) :
    Nonempty ((v)^*⟦Λ⟧.obj ((((t.geometricFiberProj)_*⟦Λ⟧).rightDerived n).obj
      ((t.geometricFiberProj)^*⟦Λ⟧.obj M)) ≅
      ((((v ≫ t).geometricFiberProj)_*⟦Λ⟧).rightDerived n).obj
        ((Scheme.Hom.geometricFiberMap v (rfl : v ≫ t = v ≫ t))^*⟦Λ⟧.obj
          ((t.geometricFiberProj)^*⟦Λ⟧.obj M))) :=
  hbc n

end GeometricBaseChange

/-- Vanishing transported along a comparison of composite functors, stated with the composites
applied objectwise so that its uses need no unfolding of `Functor.comp`. -/
private theorem isZero_of_comp_comparison {A B B' C D : Type*} [Category* A] [Category* B]
    [Category* B'] [Category* C] [Category* D]
    (P : A ⥤ B) (Q : B ⥤ C) (G₁ : A ⥤ B') (G₂ : B' ⥤ C) (F : C ⥤ D)
    (ζ : P ⋙ Q ≅ G₁ ⋙ G₂) (M : A) {Y : D}
    (h : Nonempty (Y ≅ F.obj (G₂.obj (G₁.obj M)))) (hz : IsZero (F.obj (Q.obj (P.obj M)))) :
    IsZero Y :=
  (hz.of_iso (F.mapIso (ζ.app M).symm)).of_iso h.some

section OpenExtension

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X U Z : Scheme.{u}} (t : X ⟶ Spec (.of k))
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (i : Z ⟶ X) [IsClosedImmersion i]

private abbrev fiberProperty {V : Scheme.{u}} (s : V ⟶ Spec (.of k)) :=
  IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ s)
    (upperStarLowerStarAdjunction Λ s.geometricFiberProj)

set_option maxHeartbeats 1000000 in
omit [Finite k] in
/-- Vanishing of a classical right derived image after pullback along `v`, from geometric-fibre
base change along `v` and vanishing over the geometric fibre of the source of `v`. -/
private theorem isZero_upperStar_rightDerived_of_baseChange {V : Scheme.{u}} (v : V ⟶ X)
    (M : Modules Λ X) (hbc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj v
      (v ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap v (rfl : v ≫ t = v ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj M)) (n : ℕ)
    (hz : IsZero (((((v ≫ t).geometricFiberProj)_*⟦Λ⟧).rightDerived n).obj
      (((v ≫ t).geometricFiberProj)^*⟦Λ⟧.obj ((v)^*⟦Λ⟧.obj M)))) :
    IsZero ((v)^*⟦Λ⟧.obj ((((t.geometricFiberProj)_*⟦Λ⟧).rightDerived n).obj
      ((t.geometricFiberProj)^*⟦Λ⟧.obj M))) :=
  isZero_of_comp_comparison (v)^*⟦Λ⟧ ((v ≫ t).geometricFiberProj)^*⟦Λ⟧
    (t.geometricFiberProj)^*⟦Λ⟧ (Scheme.Hom.geometricFiberMap v (rfl : v ≫ t = v ≫ t))^*⟦Λ⟧
    ((((v ≫ t).geometricFiberProj)_*⟦Λ⟧).rightDerived n)
    (geometricFiberComparison Λ t v) M (geometricFiberBaseChange_apply Λ t v M hbc n) hz

set_option maxHeartbeats 1000000 in
/-- Restricting an extension by zero back to the open recovers the Frobenius property. -/
private theorem fiberProperty_upperStar_openImmersionLowerShriek (N : Modules Λ U)
    (hN : fiberProperty Λ (j ≫ t) N) :
    fiberProperty Λ (j ≫ t) ((j)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N)) := by
  have : IsIso (openImmersionLowerShriekUpperStarAdjunction Λ j).unit :=
    (openImmersionLowerShriekUpperStarAdjunction Λ j).unit_isIso_of_L_fully_faithful
  exact (fiberProperty Λ (j ≫ t)).prop_of_iso
    (asIso ((openImmersionLowerShriekUpperStarAdjunction Λ j).unit.app N)) hN

set_option maxHeartbeats 1000000 in
/-- The classical right derived images of `p^* (j_! N)` vanish after restriction to the closed
complement. -/
private theorem isZero_closed_rightDerived
    (hij : IsCompl (Set.range i.base) (Set.range j.base)) (N : Modules Λ U)
    (hibc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj i
      (i ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap i (rfl : i ≫ t = i ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N))) (n : ℕ) :
    IsZero ((i)^*⟦Λ⟧.obj ((((t.geometricFiberProj)_*⟦Λ⟧).rightDerived n).obj
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N)))) :=
  isZero_upperStar_rightDerived_of_baseChange Λ t i _ hibc n
    (((((i ≫ t).geometricFiberProj)_*⟦Λ⟧).rightDerived n).map_isZero
      (((i ≫ t).geometricFiberProj)^*⟦Λ⟧.map_isZero
        (isZero_upperStar_obj_openImmersionLowerShriek_of_disjoint Λ j i hij.symm.disjoint N)))

set_option maxHeartbeats 1000000 in
/-- The degree-zero case: `p_* p^* (j_! N)` vanishes after restriction to the closed
complement. -/
private theorem isZero_closed_lowerStar
    (hij : IsCompl (Set.range i.base) (Set.range j.base)) (N : Modules Λ U)
    (hibc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj i
      (i ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap i (rfl : i ≫ t = i ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N))) :
    IsZero ((i)^*⟦Λ⟧.obj ((t.geometricFiberProj)_*⟦Λ⟧.obj
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N)))) :=
  (isZero_closed_rightDerived Λ t j i hij N hibc 0).of_iso (((i)^*⟦Λ⟧).mapIso
    (((t.geometricFiberProj)_*⟦Λ⟧).rightDerivedZeroIsoSelf.app
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N))).symm)

set_option maxHeartbeats 1000000 in
/-- Pushforward acyclicity of `p^* (j_! N)`, detected on the open and its closed complement. -/
private theorem rightAcyclic_openImmersionLowerShriek
    (hij : IsCompl (Set.range i.base) (Set.range j.base)) (N : Modules Λ U)
    (hU : fiberProperty Λ (j ≫ t) ((j)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N)))
    (hjbc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj j
      (j ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap j (rfl : j ≫ t = j ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N)))
    (hibc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj i
      (i ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap i (rfl : i ≫ t = i ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N))) :
    ((t.geometricFiberProj)_*⟦Λ⟧).rightAcyclic
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N)) := fun q ↦
  isZero_of_isZero_upperStar_of_isCompl Λ i j hij _
    (isZero_closed_rightDerived Λ t j i hij N hibc (q + 1))
    (isZero_upperStar_rightDerived_of_baseChange Λ t j _ hjbc (q + 1) (hU.2.2 q))

set_option maxHeartbeats 1000000 in
private theorem frobeniusSequence_openExtension_of_baseChange
    (hij : IsCompl (Set.range i.base) (Set.range j.base))
    (N : Modules Λ U) (hN : fiberProperty Λ (j ≫ t) N)
    (hjbc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj j
      (j ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap j (rfl : j ≫ t = j ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N)))
    (hibc : Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ t.geometricFiberProj i
      (i ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap i (rfl : i ≫ t = i ≫ t))
      ((t.geometricFiberProj)^*⟦Λ⟧.obj ((j)_!open⟦Λ⟧.obj N))) :
    fiberProperty Λ t ((j)_!open⟦Λ⟧.obj N) := by
  have hU := fiberProperty_upperStar_openImmersionLowerShriek Λ t j N hN
  exact frobeniusSequence_of_open_exact_and_closed_zero
    (geometricFiberProjLowerStarFrobeniusIso Λ t) (upperStarLowerStarAdjunction Λ t.geometricFiberProj)
    (j)^*⟦Λ⟧ (i)^*⟦Λ⟧ (fun K h₁ h₂ ↦ isZero_of_isZero_upperStar_of_isCompl Λ i j hij K h₂ h₁)
    ((j)_!open⟦Λ⟧.obj N)
    (frobeniusSequence_map_exact_of_weaklyEtale Λ t j ((j)_!open⟦Λ⟧.obj N) hU)
    (isZero_upperStar_obj_openImmersionLowerShriek_of_disjoint Λ j i hij.symm.disjoint N)
    (isZero_closed_lowerStar Λ t j i hij N hibc)
    (rightAcyclic_openImmersionLowerShriek Λ t j i hij N hU hjbc hibc)

end OpenExtension

section Padic

set_option maxHeartbeats 600000 in
/-- The classical comparison from derived base change on bounded constructible complexes, for a
constructible module object. -/
private theorem rightDerivedBaseChange_of_boundedConstructible
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {S T S' T' : Scheme.{u}} {f : S ⟶ T} {g : T' ⟶ T} {f' : S' ⟶ T'} {g' : S' ⟶ S}
    (sq : CommSq g' f' f g)
    (M : Modules Λ S) (hM : IsConstructibleModuleObject (condensedRingObj Λ S) M)
    (h : ∀ K : _root_.DerivedCategory (Modules Λ S),
      boundedConstructible (condensedRingObj Λ S) K →
      IsIso ((CondensedRing.baseChangeMap Λ sq).app K)) :
    Langlands.ProEtale.RightDerivedLowerStarBaseChange Λ f g f' g' M := by
  refine Langlands.ProEtale.rightDerivedLowerStarBaseChange_nonempty_iso Λ sq M ?_
  exact h _ (boundedConstructible_singleFunctor_zero_obj Λ M hM)

set_option maxHeartbeats 600000 in
private theorem rightDerivedBaseChange_of_integral_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime]
    {S T S' T' : Scheme.{u}} {f : S ⟶ T} {g : T' ⟶ T} {f' : S' ⟶ T'} {g' : S' ⟶ S}
    [IsIntegralHom f] [IsNoetherian S] [CompactSpace S'] [QuasiSeparatedSpace S']
    [CompactSpace T] [QuasiSeparatedSpace T] [CompactSpace T'] [QuasiSeparatedSpace T']
    (sq : IsPullback g' f' f g)
    (M : Modules (Profinite.padicAlgClRingObj ℓ) S)
    (hM : IsConstructibleModuleObject (condensedRingObj (Profinite.padicAlgClRingObj ℓ) S) M) :
    Langlands.ProEtale.RightDerivedLowerStarBaseChange (Profinite.padicAlgClRingObj ℓ)
      f g f' g' M := by
  refine rightDerivedBaseChange_of_boundedConstructible (Profinite.padicAlgClRingObj ℓ)
    sq.toCommSq M hM ?_
  intro K hK
  cast_proofs Langlands.ProEtale.isIso_baseChangeMap_app_padicAlgCl_of_isIntegralHom ℓ sq K hK

private theorem isIntegralHom_geometricFiberProj {k : Type u} [Field k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) : IsIntegralHom t.geometricFiberProj := by
  have hk : IsIntegralHom (Scheme.specAlgebraicClosure k).hom := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    rw [IsIntegralHom.SpecMap_iff]
    exact Algebra.IsIntegral.isIntegral (R := k) (A := AlgebraicClosure k)
  exact MorphismProperty.of_isPullback (P := @IsIntegralHom)
    (IsPullback.of_hasPullback t (Scheme.specAlgebraicClosure k).hom).flip hk

set_option maxHeartbeats 500000 in
private theorem geometricFiberBaseChange_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type u} [Field k] {X V : Scheme.{u}} (t : X ⟶ Spec (.of k))
    [IsNoetherian t.geometricFiber] [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace V] [QuasiSeparatedSpace V] (v : V ⟶ X)
    (M : Modules (Profinite.padicAlgClRingObj ℓ) X)
    (hM : IsConstructibleModuleObject (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) M) :
    Langlands.ProEtale.RightDerivedLowerStarBaseChange (Profinite.padicAlgClRingObj ℓ) t.geometricFiberProj v
      (v ≫ t).geometricFiberProj (Scheme.Hom.geometricFiberMap v (rfl : v ≫ t = v ≫ t))
      ((t.geometricFiberProj)^*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj M) := by
  have : IsIntegralHom t.geometricFiberProj := isIntegralHom_geometricFiberProj t
  have : CompactSpace (v ≫ t).geometricFiber :=
    QuasiCompact.compactSpace_of_compactSpace (v ≫ t).geometricFiberProj
  have : QuasiSeparatedSpace (v ≫ t).geometricFiber :=
    quasiSeparatedSpace_of_quasiSeparated (v ≫ t).geometricFiberProj
  exact rightDerivedBaseChange_of_integral_padicAlgCl ℓ (fiberSquare t v) _
    (isConstructibleModuleObject_upperStar (Profinite.padicAlgClRingObj ℓ)
      t.geometricFiberProj M hM)

private theorem isNoetherian_geometricFiber_of_finiteType {k : Type u} [Field k]
    {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
    [LocallyOfFiniteType t] [QuasiCompact t] : IsNoetherian t.geometricFiber := by
  have h₁ : LocallyOfFiniteType (pullback.snd t (Scheme.specAlgebraicClosure k).hom) :=
    inferInstance
  have h₂ : QuasiCompact (pullback.snd t (Scheme.specAlgebraicClosure k).hom) := inferInstance
  have : LocallyOfFiniteType t.geometricFiberToAlgebraicClosure := h₁
  have : QuasiCompact t.geometricFiberToAlgebraicClosure := h₂
  exact isNoetherian_of_locallyOfFiniteType t.geometricFiberToAlgebraicClosure

set_option maxHeartbeats 600000 in
/-- Extension by zero along an open immersion preserves the Frobenius sequence in the
constructible setting. -/
theorem condensedFrobeniusSequenceOpenExtension :
    CondensedFrobeniusSequenceOpenExtensionStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ U N hN hSeq
  have : IsNoetherian X.left := isNoetherian_left X
  have : IsNoetherian X.hom.geometricFiber := isNoetherian_geometricFiber_of_finiteType X.hom
  have : QuasiCompact U.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace U.ι
  have : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated U.ι
  have hZc := QuasiCompact.compactSpace_of_compactSpace U.closedComplement
  have hZqs := quasiSeparatedSpace_of_quasiSeparated U.closedComplement
  have hc : IsCompl (Set.range U.closedComplement.base) (Set.range U.ι.base) := by
    rw [Scheme.Opens.range_closedComplement, Scheme.Opens.range_ι]
    exact isCompl_compl.symm
  have hM : IsConstructibleModuleObject
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left)
      ((U.ι)_!open⟦Profinite.padicAlgClRingObj ℓ⟧.obj N) :=
    isConstructibleModuleObject_openImmersionLowerShriek_obj
      (Profinite.padicAlgClRingObj ℓ) U.ι N hN
  have hjbc := geometricFiberBaseChange_padicAlgCl ℓ X.hom U.ι _ hM
  have hibc := geometricFiberBaseChange_padicAlgCl ℓ X.hom U.closedComplement _ hM
  exact frobeniusSequence_openExtension_of_baseChange (Profinite.padicAlgClRingObj ℓ) X.hom
    U.ι U.closedComplement hc N hSeq hjbc hibc

end Padic

end Langlands.Henniart.Laumon
