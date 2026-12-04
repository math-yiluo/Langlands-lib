import Langlands.AlgebraicGeometry.AdicCondensedMatrix
import Langlands.AlgebraicGeometry.AdicCondensedScalarFunctions
import Langlands.AlgebraicGeometry.CondensedLatticeDescent
import Langlands.AlgebraicGeometry.SpecifiedFreeLatticeTransition
import Langlands.AlgebraicGeometry.UniversalCoverMatrixTrivialization
import Langlands.Correspondence.Laumon.PrescribedIntegralMonodromy
import WeilConjectures.SixFunctors.ProEtale.Adic.TwistedLatticeTransition
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfCover

/-!
# Realizing the lattice of prescribed monodromy matrices

The loop cocycle of the prescribed matrices on the universal cover gives a lattice
whose local basis is the integral lift of the rational trivialization. Its actual
transition entries are the continuous integral functions given by those matrices.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.AdicSheaf PadicAlgCl
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj

attribute [local instance] Abelian.hasFiniteBiproducts

-- Use the same sheafification instances as the adic matrix comparison.
attribute [-instance] SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules
  SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)

section Transition

variable {P : Scheme.{u}} {n : ℕ}
  (ψ : (⨁ fun _ : Fin n ↦ unit ℓ P) ⟶ ⨁ fun _ : Fin n ↦ unit ℓ P)

set_option maxHeartbeats 400000 in
private theorem adicCondensedFreeMap_integral_entry (i j : Fin n)
    (s : C(P, integers ℓ E.1)) (hs : ∀ z, (unitMatrix ψ j i).1 z = (s z : PadicAlgCl ℓ)) :
    Mod.finFreeEntry (adicCondensedFreeMap ℓ ψ) j i =
      Mod.regularEndRingHom (Γ.map (coefficientMap (integersToPadicAlgCl ℓ E) P)
        (continuousMapCoefficientSectionRingHom P (integers ℓ E.1) s)) := by
  apply End.ext
  refine (adicCondensedFreeMap_entry ℓ ψ i j).trans ?_
  let c : C(P, E) := (⟨Subtype.val, continuous_subtype_val⟩ : C(integers ℓ E.1, E.1)).comp s
  have h := adicUnitEnd_eq_subfieldSection ℓ E
    (biproduct.ι (fun _ : Fin n ↦ unit ℓ P) i ≫ ψ ≫
      biproduct.π (fun _ : Fin n ↦ unit ℓ P) j) c hs
  exact h.trans (congrArg (fun t : Γ (padicAlgClRingObj P ℓ) ↦ (Mod.regularEndRingHom t).asHom)
    (Γ_map_integersToPadicAlgCl ℓ E s).symm)

end Transition

section Reindex

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall in
/-- A basis of the integral lattice over a scheme `A ⟶ S` that is identified with `p : W ⟶ S`
is a basis over `W`. Stated over variables, so that the identification is a substitution;
the adic trivializations are compared, not the condensed bases built from them. -/
private theorem exists_basis_of_heq {S A W : Scheme.{u}} {B : A ⟶ S} {p : W ⟶ S}
    (hA : A = W) (hB : HEq B p) {n : ℕ} {G : AdicSheaf ℓ S}
    {M : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.1) S)}
    {incl : M ⟶ (Mod.comap (coefficientMap (integersToPadicAlgCl.{u} ℓ E) S)).obj
      ((adicSheafEquivCondensedMod ℓ S).functor.obj G)}
    {ε' : (B)^*ᵃ[ℓ].obj G ≅ ⨁ fun _ : Fin n ↦ unit ℓ A}
    (ε : (p)^*ᵃ[ℓ].obj G ≅ ⨁ fun _ : Fin n ↦ unit ℓ W) (hε : HEq ε ε')
    (b : Mod.finiteFree (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.1) A) n ≅
      (CondensedRing.upperStar (Profinite.padicIntegersRingObj.{u} ℓ E.1) B).obj M)
    (hb : b.hom ≫ (CondensedRing.upperStar (Profinite.padicIntegersRingObj.{u} ℓ E.1) B).map incl =
      finiteFreeLatticeUpperStar (integersToPadicAlgCl.{u} ℓ E) (adicCondensedBasis ℓ ε')) :
    ∃ b₀ : Mod.finiteFree (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.1) W) n ≅
        (CondensedRing.upperStar (Profinite.padicIntegersRingObj.{u} ℓ E.1) p).obj M,
      b₀.hom ≫ (CondensedRing.upperStar (Profinite.padicIntegersRingObj.{u} ℓ E.1) p).map incl =
        finiteFreeLatticeUpperStar (integersToPadicAlgCl.{u} ℓ E) (adicCondensedBasis ℓ ε) := by
  subst hA
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hε
  exact ⟨b, hb⟩

end Reindex

section SingleCover

variable {Y W : Scheme.{u}} (p : W ⟶ Y) [WeaklyEtale p] [Surjective p] [QuasiCompact p]
  {F : AdicSheaf ℓ Y} {n : ℕ}
  (ε : (p)^*ᵃ[ℓ].obj F ≅ ⨁ fun _ : Fin n ↦ unit ℓ W)

variable (s s' : Fin n → Fin n → C((pullback p p : Scheme.{u}), integers ℓ E.1))
  (hs : ∀ i j z, (transitionMatrix ε (pullback.fst p p) (pullback.snd p p)
    pullback.condition j i).1 z = (s i j z : PadicAlgCl ℓ))
  (hs' : ∀ i j z, (transitionMatrix ε (pullback.snd p p) (pullback.fst p p)
    pullback.condition.symm j i).1 z = (s' i j z : PadicAlgCl ℓ))

/-- The single pro-étale cover given by `p`. -/
private abbrev singleCover : Scheme.Cover.{u} Scheme.proetalePrecoverage Y :=
  .singleton p (Scheme.Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) inferInstance)

omit [WeaklyEtale p] [Surjective p] [QuasiCompact p] in
set_option maxHeartbeats 400000 in
/-- Transitions of the adic basis with integral entries are defined over the integers. -/
private theorem isDefinedOver_adicCondensedTransition (q₁ q₂ : pullback p p ⟶ W)
    (h : IsPullback q₁ q₂ p p) (hw : q₁ ≫ p = q₂ ≫ p)
    (v : Fin n → Fin n → C((pullback p p : Scheme.{u}), integers ℓ E.1))
    (hv : ∀ i j z, (transitionMatrix ε q₁ q₂ hw j i).1 z = (v i j z : PadicAlgCl ℓ)) :
    IsDefinedOver (integersToPadicAlgCl.{u} ℓ E) q₁ q₂
      (finiteFreeTransition h (adicCondensedBasis ℓ ε) (adicCondensedBasis ℓ ε)).hom := by
  rw [adicCondensedTransition_hom ℓ ε h]
  exact isDefinedOver_of_finFreeEntry _ _ q₁ q₂ _ fun i j ↦
    ⟨continuousMapCoefficientSectionRingHom (pullback p p) (integers ℓ E.1) (v i j),
      adicCondensedFreeMap_integral_entry ℓ E _ i j (v i j) (hv i j)⟩

omit [WeaklyEtale p] [Surjective p] [QuasiCompact p] in
set_option maxHeartbeats 400000 in
/-- The inverse of the transition of the adic basis over a pullback square is the
transition over the flipped square. Both sides expand to the same composite, up to the proof
of commutativity inside `upperStarCongr`; that proof is rewritten first, so that the two
sides become syntactically equal. -/
private theorem finiteFreeTransition_inv_eq_flip (q₁ q₂ : pullback p p ⟶ W)
    (h : IsPullback q₁ q₂ p p) :
    (finiteFreeTransition h (adicCondensedBasis ℓ ε) (adicCondensedBasis ℓ ε)).inv =
      (finiteFreeTransition h.flip (adicCondensedBasis ℓ ε) (adicCondensedBasis ℓ ε)).hom := by
  rw [finiteFreeTransition_inv_eq, finiteFreeTransition_hom_eq,
    show (h.flip.flip.toCommSq.w.symm : q₂ ≫ p = q₁ ≫ p) = h.flip.toCommSq.w from rfl]

omit [WeaklyEtale p] [Surjective p] [QuasiCompact p] in
include hs hs' in
set_option maxHeartbeats 400000 in
/-- The transition of the adic basis over the overlap and its inverse are defined over
the integers when the transition matrices in both orders have integral entries. -/
private theorem isDefinedOver_adicCondensedBasis :
    IsDefinedOver (integersToPadicAlgCl.{u} ℓ E) (pullback.fst p p) (pullback.snd p p)
        (finiteFreeTransition (IsPullback.of_hasPullback p p) (adicCondensedBasis ℓ ε)
          (adicCondensedBasis ℓ ε)).hom ∧
      IsDefinedOver (integersToPadicAlgCl.{u} ℓ E) (pullback.snd p p) (pullback.fst p p)
        (finiteFreeTransition (IsPullback.of_hasPullback p p) (adicCondensedBasis ℓ ε)
          (adicCondensedBasis ℓ ε)).inv := by
  refine ⟨isDefinedOver_adicCondensedTransition ℓ E p ε _ _ (IsPullback.of_hasPullback p p)
    pullback.condition s hs, ?_⟩
  rw [finiteFreeTransition_inv_eq_flip ℓ p ε _ _ (IsPullback.of_hasPullback p p)]
  exact isDefinedOver_adicCondensedTransition ℓ E p ε _ _ (IsPullback.of_hasPullback p p).flip
    pullback.condition.symm s' hs'

omit [WeaklyEtale p] [Surjective p] [QuasiCompact p] in
set_option maxHeartbeats 400000 in
private theorem finiteFreeTransitionOnOverlap_adicCondensedBasis :
    finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) (adicCondensedBasis ℓ ε)
        (adicCondensedBasis ℓ ε) =
      adicCondensedFreeMap ℓ (transitionHom ε (pullback.fst p p) (pullback.snd p p)
        pullback.condition) := by
  rw [finiteFreeTransitionOnOverlap, adicCondensedTransition_hom ℓ ε (IsPullback.of_hasPullback p p)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

-- The lattice descent of `CondensedLatticeDescent` and the transition comparison of
-- `SpecifiedFreeLatticeTransition` are stated with the Mathlib smallness instance for
-- `Profinite`; using it here keeps their statements syntactically equal to the goals.
attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall in
set_option maxHeartbeats 400000 in
/-- If the transitions of the adic basis over the overlap are defined over the integers,
the integral lattices spanned by the adic basis descend along the single cover. -/
private theorem hasSpecifiedFreeLattice_adicCondensedBasis
    (hdef : IsDefinedOver (integersToPadicAlgCl.{u} ℓ E) (pullback.fst p p) (pullback.snd p p)
        (finiteFreeTransition (IsPullback.of_hasPullback p p) (adicCondensedBasis ℓ ε)
          (adicCondensedBasis ℓ ε)).hom ∧
      IsDefinedOver (integersToPadicAlgCl.{u} ℓ E) (pullback.snd p p) (pullback.fst p p)
        (finiteFreeTransition (IsPullback.of_hasPullback p p) (adicCondensedBasis ℓ ε)
          (adicCondensedBasis ℓ ε)).inv) :
    HasSpecifiedFreeLattice (integersToPadicAlgCl.{u} ℓ E)
      ((adicSheafEquivCondensedMod ℓ Y).functor.obj F) (singleCover p)
      (fun _ ↦ adicCondensedBasis ℓ ε) := by
  have : Finite (singleCover p).I₀ := inferInstanceAs (Finite PUnit)
  exact hasSpecifiedFreeLattice_of_isDefinedOver (integersToPadicAlgCl.{u} ℓ E)
    ((adicSheafEquivCondensedMod ℓ Y).functor.obj F) (singleCover p)
    (fun _ ↦ adicCondensedBasis ℓ ε) (fun _ _ ↦ IsPullback.of_hasPullback p p)
    (fun _ ↦ mono_extendRestrict_unit_finiteFree (integersToPadicAlgCl.{u} ℓ E) W n)
    (fun _ _ ↦ hdef)

omit [WeaklyEtale p] [Surjective p] [QuasiCompact p] in
attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall in
set_option maxHeartbeats 400000 in
/-- A basis over `W` of an integral lattice whose scalar extension is the adic basis has a
transition over the overlap that extends to the transition of the adic basis. -/
private theorem extendScalars_transition_of_basis
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))
    (incl : M ⟶ (Mod.comap (coefficientMap (integersToPadicAlgCl.{u} ℓ E) Y)).obj
      ((adicSheafEquivCondensedMod ℓ Y).functor.obj F))
    (b₀ : Mod.finiteFree (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.1) W) n ≅
      (CondensedRing.upperStar (Profinite.padicIntegersRingObj.{u} ℓ E.1) p).obj M)
    (hb₀ : b₀.hom ≫ (CondensedRing.upperStar (Profinite.padicIntegersRingObj.{u} ℓ E.1) p).map incl =
      finiteFreeLatticeUpperStar (integersToPadicAlgCl.{u} ℓ E) (adicCondensedBasis ℓ ε)) :
    (Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) (pullback p p))).map
        (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b₀ b₀) ≫
        (extendScalarsFiniteFreeIso (integersToPadicAlgCl ℓ E) (pullback p p) n).hom =
      (extendScalarsFiniteFreeIso (integersToPadicAlgCl ℓ E) (pullback p p) n).hom ≫
        finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) (adicCondensedBasis ℓ ε)
          (adicCondensedBasis ℓ ε) :=
  extendScalars_map_finiteFreeTransitionOnOverlap (integersToPadicAlgCl.{u} ℓ E)
    (IsPullback.of_hasPullback p p) _ _ b₀ b₀ incl hb₀ hb₀

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall in
set_option maxHeartbeats 400000 in
/-- Gluing the lattice of the adic basis on the single cover: the descended lattice is a
locally free integral model with a basis on `W` whose transition extends to the transition
of the adic basis. -/
private theorem exists_integralModel_of_hasSpecifiedFreeLattice
    (hL : HasSpecifiedFreeLattice (integersToPadicAlgCl.{u} ℓ E)
      ((adicSheafEquivCondensedMod ℓ Y).functor.obj F) (singleCover p)
      (fun _ ↦ adicCondensedBasis ℓ ε)) :
    ∃ (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))
      (b : Mod.finiteFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) W) n ≅
        (CondensedRing.upperStar (Profinite.padicIntegersRingObj ℓ E.1) p).obj M),
      IsLocallyFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y) M ∧
      Nonempty ((Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) Y)).obj M ≅
        (adicSheafEquivCondensedMod ℓ Y).functor.obj F) ∧
      (Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) (pullback p p))).map
          (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b) ≫
          (extendScalarsFiniteFreeIso (integersToPadicAlgCl ℓ E) (pullback p p) n).hom =
        (extendScalarsFiniteFreeIso (integersToPadicAlgCl ℓ E) (pullback p p) n).hom ≫
          finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) (adicCondensedBasis ℓ ε)
            (adicCondensedBasis ℓ ε) := by
  obtain ⟨M, incl, _, hincl, b, hb⟩ := hL
  -- The member of the single cover is `p` only up to unfolding; the kernel compares
  -- `(upperStar Λ ((singleCover p).f _)).obj M` with `(upperStar Λ p).obj M` by unfolding the
  -- functor, so the basis is transported by substitution instead.
  -- `W` and `p` are given explicitly: elaborating `rfl` first would otherwise solve them as
  -- the member of the cover.
  obtain ⟨b₀, hb₀⟩ := exists_basis_of_heq ℓ E (S := Y) (W := W) (p := p)
    (A := (singleCover p).X PUnit.unit) (B := (singleCover p).f PUnit.unit) rfl HEq.rfl (n := n)
    ε HEq.rfl (b PUnit.unit) (hb PUnit.unit)
  exact ⟨M, b₀,
    isLocallyFree_of_isFree_upperStar (singleCover p) fun j ↦ ⟨n, ⟨(b j).symm⟩⟩,
    ⟨asIso (((Mod.extendRestrictAdjunction
      (coefficientMap (integersToPadicAlgCl.{u} ℓ E) Y)).homEquiv _ _).symm incl)⟩,
    extendScalars_transition_of_basis ℓ E p ε M incl b₀ hb₀⟩

include hs hs' in
set_option maxHeartbeats 400000 in
/-- The transition of a trivialization with specified integral entries and inverse
entries gives a locally free integral model with those entries. -/
theorem exists_integralModel_of_integralTransitions :
    ∃ (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))
      (b : Mod.finiteFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) W) n ≅
        (CondensedRing.upperStar (Profinite.padicIntegersRingObj ℓ E.1) p).obj M),
      IsLocallyFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y) M ∧
      Nonempty ((Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) Y)).obj M ≅
        (adicSheafEquivCondensedMod ℓ Y).functor.obj F) ∧
      ∀ i j, Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b)
          j i = Mod.regularEndRingHom
        (continuousMapCoefficientSectionRingHom (pullback p p) (integers ℓ E.1) (s i j)) := by
  let a := integersToPadicAlgCl.{u} ℓ E
  obtain ⟨M, b₀, hM, hiso, h⟩ := exists_integralModel_of_hasSpecifiedFreeLattice ℓ E p ε
    (hasSpecifiedFreeLattice_adicCondensedBasis ℓ E p ε
      (isDefinedOver_adicCondensedBasis ℓ E p ε s s' hs hs'))
  refine ⟨M, b₀, hM, hiso, fun i j ↦ ?_⟩
  apply finFreeEntry_of_extendScalars a h
  rw [finiteFreeTransitionOnOverlap_adicCondensedBasis ℓ p ε]
  exact adicCondensedFreeMap_integral_entry ℓ E _ i j (s i j) (hs i j)

end SingleCover

section Monodromy

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω]

section Loop

variable (U : Scheme.UniversalCovers Y Ω) (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y) {n : ℕ}
  (R : Aut (fiber t) →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
  (hR : ∀ i j, Continuous fun g ↦ R g i j) {H : AdicSheaf ℓ Y}
  (ε : (U.proj t)^*ᵃ[ℓ].obj H ≅ ⨁ fun _ : Fin n ↦ unit ℓ (U.cover t))
  (hε : transitionMatrix ε (pullback.fst (U.proj t) (U.proj t))
    (pullback.snd (U.proj t) (U.proj t)) pullback.condition =
      Scheme.UniversalCovers.loopMatrix (U := U) t R hR)

/-- The loop entries of a continuous family of integral matrices: the `(i, j)` function on the
overlap of the universal cover sends a point `z` to the `(j, i)` entry of the matrix of the
loop `U.loop t z`. It is continuous because the loop map is. -/
def loopEntries (A : Aut (fiber t) → Matrix (Fin n) (Fin n) (integers ℓ E.1))
    (hC : ∀ i j, Continuous fun σ ↦ A σ i j) :
    Fin n → Fin n → C((pullback (U.proj t) (U.proj t) : Scheme.{u}), integers ℓ E.1) :=
  fun i j ↦ ⟨fun z ↦ A (U.loop t z) j i, (hC j i).comp (U.continuous_loop t)⟩

/-- The entries of integral matrices along the loop of the overlap are continuous integral
functions. -/
private theorem exists_loopEntries (A : Aut (fiber t) → Matrix (Fin n) (Fin n) (integers ℓ E.1))
    (hC : ∀ i j, Continuous fun σ ↦ A σ i j) :
    ∃ s : Fin n → Fin n → C((pullback (U.proj t) (U.proj t) : Scheme.{u}), integers ℓ E.1),
      ∀ i j z, s i j z = A (U.loop t z) j i :=
  ⟨loopEntries ℓ E U t A hC, fun _ _ _ ↦ rfl⟩

include hε in
set_option maxHeartbeats 400000 in
/-- At a point of the overlap, the transition matrix of a loop-cocycle trivialization is
the matrix of the loop. -/
private theorem transitionMatrix_fst_snd_apply (i j : Fin n)
    (z : (pullback (U.proj t) (U.proj t) : Scheme.{u})) :
    (transitionMatrix ε (pullback.fst (U.proj t) (U.proj t))
      (pullback.snd (U.proj t) (U.proj t)) pullback.condition i j).1 z = R (U.loop t z) i j := by
  rw [hε, Scheme.UniversalCovers.loopMatrix_apply]

include hε in
set_option maxHeartbeats 400000 in
/-- At a point of the overlap, the transition matrix in the other order is the matrix of
the inverse loop: it is the inverse of the transition matrix. -/
private theorem transitionMatrix_snd_fst_apply (i j : Fin n)
    (z : (pullback (U.proj t) (U.proj t) : Scheme.{u})) :
    (transitionMatrix ε (pullback.snd (U.proj t) (U.proj t))
      (pullback.fst (U.proj t) (U.proj t)) pullback.condition.symm i j).1 z =
      R (U.loop t z)⁻¹ i j := by
  let ev := PadicAlgCl.locallyFiniteFunctionsEval (l := ℓ) z
  have h₁ : (transitionMatrix ε (pullback.fst (U.proj t) (U.proj t))
      (pullback.snd (U.proj t) (U.proj t)) pullback.condition).map ev = R (U.loop t z) :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, PadicAlgCl.locallyFiniteFunctionsEval_apply]
      exact transitionMatrix_fst_snd_apply ℓ U t R hR ε hε i j z
  obtain ⟨V, hV⟩ : ∃ V, V = (transitionMatrix ε (pullback.snd (U.proj t) (U.proj t))
      (pullback.fst (U.proj t) (U.proj t)) pullback.condition.symm).map ev := ⟨_, rfl⟩
  have h₂ : V * R (U.loop t z) = 1 := by
    have hm := congrArg (fun M ↦ Matrix.map M ev) (transitionMatrix_snd_fst_mul (f := U.proj t) ε)
    rw [Matrix.map_mul, h₁, Matrix.map_one _ (map_zero _) (map_one _)] at hm
    rw [hV]
    exact hm
  have hinv : R (U.loop t z) * R (U.loop t z)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have he : V = R (U.loop t z)⁻¹ := by
    calc
      V = V * (R (U.loop t z) * R (U.loop t z)⁻¹) := by rw [hinv, _root_.mul_one]
      _ = R (U.loop t z)⁻¹ := by rw [← _root_.mul_assoc, h₂, _root_.one_mul]
  have hij := congrFun (congrFun (hV.symm.trans he) i) j
  rw [Matrix.map_apply, PadicAlgCl.locallyFiniteFunctionsEval_apply] at hij
  exact hij

include hε in
set_option maxHeartbeats 400000 in
/-- The transition matrix of a loop-cocycle trivialization has the entries of the integral
matrices of the loops. -/
private theorem transitionMatrix_fst_snd_eq_loopEntries
    (A : Aut (fiber t) → Matrix (Fin n) (Fin n) (integers ℓ E.1))
    (hRA : ∀ σ, R σ = (A σ).map (IntegralMatrices.integersMap ℓ E.1))
    (s : Fin n → Fin n → C((pullback (U.proj t) (U.proj t) : Scheme.{u}), integers ℓ E.1))
    (hs : ∀ i j z, s i j z = A (U.loop t z) j i) (i j : Fin n)
    (z : (pullback (U.proj t) (U.proj t) : Scheme.{u})) :
    (transitionMatrix ε (pullback.fst (U.proj t) (U.proj t))
        (pullback.snd (U.proj t) (U.proj t)) pullback.condition j i).1 z =
      (s i j z : PadicAlgCl ℓ) := by
  rw [transitionMatrix_fst_snd_apply ℓ U t R hR ε hε, hs, hRA, Matrix.map_apply]
  rfl

include hε in
set_option maxHeartbeats 400000 in
/-- The transition matrix in the other order has the entries of the integral matrices of the
inverse loops. -/
private theorem transitionMatrix_snd_fst_eq_loopEntries
    (A : Aut (fiber t) → Matrix (Fin n) (Fin n) (integers ℓ E.1))
    (hRA : ∀ σ, R σ = (A σ).map (IntegralMatrices.integersMap ℓ E.1))
    (s' : Fin n → Fin n → C((pullback (U.proj t) (U.proj t) : Scheme.{u}), integers ℓ E.1))
    (hs' : ∀ i j z, s' i j z = A (U.loop t z)⁻¹ j i) (i j : Fin n)
    (z : (pullback (U.proj t) (U.proj t) : Scheme.{u})) :
    (transitionMatrix ε (pullback.snd (U.proj t) (U.proj t))
        (pullback.fst (U.proj t) (U.proj t)) pullback.condition.symm j i).1 z =
      (s' i j z : PadicAlgCl ℓ) := by
  rw [transitionMatrix_snd_fst_apply ℓ U t R hR ε hε, hs', hRA, Matrix.map_apply]
  rfl

include hR in
/-- Continuity of the integral entries for the subspace topology of `𝒪_E ⊆ E ⊆ ℚ̄_ℓ`, the
topology of the continuous functions on the overlap. -/
private theorem continuous_integralEntry
    (A : Aut (fiber t) → Matrix (Fin n) (Fin n) (integers ℓ E.1))
    (hRA : ∀ σ, R σ = (A σ).map (IntegralMatrices.integersMap ℓ E.1)) (i j : Fin n) :
    Continuous fun σ ↦ A σ i j := by
  have hQ : Continuous fun σ ↦ IntegralMatrices.integersMap ℓ E.1 (A σ i j) :=
    (hR i j).congr fun σ ↦ by rw [hRA, Matrix.map_apply]
  exact continuous_induced_rng.2 (continuous_induced_rng.2 hQ)

end Loop

/-- An isomorphism of lisse sheaves carries an identification of the scalar extension of an
integral model with the first sheaf to one with the second. -/
private theorem extendScalars_iso_of_iso
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))
    {H G : LisseSheaf ℓ Y} (eHG : H ≅ G)
    (eH : (Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) Y)).obj M ≅
      (adicSheafEquivCondensedMod ℓ Y).functor.obj H.obj) :
    Nonempty ((Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) Y)).obj M ≅
      (adicSheafEquivCondensedMod ℓ Y).functor.obj G.obj) :=
  -- The identifications `H.obj = ι.obj H` and `ι.obj G = G.obj` are stated explicitly, so
  -- that the types of the composed isomorphisms agree syntactically.
  ⟨eH ≪≫ (adicSheafEquivCondensedMod ℓ Y).functor.mapIso
    (eqToIso (rfl : H.obj = (ObjectProperty.ι _).obj H) ≪≫ (ObjectProperty.ι _).mapIso eHG ≪≫
      eqToIso (rfl : (ObjectProperty.ι _).obj G = G.obj))⟩

variable [IsLocallyNoetherian Y] [CompactSpace Y] [IsRegular Y] [ConnectedSpace Y]
  (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y) (F : LisseSheaf ℓ Y) {n : ℕ}
  (b : Module.Basis (Fin n) (PadicAlgCl ℓ) (LisseMonodromy.StalkSpace t F))
  (A : Aut (fiber t) → Matrix (Fin n) (Fin n) (integers ℓ E.1))
  (hA : ∀ σ, LinearMap.toMatrix b b ((universalLisseMonodromy ℓ Y Ω).rep t F σ) =
    (A σ).map (IntegralMatrices.integersMap ℓ E.1))

include hA in
/-- The prescribed integral matrices form a homomorphism into the matrices over `ℚ̄_ℓ`. -/
private theorem exists_monoidHom_of_prescribedMatrices :
    ∃ R : Aut (fiber t) →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ),
      ∀ σ, R σ = (A σ).map (IntegralMatrices.integersMap ℓ E.1) :=
  ⟨(IntegralMatrices.integersMap ℓ E.1).mapMatrix.toMonoidHom.comp
      (IntegralMatrices.monoidHomOfPrescribedMatrices ℓ
        ((universalLisseMonodromy ℓ Y Ω).rep t F) b E.1 A hA), fun _ ↦ rfl⟩

set_option maxHeartbeats 400000 in
/-- The entries of the monodromy matrices in the basis `b` are continuous functions on
`π₁(Y, t)`. -/
private theorem continuous_monodromyEntry
    (R : Aut (fiber t) →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
    (hbR : ∀ σ, LinearMap.toMatrix b b ((universalLisseMonodromy ℓ Y Ω).rep t F σ) = R σ)
    (i j : Fin n) : Continuous fun σ ↦ R σ i j := by
  have hρ : Continuous fun σ ↦
      b.coord i ((universalLisseMonodromy ℓ Y Ω).rep t F σ (b j)) :=
    (Scheme.universalCovers Y Ω).lisseMonodromy_continuous_rep
      (fun y H ↦ IsAdicLisseSheaf.exists_iso_upperStar_universalCover _ y H.property) t F
      (b.coord i) (b j)
  exact hρ.congr fun σ ↦ by rw [← hbR, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

include hA in
set_option maxHeartbeats 1000000 in
/-- Realize the integral lattice for a prescribed monodromy basis. The local basis over
the universal cover has the loop transition of the specified integral matrices. -/
theorem exists_integralModel_of_monodromyMatrices :
    ∃ (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))
      (b₀ : Mod.finiteFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1)
          ((Scheme.universalCovers Y Ω).cover t)) n ≅
        (CondensedRing.upperStar (Profinite.padicIntegersRingObj ℓ E.1)
          ((Scheme.universalCovers Y Ω).proj t)).obj M),
      IsLocallyFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y) M ∧
      Nonempty ((Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) Y)).obj M ≅
        (adicSheafEquivCondensedMod ℓ Y).functor.obj F.obj) ∧
      ∃ s : Fin n → Fin n → C((pullback ((Scheme.universalCovers Y Ω).proj t)
          ((Scheme.universalCovers Y Ω).proj t) : Scheme.{u}), integers ℓ E.1),
        (∀ i j z, s i j z = A ((Scheme.universalCovers Y Ω).loop t z) j i) ∧
        ∀ i j, Mod.finFreeEntry
          (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback
            ((Scheme.universalCovers Y Ω).proj t) ((Scheme.universalCovers Y Ω).proj t)) b₀ b₀)
          j i = Mod.regularEndRingHom (continuousMapCoefficientSectionRingHom _ (integers ℓ E.1)
            (s i j)) := by
  have : WeaklyEtale ((Scheme.universalCovers Y Ω).proj t) :=
    (Scheme.universalCovers Y Ω).weaklyEtale_proj t
  have : QuasiCompact ((Scheme.universalCovers Y Ω).proj t) :=
    (Scheme.universalCovers Y Ω).quasiCompact_proj t
  have : Surjective ((Scheme.universalCovers Y Ω).proj t) :=
    ⟨(Scheme.universalCovers Y Ω).surjective_proj t⟩
  obtain ⟨R, hRA⟩ := exists_monoidHom_of_prescribedMatrices ℓ E t F b A hA
  have hbR (σ : Aut (fiber t)) :
      LinearMap.toMatrix b b ((universalLisseMonodromy ℓ Y Ω).rep t F σ) = R σ :=
    (hA σ).trans (hRA σ).symm
  have hR := continuous_monodromyEntry ℓ t F b R hbR
  obtain ⟨H, ⟨eHF⟩, ε, hε⟩ := exists_trivialization_of_monodromyMatrices ℓ Y Ω t F b R hR hbR
  have hC := continuous_integralEntry ℓ E t R hR A hRA
  obtain ⟨s, hs_def⟩ := exists_loopEntries ℓ E (Scheme.universalCovers Y Ω) t A hC
  obtain ⟨s', hs'_def⟩ := exists_loopEntries ℓ E (Scheme.universalCovers Y Ω) t
    (fun σ ↦ A σ⁻¹) fun i j ↦ (hC i j).comp continuous_inv
  have h₁ := transitionMatrix_fst_snd_eq_loopEntries ℓ E (Scheme.universalCovers Y Ω) t R hR ε
    hε A hRA s hs_def
  have h₂ := transitionMatrix_snd_fst_eq_loopEntries ℓ E (Scheme.universalCovers Y Ω) t R hR ε
    hε A hRA s' hs'_def
  obtain ⟨M, b₀, hM, ⟨eH⟩, h⟩ :=
    exists_integralModel_of_integralTransitions ℓ E ((Scheme.universalCovers Y Ω).proj t) ε s s'
      h₁ h₂
  exact ⟨M, b₀, hM, extendScalars_iso_of_iso ℓ E M eHF eH, s, hs_def, h⟩

end Monodromy

end Langlands.Henniart.Laumon
