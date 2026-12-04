import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelSections
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseCover.Transition
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LisseLatticeTransition

/-!
# Transition matrices in adic and condensed models
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

section FiniteFree

set_option quotPrecheck false

-- Use the same sheafification instances as the pullback comparisons.
attribute [-instance] SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules
  SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules

local notation "A" => Profinite.padicAlgClRingObj ℓ
local notation "Q" Z => padicAlgClRingObj Z ℓ
local notation "C" Z => (adicSheafEquivCondensedMod ℓ Z).functor

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The condensed comparison sends a finite direct sum of adic unit sheaves to the
finite free module of the same rank. -/
noncomputable abbrev adicCondensedFiniteFreeIso (X : Scheme.{u}) (n : ℕ) :
    (C X).obj (⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ X) ≅ Mod.finiteFree (Q X) n :=
  Mod.finiteFreeIsoMap (C X) (adicSheafEquivCondensedModUnitIso ℓ X) n

variable {W P : Scheme.{u}}

local notation "U" g => CondensedRing.upperStar A g
local notation "c" g => adicUpperStarCompCondensedModIso ℓ g

set_option maxHeartbeats 2500000 in
private lemma adicCondensedFiniteFreeIso_pull (a : P ⟶ W) (n : ℕ) :
    (adicCondensedFiniteFreeIso ℓ P n).inv ≫
        (C P).map (AdicSheaf.freeUpperStarIso ℓ (Fin n) a).inv ≫
        (c a).hom.app (⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W) =
      (upperStarFiniteFreeIso A a n).inv ≫ (U a).map (adicCondensedFiniteFreeIso ℓ W n).inv := by
  refine biproduct.hom_ext' _ _ fun i ↦ ?_
  have hi : biproduct.ι (fun _ : Fin n ↦ AdicSheaf.unit ℓ P) i ≫
      (AdicSheaf.freeUpperStarIso ℓ (Fin n) a).inv =
      (adicUpperStarUnitIso ℓ a).inv ≫
        (adicUpperStar ℓ a).map (biproduct.ι (fun _ : Fin n ↦ AdicSheaf.unit ℓ W) i) := by
    exact Mod.ι_comp_finiteFreeIsoMap_inv (adicUpperStar ℓ a) (adicUpperStarUnitIso ℓ a) n i
  have hc := (c a).hom.naturality (biproduct.ι (fun _ : Fin n ↦ AdicSheaf.unit ℓ W) i)
  simp only [Functor.comp_map] at hc
  have hu := adicSheafEquivCondensedModTensorUnitIso_inv_comp_map_adicUpperStarUnitIso_inv
    (l := ℓ) a
  simp only [adicSheafEquivCondensedModTensorUnitIso_eq] at hu
  let _ : (U a).Monoidal := CondensedRing.monoidal_upperStar A a
  have hI : upperStarObjRegularIso A a = (Functor.Monoidal.εIso (U a)).symm := by
    apply Iso.ext
    rw [Iso.symm_hom]
    exact upperStarObjRegularIso_hom_eq A a
  have hinv := congrArg Iso.inv hI
  simp only [Iso.symm_inv] at hinv
  have hu' :
      (adicSheafEquivCondensedModUnitIso ℓ P).inv ≫
          (C P).map (adicUpperStarUnitIso ℓ a).inv ≫ (c a).hom.app (AdicSheaf.unit ℓ W) =
        (upperStarObjRegularIso A a).inv ≫ (U a).map (adicSheafEquivCondensedModUnitIso ℓ W).inv :=
    hu.trans (congrArg (fun t ↦ t ≫ (U a).map (adicSheafEquivCondensedModUnitIso ℓ W).inv)
      hinv.symm)
  simp only [adicCondensedFiniteFreeIso, upperStarFiniteFreeIso,
    Mod.ι_comp_finiteFreeIsoMap_inv_assoc]
  rw [← Functor.map_comp_assoc, hi, Functor.map_comp_assoc, hc, reassoc_of% hu']
  simp only [← Functor.map_comp, Mod.ι_comp_finiteFreeIsoMap_inv]

variable {L : AdicSheaf ℓ X} {g : W ⟶ X} {n : ℕ}

/-- The basis of the condensed pullback obtained from an adic trivialization. -/
noncomputable def adicCondensedBasis
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W) :
    Mod.finiteFree (Q W) n ≅ (U g).obj ((C X).obj L) :=
  (adicCondensedFiniteFreeIso ℓ W n).symm ≪≫ (C W).mapIso ε.symm ≪≫ (c g).app L

set_option maxHeartbeats 3500000 in
private lemma adicCondensedBasis_trivPull_inv
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W)
    (a : P ⟶ W) :
    (adicCondensedFiniteFreeIso ℓ P n).inv ≫
        (C P).map (AdicSheaf.trivPull g ε a).inv ≫ (c (a ≫ g)).hom.app L =
      (upperStarFiniteFreeIso A a n).inv ≫
        (U a).map (adicCondensedBasis ℓ ε).hom ≫ (upperStarComp A a g).inv.app ((C X).obj L) := by
  have h := (c a).hom.naturality ε.inv
  simp only [Functor.comp_map] at h
  simp only [AdicSheaf.trivPull, Iso.trans_inv, adicCondensedBasis, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_inv, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [map_adicUpperStarComp_inv_app_comp_adicUpperStarCompCondensedModIso_hom_app,
    reassoc_of% h, reassoc_of% (adicCondensedFiniteFreeIso_pull ℓ a)]

set_option maxHeartbeats 3500000 in
private lemma adicCondensedBasis_trivPull_hom
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W)
    (a : P ⟶ W) :
    (c (a ≫ g)).inv.app L ≫ (C P).map (AdicSheaf.trivPull g ε a).hom ≫
        (adicCondensedFiniteFreeIso ℓ P n).hom =
      (upperStarComp A a g).hom.app ((C X).obj L) ≫
        (U a).map (adicCondensedBasis ℓ ε).inv ≫ (upperStarFiniteFreeIso A a n).hom := by
  have h :
      (adicCondensedFiniteFreeIso ℓ P n).symm ≪≫ (C P).mapIso (AdicSheaf.trivPull g ε a).symm ≪≫
        (c (a ≫ g)).app L =
      (upperStarFiniteFreeIso A a n).symm ≪≫ (U a).mapIso (adicCondensedBasis ℓ ε) ≪≫
        ((upperStarComp A a g).app ((C X).obj L)).symm :=
    Iso.ext (adicCondensedBasis_trivPull_inv ℓ ε a)
  simpa only [Iso.trans_inv, Iso.symm_inv, Iso.app_inv, Iso.app_hom, Functor.mapIso_inv,
    Category.assoc] using congrArg Iso.inv h

set_option maxHeartbeats 4000000 in
/-- The adic transition morphism on `P`, transported by `adicCondensedFiniteFreeIso`, is the
change of basis between the two pullbacks of `adicCondensedBasis` along `a` and `b`, written
with the composition and congruence isomorphisms of condensed pullback. -/
theorem adicCondensedBasis_transition
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W)
    (a b : P ⟶ W) (hab : a ≫ g = b ≫ g) :
    (adicCondensedFiniteFreeIso ℓ P n).inv ≫
        (C P).map (AdicSheaf.transitionHom ε a b hab) ≫ (adicCondensedFiniteFreeIso ℓ P n).hom =
      (upperStarFiniteFreeIso A a n).inv ≫ (U a).map (adicCondensedBasis ℓ ε).hom ≫
        (upperStarComp A a g).inv.app ((C X).obj L) ≫
        (upperStarCongr A hab).hom.app ((C X).obj L) ≫
        (upperStarComp A b g).hom.app ((C X).obj L) ≫
        (U b).map (adicCondensedBasis ℓ ε).inv ≫ (upperStarFiniteFreeIso A b n).hom := by
  have hc :
      (C P).map ((adicUpperStarCongr ℓ hab).hom.app L) ≫ (c (b ≫ g)).hom.app L =
        (c (a ≫ g)).hom.app L ≫ (upperStarCongr A hab).hom.app ((C X).obj L) := by
    rw [upperStarCongr_hom_app_eq_eqToHom]
    exact map_adicUpperStarCongr_hom_app_comp_adicUpperStarCompCondensedModIso_hom_app hab L
  rw [AdicSheaf.transitionHom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← adicCondensedBasis_trivPull_hom ℓ ε b,
    ← reassoc_of% (adicCondensedBasis_trivPull_inv ℓ ε a), ← reassoc_of% hc,
    Iso.hom_inv_id_app_assoc]

/-- Transport a morphism between two adic free unit sums to the corresponding
morphism of finite free condensed modules. -/
noncomputable abbrev adicCondensedFreeMap
    (ψ : (⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ P) ⟶ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ P) :
    Mod.finiteFree (Q P) n ⟶ Mod.finiteFree (Q P) n :=
  (adicCondensedFiniteFreeIso ℓ P n).inv ≫ (C P).map ψ ≫ (adicCondensedFiniteFreeIso ℓ P n).hom

set_option maxHeartbeats 600000 in
/-- The entries of a transported free morphism are the transported endomorphisms
of each unit summand. -/
theorem adicCondensedFreeMap_entry
    (ψ : (⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ P) ⟶ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ P)
    (i j : Fin n) :
    (Mod.finFreeEntry (adicCondensedFreeMap ℓ ψ) j i).asHom =
      (adicSheafEquivCondensedModUnitIso ℓ P).inv ≫
        (C P).map (biproduct.ι (fun _ : Fin n ↦ AdicSheaf.unit ℓ P) i ≫
          ψ ≫ biproduct.π (fun _ : Fin n ↦ AdicSheaf.unit ℓ P) j) ≫
        (adicSheafEquivCondensedModUnitIso ℓ P).hom := by
  simp only [adicCondensedFreeMap, Mod.finFreeEntry, adicCondensedFiniteFreeIso, Category.assoc,
    Mod.ι_comp_finiteFreeIsoMap_inv_assoc, Mod.finiteFreeIsoMap_hom_comp_π]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc]

-- The two steps below state the commutativity proof exactly as `finiteFreeTransition_hom_eq`
-- produces it, so that the kernel never compares two different proofs under `upperStarCongr`.
set_option maxHeartbeats 400000 in
private lemma finiteFreeTransition_adicCondensedBasis_hom
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W)
    {a b : P ⟶ W} (hP : IsPullback a b g g) :
    (finiteFreeTransition hP (adicCondensedBasis ℓ ε) (adicCondensedBasis ℓ ε)).hom =
      (upperStarFiniteFreeIso A a n).hom ≫
        ((upperStarFiniteFreeIso A a n).inv ≫ (U a).map (adicCondensedBasis ℓ ε).hom ≫
          (upperStarComp A a g).inv.app ((C X).obj L) ≫
          (upperStarCongr A hP.flip.toCommSq.w.symm).hom.app ((C X).obj L) ≫
          (upperStarComp A b g).hom.app ((C X).obj L) ≫
          (U b).map (adicCondensedBasis ℓ ε).inv ≫ (upperStarFiniteFreeIso A b n).hom) ≫
        (upperStarFiniteFreeIso A b n).inv :=
  finiteFreeTransition_hom_eq A _ _ hP

set_option maxHeartbeats 400000 in
private lemma adicCondensedBasis_transition_pullback
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W)
    {a b : P ⟶ W} (hP : IsPullback a b g g) :
    (upperStarFiniteFreeIso A a n).inv ≫ (U a).map (adicCondensedBasis ℓ ε).hom ≫
          (upperStarComp A a g).inv.app ((C X).obj L) ≫
          (upperStarCongr A hP.flip.toCommSq.w.symm).hom.app ((C X).obj L) ≫
          (upperStarComp A b g).hom.app ((C X).obj L) ≫
          (U b).map (adicCondensedBasis ℓ ε).inv ≫ (upperStarFiniteFreeIso A b n).hom =
      adicCondensedFreeMap ℓ (AdicSheaf.transitionHom ε a b hP.flip.toCommSq.w.symm) :=
  (adicCondensedBasis_transition ℓ ε a b hP.flip.toCommSq.w.symm).symm

set_option maxHeartbeats 400000 in
private lemma transitionHom_isPullback_w
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W)
    {a b : P ⟶ W} (hP : IsPullback a b g g) :
    AdicSheaf.transitionHom ε a b hP.w = AdicSheaf.transitionHom ε a b hP.flip.toCommSq.w.symm :=
  rfl

set_option maxHeartbeats 800000 in
/-- On a fibre product `P` of `g` with itself, the transition between the two pullbacks of
`adicCondensedBasis` is the transported adic transition morphism, up to the identifications
of both pullbacks of the finite free module with the finite free module on `P`. -/
theorem adicCondensedTransition_hom
    (ε : (adicUpperStar ℓ g).obj L ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ W)
    {a b : P ⟶ W} (hP : IsPullback a b g g) :
    (finiteFreeTransition hP (adicCondensedBasis ℓ ε) (adicCondensedBasis ℓ ε)).hom =
      (upperStarFiniteFreeIso A a n).hom ≫
        adicCondensedFreeMap ℓ (AdicSheaf.transitionHom ε a b hP.w) ≫
        (upperStarFiniteFreeIso A b n).inv := by
  rw [finiteFreeTransition_adicCondensedBasis_hom ℓ ε hP,
    adicCondensedBasis_transition_pullback ℓ ε hP, transitionHom_isPullback_w ℓ ε hP]

end FiniteFree

end Langlands.AlgebraicGeometry
