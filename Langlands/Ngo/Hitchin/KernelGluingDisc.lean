import Langlands.Ngo.Hitchin.KernelGluingCoordinate
import Langlands.Ngo.FamilyDiscIndexed
import Langlands.Ngo.Hitchin.PicardDiscReduction
import Langlands.GroupScheme.Loop.LatticeBaseChangeProof

/-! # The discs at the marks as loop discs -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped TensorProduct

namespace Langlands.Ngo.Hitchin.KernelGluing

variable {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω] (X : Over (Spec (.of k)))
  [LocallyOfFiniteType X.hom] (t : Spec (.of Ω) ⟶ Spec (.of k)) (x : Over.mk t ⟶ X)
  (A : CommAlgCat.{u} Ω)

/-- The structure of `Ω`-algebra on the residue field at a mark. -/
abbrev markScalars : Algebra Ω (markField X t x) :=
  FamilyDisc.scalars (Over.mk (projection X (Over.mk t))) (markPoint X t x)

/-- A ring equivalence as an isomorphism of spectra. -/
def specIso {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Spec (CommRingCat.of S) ≅ Spec (CommRingCat.of R) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_comp_symm_toRingHom,
      CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.symm_toRingHom_comp_toRingHom,
      CommRingCat.ofHom_id, Spec.map_id]

theorem algebraMap_mark :
    letI := markScalars X t x
    algebraMap Ω (markField X t x) = (residueIso X t x).inv.hom := by
  letI := markScalars X t x
  have h : Spec.map (CommRingCat.ofHom (algebraMap Ω (markField X t x))) =
      Spec.map (residueIso X t x).inv := residueMap_eq_inv X t x
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem includeRight_bijective :
    letI := markScalars X t x
    Function.Bijective
      (Algebra.TensorProduct.includeRight (R := Ω) (A := markField X t x) (B := A)) := by
  letI := markScalars X t x
  have hb : Function.Bijective (algebraMap Ω (markField X t x)) := by
    rw [algebraMap_mark]
    exact (residueIso X t x).symm.commRingCatIsoToRingEquiv.bijective
  let e : markField X t x ⊗[Ω] A ≃ₐ[Ω] A :=
    (Algebra.TensorProduct.congr (AlgEquiv.ofBijective (Algebra.ofId Ω _) hb).symm
      AlgEquiv.refl).trans (Algebra.TensorProduct.lid Ω A)
  have h : ∀ a : A, Algebra.TensorProduct.includeRight a = e.symm a := fun a => by
    rw [AlgEquiv.eq_symm_apply]
    simp [e]
  have he : ⇑(Algebra.TensorProduct.includeRight (R := Ω) (A := markField X t x) (B := A)) =
      ⇑e.symm := funext h
  rw [he]
  exact e.symm.bijective

/-- The coefficients at a mark, identified with the test algebra. -/
def coeffEquiv :
    A ≃+* FamilyDisc.atPoint (Over.mk (projection X (Over.mk t))) (markPoint X t x) A :=
  letI := markScalars X t x
  RingEquiv.ofBijective
    (Algebra.TensorProduct.includeRight (R := Ω) (A := markField X t x) (B := A))
    (includeRight_bijective X t x A)

theorem coeffEquiv_apply (a : A) :
    letI := markScalars X t x
    coeffEquiv X t x A a = Algebra.TensorProduct.includeRight (R := Ω) (A := markField X t x) a :=
  rfl

theorem coeffEquiv_algebraMap (c : Ω) :
    letI := markScalars X t x
    algebraMap (markField X t x) (markField X t x ⊗[Ω] A) ((residueIso X t x).inv.hom c) =
      coeffEquiv X t x A (algebraMap Ω A c) := by
  letI := markScalars X t x
  rw [← algebraMap_mark, coeffEquiv_apply, AlgHom.commutes]
  exact (IsScalarTower.algebraMap_apply Ω (markField X t x) (markField X t x ⊗[Ω] A) c).symm

/-- Power series over the coefficients at a mark and over the test algebra. -/
def discEquiv : PowerSeries A ≃+*
    PowerSeries (FamilyDisc.atPoint (Over.mk (projection X (Over.mk t))) (markPoint X t x) A) :=
  RingEquiv.ofRingHom (PowerSeries.map (coeffEquiv X t x A).toRingHom)
    (PowerSeries.map (coeffEquiv X t x A).symm.toRingHom)
    (by
      rw [← PowerSeries.map_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
      exact RingHom.ext fun a => congrFun PowerSeries.map_id a)
    (by
      rw [← PowerSeries.map_comp, RingEquiv.symm_toRingHom_comp_toRingHom]
      exact RingHom.ext fun a => congrFun PowerSeries.map_id a)

/-- Laurent series over the coefficients at a mark and over the test algebra. -/
def puncturedEquiv : LaurentSeries A ≃+*
    LaurentSeries (FamilyDisc.atPoint (Over.mk (projection X (Over.mk t))) (markPoint X t x) A) :=
  RingEquiv.ofRingHom (Lattice.changeLaurent (coeffEquiv X t x A).toRingHom)
    (Lattice.changeLaurent (coeffEquiv X t x A).symm.toRingHom)
    (RingHom.ext fun a => by
      ext n
      exact (coeffEquiv X t x A).apply_symm_apply (a.coeff n))
    (RingHom.ext fun a => by
      ext n
      exact (coeffEquiv X t x A).symm_apply_apply (a.coeff n))

/-- The disc at a mark of the family over `A` is the loop disc over `A`. -/
def wholeIso : FamilyDisc.whole (Over.mk (projection X (Over.mk t))) (markPoint X t x) A ≅
    (discSpec (k := CommRingCat.of Ω) A).left :=
  specIso (discEquiv X t x A)

theorem wholeIso_hom : (wholeIso X t x A).hom =
    Spec.map (CommRingCat.ofHom (PowerSeries.map (coeffEquiv X t x A).toRingHom)) :=
  rfl

/-- The punctured disc at a mark of the family over `A` is the loop punctured disc over `A`. -/
def puncturedIso :
    FamilyDisc.punctured (Over.mk (projection X (Over.mk t))) (markPoint X t x) A ≅
      (puncturedSpec (k := CommRingCat.of Ω) A).left :=
  specIso (puncturedEquiv X t x A)

theorem puncturedIso_hom : (puncturedIso X t x A).hom =
    Spec.map (CommRingCat.ofHom (Lattice.changeLaurent (coeffEquiv X t x A).toRingHom)) :=
  rfl

theorem puncture_comm :
    (puncture (FamilyDisc.atPoint (Over.mk (projection X (Over.mk t))) (markPoint X t x) A)).left ≫
        (wholeIso X t x A).hom =
      (puncturedIso X t x A).hom ≫ (puncture (k := CommRingCat.of Ω) A).left := by
  rw [wholeIso_hom, puncturedIso_hom, algSpec_map_left, algSpec_map_left, ← Spec.map_comp,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change algebraMap (PowerSeries
      (FamilyDisc.atPoint (Over.mk (projection X (Over.mk t))) (markPoint X t x) A))
      (LaurentSeries
        (FamilyDisc.atPoint (Over.mk (projection X (Over.mk t))) (markPoint X t x) A))
      (PowerSeries.map (coeffEquiv X t x A).toRingHom a) =
    Lattice.changeLaurent (coeffEquiv X t x A).toRingHom
      (algebraMap (PowerSeries A) (LaurentSeries A) a)
  exact (Lattice.changeLaurent_disc _ a).symm

theorem toTest_eq :
    letI := markScalars X t x
    FamilyDisc.toTest (markField X t x) A =
      (wholeIso X t x A).hom ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := A))) := by
  letI := markScalars X t x
  rw [wholeIso_hom, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change PowerSeries.C (Algebra.TensorProduct.includeRight (R := Ω) (A := markField X t x) a) =
    PowerSeries.map (coeffEquiv X t x A).toRingHom (PowerSeries.C a)
  rw [PowerSeries.map_C]
  rfl

theorem structure_eq :
    letI := markScalars X t x
    (discSpec (FamilyDisc.atPoint (Over.mk (projection X (Over.mk t))) (markPoint X t x) A)).hom ≫
        Spec.map (CommRingCat.ofHom (PowerSeries.map (residueIso X t x).inv.hom)) =
      (wholeIso X t x A).hom ≫ (discSpec (k := CommRingCat.of Ω) A).hom := by
  letI := markScalars X t x
  rw [algSpec_obj_hom, algSpec_obj_hom, wholeIso_hom, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change PowerSeries.map (algebraMap (markField X t x) (markField X t x ⊗[Ω] A))
      (PowerSeries.map (residueIso X t x).inv.hom a) =
    PowerSeries.map (coeffEquiv X t x A).toRingHom (PowerSeries.map (algebraMap Ω A) a)
  ext n
  simp only [PowerSeries.coeff_map]
  exact coeffEquiv_algebraMap X t x A _

variable (d : FormalDisc X t) (hd : d.point = x.left)

/-- The library disc map at a mark is the family map of the formal disc. -/
theorem discMap_eq :
    FamilyDisc.discMap (Over.mk (projection X (Over.mk t))) (markPoint X t x) A
        (coordinate X t x d hd) = (wholeIso X t x A).hom ≫ d.familyMap A := by
  unfold FamilyDisc.discMap FamilyDisc.toFamily FormalDisc.familyMap
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact toTest_eq X t x A
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    change _ ≫ coordinateMap X t x d ≫ pullback.snd _ _ = _
    rw [coordinateMap_snd, ← Category.assoc, structure_eq, Category.assoc]

end Langlands.Ngo.Hitchin.KernelGluing
