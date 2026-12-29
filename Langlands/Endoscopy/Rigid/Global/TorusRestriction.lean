import Langlands.Endoscopy.Rigid.ReductiveLatticeMap
import Langlands.Endoscopy.Rigid.QuotientTorusPairing

/-! # Restriction of dual plus elements and cancellation of the local correction -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local ReductiveLattice
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {T : TorusObject F} {X : ReductiveObject F} (hT : T.IsValid K) (hX : X.IsValid K)
  {i : T.S.toGrp ⟶ X.G} {j : T.Sbar.toGrp ⟶ X.Gbar}
  (hq : CommGroupScheme.groupHom T.q ≫ j = i ≫ X.q)

/-- Restriction of an element of the dual plus center along a torus morphism. -/
def torusRestriction : ReductiveDualPlus hX →* TorusDualPlus (K := K) T where
  toFun s := s.comp (fromTorusQuotient hT hX hq).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem torusRestriction_apply (s : ReductiveDualPlus hX) (y : Ylat F K T.Sbar) :
    torusRestriction hT hX hq s (ofAdd (YbarPlus.mk T.q y)) =
      s (ofAdd (Submodule.Quotient.mk
        (LocalDuality.torusFundamentalMap F K _ hT.isTorus_bar _ hX.reductive_bar j y))) := rfl

variable {W : UExtension F K} {I : Rigid.TorusFamily W} {J : Rigid.ReductiveFamily W}
  (hJ : IsKalethaReductiveFamily W I J) (g : T.Z ⟶ X.Z) (hz : T.z ≫ i = g ≫ X.z)

include hJ in
/-- Compatibility of the pairing with passage from a torus to a reductive group. -/
theorem pairing_restrict_torus (x : Rigid.SchemeRigidH1 W T.z) (s : ReductiveDualPlus hX) :
    reductivePairing J X hX (AbelianizedH1.mk W X.z (X.π ≫ X.d)
      (Rigid.schemeMap W T.z X.z i g hz x)) s =
      torusPairing I T hT x (torusRestriction hT hX hq s) := by
  obtain ⟨y, rfl⟩ := (I T hT).surjective x
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ y.val
  have ht := hJ.extends_torus T hT X hX i j g hz hq y (fromTorus hT hX hq y) w hw
    (fromTorus_val hT hX hq y w hw).symm
  rw [reductivePairing, ht, Equiv.symm_apply_apply, torusPairing, Equiv.symm_apply_apply]
  rfl

variable {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
  (hI : IsKalethaTorusFamily inv W I) {U : TorusObject F} (hU : U.IsValid K)
  (f : T.S ⟶ U.S) (b : T.Sbar ⟶ U.Sbar) (k : T.Z ⟶ U.Z)
  (hf : T.z ≫ CommGroupScheme.groupHom f = k ≫ U.z) (hb : T.q ≫ b = f ≫ U.q)

include hI hJ hb in
/-- Pull the rigid invariant back to the covering torus. The correction from
the group cancels the central part of the pulled-back refined element. -/
theorem corrected_pairing (x : Rigid.SchemeRigidH1 W T.z) (s : TorusDualPlus (K := K) T)
    (y : ReductiveDualPlus hX) (t : TorusDualPlus (K := K) U)
    (ht : ∀ w : Ylat F K T.Sbar,
      (s * torusRestriction hT hX hq y) (ofAdd (YbarPlus.mk T.q w)) =
        t (ofAdd (YbarPlus.mk U.q (latticeMap b w)))) :
    reductivePairing J X hX (AbelianizedH1.mk W X.z (X.π ≫ X.d)
      (Rigid.schemeMap W T.z X.z i g hz x)) y *
      (torusPairing I U hU (Rigid.schemeMap W T.z U.z (CommGroupScheme.groupHom f) k hf x) t)⁻¹ =
        (torusPairing I T hT x s)⁻¹ := by
  rw [pairing_restrict_torus hT hX hq hJ g hz,
    torusPairing_schemeMap hI hT hU f b k hf hb _ t ht x]
  have he : torusPairing I T hT x (s * torusRestriction hT hX hq y) =
      torusPairing I T hT x s * torusPairing I T hT x (torusRestriction hT hX hq y) := rfl
  rw [he, mul_inv_rev, mul_inv_cancel_left]

end Langlands.Endoscopy.Rigid.Global
