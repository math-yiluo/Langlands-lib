import Langlands.Endoscopy.Rigid.Reductive.AbelianizedInvariant
import Langlands.Endoscopy.Rigid.Reductive.IdentityCocenter

/-! # Kaletha's isomorphism for reductive groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.Rigid

open GroupScheme ReductiveObject ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- On a torus pair the inverse invariant is the given inverse torus map
followed by the identification of torus and reductive lattices. -/
theorem ReductiveObject.rigidInvariant_torus {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] [CharZero F] [IsAlgClosed K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {W : UExtension F K} (hW : W.IsCanonical inv) {i : TorusFamily W}
    (hi : IsKalethaTorusFamily inv W i) {T : TorusObject F} (hT : T.IsValid K)
    (x : SchemeRigidH1 W T.z) :
    rigidInvariant hT.reductiveObject_valid hW i x = hT.latticeEquiv ((i T hT).symm x) := by
  let C := hT.identityCocenter
  have hX := hT.reductiveObject_valid
  have hU := C.valid hX (quotient_zero hX.isFppfQuotient)
  rw [rigidInvariant_of_cocenter hX hW hi C]
  apply Subtype.ext
  apply mapPlus_injective hX hU.reductiveObject_valid C.f C.b C.sq
    (C.fundamental_bijective hX).2 (C.fundamental_bar_bijective hX).1
  refine (C.map_invariant hX i x).trans ?_
  exact (torus_read_natural hi hT hU (Additive.ofMul C.f) (Additive.ofMul C.b) (𝟙 T.Z)
    (Category.id_comp _).symm (congrArg Additive.ofMul C.sq) x).symm

/-- Kaletha, Theorem 4.11. The given torus family extends to the reductive
category by inversion of the abelianized invariant. -/
theorem reductiveIsomorphismExistence : ReductiveIsomorphismExistenceStatement.{u} := by
  intro F K _ _ _ _ inv hinv W hW i hi
  have := hinv.charZero_base
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  let e (X : ReductiveObject F) (hX : X.IsValid K) :
      AbelianizedH1 W X.z (X.π ≫ X.d) ≃ YbarPlusTorRed hX :=
    Equiv.ofBijective (abInvariant hX hW hi)
      ⟨abInvariant_injective hX hW hi hinv, abInvariant_surjective hX hW hi hinv⟩
  refine ⟨fun X hX => (e X hX).symm, ?_, ?_⟩
  · intro X Y hX hY f b g hz sq y y' a ha hb x hx
    have hx' : rigidInvariant hX hW i x = y := (e X hX).eq_symm_apply.mp hx
    apply (e Y hY).eq_symm_apply.mpr
    apply Subtype.ext
    refine (rigidInvariant_natural hX hY hW hi f b g hz sq x).symm.trans ?_
    rw [hx', ← ha, mapPlus_mk, hb]
  · intro T hT X hX f b g hz sq y y' a ha hb
    apply (e X hX).eq_symm_apply.mpr
    apply Subtype.ext
    refine (rigidInvariant_natural hT.reductiveObject_valid hX hW hi f b g hz sq
      (i T hT y)).symm.trans ?_
    rw [rigidInvariant_torus hW hi hT, Equiv.symm_apply_apply, hT.latticeEquiv_val y a ha]
    exact hb

end Langlands.Endoscopy.Rigid
