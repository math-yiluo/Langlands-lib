import Langlands.Endoscopy.Rigid.ReductiveCocenter
import Langlands.Endoscopy.Rigid.ReductiveLift
import Langlands.Endoscopy.Rigid.ReductiveQuotientProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusProof

/-! # Uniqueness of Kaletha's reductive family by z-extensions and cocenters -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

namespace ReductiveObject

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : UExtension F K} {T : TorusFamily W} {i j : ReductiveFamily W}
  (hi : IsKalethaReductiveFamily W T i) (hj : IsKalethaReductiveFamily W T j)
  {X Y : ReductiveObject F} (hX : X.IsValid K) (hY : Y.IsValid K)

include hi in
/-- Naturality for the inverses, evaluated on a rigid class. -/
theorem inverse_natural (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (g : X.Z ⟶ Y.Z)
    (hz : X.z ≫ f = g ≫ Y.z) (sq : X.q ≫ b = f ≫ Y.q)
    (hb : Function.Surjective
      (fundamentalGroupMap F K X.Gbar Y.Gbar hX.reductive_bar hY.reductive_bar b))
    (x : SchemeRigidH1 W X.z) :
    mapTor hX hY f b sq hb ((i X hX).symm (AbelianizedH1.mk W X.z (X.π ≫ X.d) x)) =
      (i Y hY).symm (AbelianizedH1.mk W Y.z (Y.π ≫ Y.d) (schemeMap W X.z Y.z f g hz x)) := by
  let y := (i X hX).symm (AbelianizedH1.mk W X.z (X.π ≫ X.d) x)
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ y.val
  apply (i Y hY).injective
  rw [Equiv.apply_symm_apply]
  symm
  refine hi.natural X Y hX hY f b g hz sq y _ a ha ?_ x ((i X hX).apply_symm_apply _).symm
  exact congrArg (mapPlus hX hY f b sq) ha

include hi hj in
/-- When the quotient has simply connected derived group, the cocenter detects equality. -/
theorem inverse_eq_of_sc [CharZero F] (hsc : HasSimplyConnectedDerivedGroup X.Gbar)
    (x : SchemeRigidH1 W X.z) :
    (i X hX).symm (AbelianizedH1.mk W X.z (X.π ≫ X.d) x) =
      (j X hX).symm (AbelianizedH1.mk W X.z (X.π ≫ X.d) x) := by
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  obtain ⟨C⟩ := exists_cocenter hX hX.isFppfQuotient hsc
  have hS := C.valid hX (quotient_zero hX.isFppfQuotient)
  have hY := hS.reductiveObject_valid
  have hz : X.z ≫ C.f = 𝟙 X.Z ≫ hS.reductiveObject.z := (Category.id_comp _).symm
  have hb := C.fundamental_bar_bijective hX
  apply mapTor_injective hX hY C.f C.b C.sq (C.fundamental_bijective hX).2 hb
  rw [inverse_natural hi hX hY C.f C.b _ hz C.sq hb.2,
    inverse_natural hj hX hY C.f C.b _ hz C.sq hb.2]
  apply (j _ hY).injective
  rw [Equiv.apply_symm_apply, ← hS.family_eq hi hj, Equiv.apply_symm_apply]

include hi hj in
/-- Lift a representative to a pullback and project the common inverse back down. -/
theorem inverse_eq [CharZero F] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hW : W.IsCanonical inv) (x : SchemeRigidH1 W X.z) :
    (i X hX).symm (AbelianizedH1.mk W X.z (X.π ≫ X.d) x) =
      (j X hX).symm (AbelianizedH1.mk W X.z (X.π ≫ X.d) x) := by
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  have hq := hX.isFppfQuotient
  obtain ⟨t, y, rfl⟩ := lift_pull hX hq hW x
  let P := pull hX hq t
  have hP : P.IsValid K := pull_valid hX hq t
  let f := subgroupIntersectionFst X.q t.p
  have hz : P.z ≫ f = 𝟙 X.Z ≫ X.z := (pullZ_fst hq t).trans (Category.id_comp X.z).symm
  have sq : P.q ≫ t.p = f ≫ X.q := (subgroupIntersection_condition X.q t.p).symm
  have hb := (centralTorusFundamentalExactness.zExtension F K t).2.1
  exact (inverse_natural hi hP hX f t.p _ hz sq hb y).symm.trans
    ((congrArg (mapTor hP hX f t.p sq hb)
      (inverse_eq_of_sc hi hj hP t.isZExtension.derived_simplyConnected y)).trans
        (inverse_natural hj hP hX f t.p _ hz sq hb y))

end ReductiveObject

/-- Kaletha, §4.2 Step 3. A fixed torus family has at most one natural extension. -/
theorem reductiveIsomorphismUniqueness : ReductiveIsomorphismUniquenessStatement.{u} := by
  intro F K _ _ _ _ inv hinv W hW T _ i j hi hj X hX y
  have := QuotientMap.charZero_of_isLocalInvariant hinv
  have h : ∀ a : AbelianizedH1 W X.z (X.π ≫ X.d), (i X hX).symm a = (j X hX).symm a := by
    intro a
    induction a using Quot.inductionOn with
    | h x => exact ReductiveObject.inverse_eq hi hj hX hW x
  apply (i X hX).symm.injective
  rw [Equiv.symm_apply_apply, h, Equiv.symm_apply_apply]

end Langlands.Endoscopy.Rigid
