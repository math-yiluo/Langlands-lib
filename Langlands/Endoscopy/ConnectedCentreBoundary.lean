import Langlands.Endoscopy.ConnectedCentreWeyl

/-! # The boundary of the auxiliary torus sequence -/

noncomputable section

namespace Langlands.Endoscopy.ConnectedCentreDatum

open Nonstandard Module Representation

universe u v t

variable (D : BasedDatum.{u,v,v})

/-- The characters of the quotient torus, inside the auxiliary character lattice. -/
def quotientChars : Q D →ₗ[ℤ] X D :=
  LinearMap.id.prod (-(Q D).subtype)

@[simp] theorem restrict_quotientChars (q : Q D) : restrict D (quotientChars D q) = 0 := by
  change q.val + -q.val = 0
  rw [add_neg_cancel]

/-- Restrict an auxiliary cocharacter to the quotient characters. -/
def quotientCochar : Y D →ₗ[ℤ] Dual ℤ (Q D) := (quotientChars D).dualMap

/-- Lift a quotient cocharacter by projection to the root lattice. -/
def liftCochar : Dual ℤ (Q D) →ₗ[ℤ] Y D := (LinearMap.fst ℤ (Q D) D.X).dualMap

/-- Retraction on cocharacters dual to the section `x ↦ (0,x)` of restriction. -/
def retractCochar : Y D →ₗ[ℤ] D.Y :=
  D.datum.flip.toPerfPair.symm.toLinearMap.comp (LinearMap.inr ℤ (Q D) D.X).dualMap

@[simp] theorem quotientCochar_lift (z : Dual ℤ (Q D)) :
    quotientCochar D (liftCochar D z) = z := rfl

@[simp] theorem quotientCochar_embed (y : D.Y) : quotientCochar D (embed D y) = 0 := by
  apply LinearMap.ext
  intro q
  change D.datum.toLinearMap (restrict D (quotientChars D q)) y = 0
  rw [restrict_quotientChars, map_zero]
  rfl

theorem pairing_retract (b : Y D) (x : D.X) :
    D.datum.toLinearMap x (retractCochar D b) = b (0, x) :=
  DFunLike.congr_fun (D.datum.flip.toPerfPair.apply_symm_apply
    ((LinearMap.inr ℤ (Q D) D.X).dualMap b)) x

@[simp] theorem retractCochar_embed (y : D.Y) : retractCochar D (embed D y) = y := by
  apply D.datum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro x
  change D.datum.toLinearMap x (retractCochar D (embed D y)) = D.datum.toLinearMap x y
  rw [pairing_retract]
  change D.datum.toLinearMap (0 + x) y = _
  rw [zero_add]

theorem splitCochar (b : Y D) :
    embed D (retractCochar D b) + liftCochar D (quotientCochar D b) = b := by
  apply LinearMap.ext
  intro x
  change D.datum.toLinearMap (restrict D x) (retractCochar D b) +
    b (quotientChars D x.1) = b x
  rw [pairing_retract, ← map_add]
  apply congrArg b
  apply Prod.ext
  · exact zero_add _
  · change x.1.val + x.2 + -x.1.val = x.2
    abel

theorem weyl_quotientChars (s : D.datum.weylGroup) (q : Q D) :
    weylEquiv D s • quotientChars D q = quotientChars D q := by
  apply (pullbackEquiv D).injective
  apply Subtype.ext
  rw [pullbackEquiv_apply, pullbackEquiv_apply, restrict_weyl, restrict_quotientChars,
    smul_zero, snd_weyl]

@[simp] theorem quotientCochar_weyl (s : D.datum.weylGroup) (b : Y D) :
    quotientCochar D ((weylEquiv D s).val.coweightMap b) = quotientCochar D b := by
  apply LinearMap.ext
  intro q
  change (datum D).toLinearMap (quotientChars D q) ((weylEquiv D s).val.coweightEquiv b) =
    b (quotientChars D q)
  rw [← (weylEquiv D s).val.toLinearMap_weightEquiv]
  exact congrArg b (weyl_quotientChars D s q)

variable {I : Type t} [Group I] (w : I →* D.datum.weylGroup) (s : D.datum.weylGroup)

/-- Boundary at `s` using the difference of a lift under the coweight map and
its original value. The corresponding left action is by the inverse of `s`. -/
def boundary : Dual ℤ (Q D) →ₗ[ℤ] (cocharacterRep D w).Coinvariants :=
  (Coinvariants.mk (cocharacterRep D w)).comp ((retractCochar D).comp
    (((weylEquiv D s).val.coweightMap - LinearMap.id).comp (liftCochar D)))

theorem embed_retract_difference (b : Y D) :
    embed D (retractCochar D ((weylEquiv D s).val.coweightMap b - b)) =
      (weylEquiv D s).val.coweightMap b - b := by
  have e := splitCochar D ((weylEquiv D s).val.coweightMap b - b)
  rw [map_sub (quotientCochar D), quotientCochar_weyl, sub_self, map_zero, add_zero] at e
  exact e

theorem mk_coweight (hs : s ∈ w.range) (y : D.Y) :
    Coinvariants.mk (cocharacterRep D w) (s.val.coweightMap y) =
      Coinvariants.mk (cocharacterRep D w) y := by
  obtain ⟨i, rfl⟩ := hs
  have h := Coinvariants.mk_self_apply (cocharacterRep D w) i⁻¹ y
  change Coinvariants.mk (cocharacterRep D w) (((w i⁻¹)⁻¹).val.coweightEquiv y) = _ at h
  rw [map_inv, inv_inv] at h
  exact h

/-- The boundary can be computed with any lift of a quotient cocharacter. -/
theorem boundary_quotientCochar (hs : s ∈ w.range) (b : Y D) :
    boundary D w s (quotientCochar D b) = Coinvariants.mk (cocharacterRep D w)
      (retractCochar D ((weylEquiv D s).val.coweightMap b - b)) := by
  let f := (Coinvariants.mk (cocharacterRep D w)).comp
    ((retractCochar D).comp ((weylEquiv D s).val.coweightMap - LinearMap.id))
  have hzero (y : D.Y) : f (embed D y) = 0 := by
    change Coinvariants.mk (cocharacterRep D w) (retractCochar D
      ((weylEquiv D s).val.coweightEquiv (embed D y) - embed D y)) = 0
    rw [← embed_weyl, ← map_sub, retractCochar_embed, map_sub]
    exact sub_eq_zero.mpr (mk_coweight D w s hs y)
  have h := congrArg f (splitCochar D b)
  rw [map_add, hzero, zero_add] at h
  exact h

end Langlands.Endoscopy.ConnectedCentreDatum
