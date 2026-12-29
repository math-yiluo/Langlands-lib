import Langlands.Ngo.TorsionKottwitz
import Langlands.Geometry.Building.Kottwitz.TorusMapProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Correcting a norm lift of a torsion point -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
open Geometry.Building Geometry.Building.Kottwitz
universe u

namespace TorsionKottwitz

section Norm

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
  (A B : Rep.{u} R G) {Y : Type u} [AddCommGroup Y]
  (ρ : Representation ℤ G Y) (e : Y →+ A →+ B)
  (he : ∀ g y a, e (ρ g y) (A.ρ g a) = B.ρ g (e y a))
  (d : G → Y)

private def correction : A →+ B where
  toFun a := ∑ g : G, e (d g) (A.ρ g a)
  map_zero' := by simp
  map_add' _ _ := by simp only [map_add, Finset.sum_add_distrib]

include he in
private theorem boundary (hc : ∀ g h, d (g * h) = d g + ρ g (d h)) (g : G) (a : A) :
    correction A B e d (A.ρ g⁻¹ a - a) = B.ρ.norm (e (d g) a) := by
  rw [map_sub, sub_eq_iff_eq_add']
  simp only [correction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Representation.norm,
    LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ ?_
  intro h
  change e (d h) (A.ρ h (A.ρ g⁻¹ a)) =
    e (d (h * g⁻¹)) (A.ρ (h * g⁻¹) a) + B.ρ (h * g⁻¹) (e (d g) a)
  rw [← he, ← AddMonoidHom.add_apply, ← map_add, ← hc, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply]

include he in
private theorem correction_mem (hc : ∀ g h, d (g * h) = d g + ρ g (d h))
    (ht : IsZero (tateCohomology A (-1)))
    (H : AddSubgroup B) (hd : ∀ g a, e (d g) a ∈ H)
    (a : A) (ha : A.ρ.norm a = 0) :
    correction A B e d a ∈ H.map B.ρ.norm.toAddMonoidHom := by
  obtain ⟨c, rfl⟩ := exists_d₁₀_of_tateMinusOne A ht a ha
  clear ha
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact AddSubgroup.zero_mem _
  | add f g hf hg => rw [map_add, map_add]; exact AddSubgroup.add_mem _ hf hg
  | single g x =>
    rw [groupHomology.d₁₀_single, boundary A B ρ e he d hc]
    exact ⟨_, hd g x, rfl⟩

include he in
private theorem norm_formula (n : ℕ) (y : Y) (hd : ∀ g, n • d g = ρ g y - y) (a : A) :
    B.ρ.norm (e y a) = e y (A.ρ.norm a) + correction A B e d (n • a) := by
  simp only [Representation.norm, LinearMap.sum_apply, correction, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [← he, map_nsmul, map_nsmul, ← AddMonoidHom.smul_apply, ← map_nsmul, hd, map_sub,
    AddMonoidHom.sub_apply, add_sub_cancel]

private theorem order_zero (v : A →+ ℤ) (hv : ∀ g a, v (A.ρ g a) = v a)
    (a : A) {n : ℕ} (hn : n ≠ 0) (ha : n • A.ρ.norm a = 0) : v a = 0 := by
  have h := congrArg v ha
  rw [map_nsmul, map_zero] at h
  have h' : v (A.ρ.norm a) = 0 := nsmul_right_injective hn (h.trans (smul_zero n).symm)
  simp only [Representation.norm, LinearMap.sum_apply, map_sum, hv, Finset.sum_const,
    Finset.card_univ] at h'
  exact nsmul_right_injective (Fintype.card_ne_zero (α := G))
    (h'.trans (smul_zero (Fintype.card G)).symm)

include he in
private theorem corrected_norm [HasUniqueDiv Y]
    (ht : ∀ m : ℤ, IsZero (tateCohomology A m))
    (v : A →+ ℤ) (hv : ∀ g a, v (A.ρ g a) = v a)
    (n : ℕ) (hn : n ≠ 0) (z : A) (hz : n • z = 0) (hz' : z ∈ A.ρ.invariants)
    (y : Y) (hd : ∀ g, n • d g = ρ g y - y)
    (H : AddSubgroup B) (hy : ∀ a, v a = 0 → e y a ∈ H) (hh : ∀ g a, e (d g) a ∈ H) :
    ∃ b ∈ H, B.ρ.norm b = e y z := by
  have hc (g h : G) : d (g * h) = d g + ρ g (d h) := by
    apply nsmul_right_injective hn
    dsimp only
    rw [smul_add, ← map_nsmul, hd, hd, hd, map_mul, Module.End.mul_apply, map_sub]
    abel
  obtain ⟨a, ha⟩ := exists_norm_of_tateZero A (ht 0) z hz'
  have h₀ : n • A.ρ.norm a = 0 := ha.symm ▸ hz
  obtain ⟨b, hb, heq⟩ := correction_mem A B ρ e he d hc (ht (-1)) H hh (n • a)
    (by rw [map_nsmul, h₀])
  refine ⟨e y a - b, H.sub_mem (hy a (order_zero A v hv a hn h₀)) hb, ?_⟩
  change B.ρ.norm b = _ at heq
  rw [map_sub, norm_formula A B ρ e he d n y hd, ha, heq, add_sub_cancel_right]

end Norm

open ClassFieldTheory.Local GaloisPoint
set_option backward.isDefEq.respectTransparency false

private def ev (F L : Type u) [Field F] [Field L] [Algebra F L]
    (J : CommGroupScheme (Spec (.of F))) :
    cocharacterLattice (baseChanged F L J) →+
      Additive Lˣ →+ Additive (affinePoints J.toGrp (CommAlgCat.of F L)) where
  toFun y := {
    toFun := fun a => coefficientEvaluation F L J (a ⊗ₜ[ULift.{u} ℤ] y)
    map_zero' := by rw [TensorProduct.zero_tmul, map_zero]
    map_add' := by intro a b; rw [TensorProduct.add_tmul, map_add] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro a
    change coefficientEvaluation F L J (a ⊗ₜ[ULift.{u} ℤ] 0) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  map_add' := by
    intro y z
    apply AddMonoidHom.ext
    intro a
    change coefficientEvaluation F L J (a ⊗ₜ[ULift.{u} ℤ] (y + z)) =
      coefficientEvaluation F L J (a ⊗ₜ[ULift.{u} ℤ] y) +
        coefficientEvaluation F L J (a ⊗ₜ[ULift.{u} ℤ] z)
    rw [TensorProduct.tmul_add, map_add]

private def ord {L : Type u} [Field L] (w : Valuation L (WithZero (Multiplicative ℤ))) :
    Additive Lˣ →+ ℤ where
  toFun a := (IntegerValuation.orderUnits w a.toMul).toAdd
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' := by intro a b; rw [toMul_add, map_mul, toAdd_mul]

end TorsionKottwitz

open TorsionKottwitz ClassFieldTheory.Local GaloisPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A divided Galois difference accounts for each boundary needed to
correct the norm of a cocharacter evaluated on a scalar norm lift. -/
theorem torsionKottwitz : TorsionKottwitzStatement.{u} := by
  intro F _ _ _ _ J hJ L _ _ hL n hn ζ hζ hfix y b hb H h
  let : IsAffine J.X.left := torusIsAffine F J hJ
  let : Module.Free ℤ (cocharacterLattice (baseChanged F L J)) :=
    (IsSplitTorus.free_finite_cocharacterLattice hL).1
  let : HasUniqueDiv (cocharacterLattice (baseChanged F L J)) :=
    Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  let U := UnramifiedClosure F
  let A := unitsRepresentation U L
  let B := relativePointRepresentation F U L J
  let ρ := (cocharacterLattice.galoisRepresentation F L J).comp (relativeAutHom F U L)
  let v := ord (normalizedIntermediateValuation F L)
  let f := normLawValue F F J L hL
  let d := fun σ => (h σ).choose
  have he (σ : Gal(L/U)) (z) (a : A) :
      ev F L J (ρ σ z) (A.ρ σ a) = B.ρ σ (ev F L J z a) :=
    coefficientEvaluation_galois_tmul F L J (σ.restrictScalars F) a z
  have hv (σ : Gal(L/U)) (a : A) : v (A.ρ σ a) = v a :=
    congrArg Multiplicative.toAdd (orderUnits_algEquiv F L σ a.toMul)
  have hz : n • Additive.ofMul ζ = 0 := by
    rw [← ofMul_pow, hζ, ofMul_one]
  have ht := (unramifiedClosure_hasDimensionLEOne F).finite_units_tate_isZero (L := L)
  have hy (a : Additive Lˣ) (ha : v a = 0) : ev F L J y a ∈ H.comap f := by
    change normLawValue F F J L hL
      (coefficientEvaluation F L J (a ⊗ₜ[ULift.{u} ℤ] y)) ∈ H
    rw [normLawValue_tmul]
    change (IntegerValuation.orderUnits (normalizedIntermediateValuation F L) a.toMul).toAdd = 0 at ha
    rw [ha, zero_smul, map_zero, map_zero]
    exact H.zero_mem
  have hd (σ : Gal(L/U)) (a : Additive Lˣ) : ev F L J (d σ) a ∈ H.comap f := by
    change normLawValue F F J L hL
      (coefficientEvaluation F L J (a ⊗ₜ[ULift.{u} ℤ] d σ)) ∈ H
    rw [normLawValue_tmul, map_zsmul, map_zsmul]
    exact H.zsmul_mem (h σ).choose_spec.2 _
  obtain ⟨t, ht', heq⟩ := corrected_norm A B ρ (ev F L J) he d ht v hv n hn
    (Additive.ofMul ζ) hz (fun σ => congrArg Additive.ofMul (hfix σ)) y
    (fun σ => (h σ).choose_spec.1) (H.comap f) hy hd
  have hm : relativeNorm F U L J t.toMul = b := by
    apply relativeExtend_injective F U L J.toGrp
    apply Additive.ofMul.injective
    rw [← relativePoint_norm_apply, hb]
    exact heq
  have hlaw := (torusNormLawAt_iff F F J L hL _).mp
    ((torusKottwitzExistence F F J hJ).2.1 L hL) t.toMul
  rw [← hm, hlaw]
  exact ht'

end Langlands.Ngo
