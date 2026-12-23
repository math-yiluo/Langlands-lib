import Langlands.Endoscopy.Rigid.LiftLevel
import Langlands.Endoscopy.Rigid.RegularTorus
import Langlands.Endoscopy.Rigid.TorusTorsionObject
import Langlands.Endoscopy.Rigid.BasicTorusMap
import Langlands.Endoscopy.Rigid.KottwitzEvaluation
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteEquivalenceProof

/-! # Factoring multiplication through a torus quotient -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open AlgebraicFundamentalGroup TorusPointsTensorGalois LocalDuality
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T S R : CommGroupScheme (Spec (CommRingCat.of F))} {X : TorusObject F}

theorem latticeMap_comp_apply (p : T ⟶ S) (q : S ⟶ R) (y : Ylat F K T) :
    latticeMap (p ≫ q) y = latticeMap q (latticeMap p y) := by
  change y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (p ≫ q) = _
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
  rfl

variable [CharZero F] [IsSepClosure F K]

omit [CharZero F] in
theorem ylat_smul_injective (hT : IsTorus T.toGrp) {n : ℤ} (hn : n ≠ 0) :
    Function.Injective (fun x : Ylat F K T => n • x) := by
  have h := isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  let := h.free_finite_cocharacterLattice.1
  exact smul_right_injective _ hn

theorem TorusObject.IsValid.latticeMap_injective (hX : X.IsValid K) :
    Function.Injective (latticeMap (K := K) X.q) := by
  obtain ⟨n, hn, hexp⟩ := hX.exponent
  apply (injective_iff_map_eq_zero _).2
  intro y hy
  apply ylat_smul_injective hX.isTorus (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
  change (n : ℤ) • y = (n : ℤ) • (0 : Ylat F K X.S)
  rw [smul_zero, natCast_zsmul]
  apply cocharacterEvalHom_injective hX.isTorus
  ext b : 1
  rw [cocharacterEvalHom_nsmul, map_pow, cocharacterEvalHom_zero]
  have hm : cocharacterEvalHom y b ∈ pointSubgroup K X.z := by
    rw [← hX.ker, ← cocharacterEvalHom_map, hy, cocharacterEvalHom_zero]
  obtain ⟨x, hx⟩ := hm
  rw [← hx]
  change (x ≫ X.z.hom.hom) ^ n = 1
  rw [← MonObj.pow_comp, hexp, MonObj.one_comp]

private abbrev ytTensor (F K : Type u) [Field F] [Field K] [Algebra F K]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Additive Kˣ ⊗[ULift.{u} ℤ] Ylat F K S

private def tensorOn (l : Ylat F K T →ₗ[ℤ] Ylat F K S) :
    ytTensor F K T →ₗ[ULift.{u} ℤ] ytTensor F K S :=
  TensorProduct.map LinearMap.id (l.restrictScalars (ULift.{u} ℤ))

omit [CharZero F] [IsSepClosure F K] in
private theorem tensorOn_tmul (l : Ylat F K T →ₗ[ℤ] Ylat F K S) (a : Additive Kˣ)
    (y : Ylat F K T) :
    tensorOn l (a ⊗ₜ[ULift.{u} ℤ] y) = a ⊗ₜ[ULift.{u} ℤ] l y := by
  rw [tensorOn, TensorProduct.map_tmul]
  rfl

omit [CharZero F] [IsSepClosure F K] in
private theorem tensorOn_map (p : T ⟶ S) (x : ytTensor F K T) :
    (coefficientEvaluation F K S (tensorOn (latticeMap p) x)).toMul =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom p) (CommAlgCat.of F K)
        (coefficientEvaluation F K T x).toMul := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    rw [tensorOn_tmul]
    exact cocharacterEvalHom_map p y a.toMul
  | add x y hx hy => rw [map_add, map_add, toMul_add, map_add (coefficientEvaluation F K T),
      toMul_add, map_mul, hx, hy]

omit [CharZero F] in
private theorem tensorOn_surjective (hX : X.IsValid K) :
    Function.Surjective (tensorOn (latticeMap (K := K) X.q)) := by
  let e := coefficientPointEquiv F K X.S (isSplitTorus_baseChange_of_isSepClosure X.S hX.isTorus)
  let e' := coefficientPointEquiv F K X.Sbar
    (isSplitTorus_baseChange_of_isSepClosure X.Sbar hX.isTorus_bar)
  intro t
  obtain ⟨x, hx⟩ := hX.surjective (e' t).toMul
  refine ⟨e.symm (Additive.ofMul x), e'.injective (Additive.toMul.injective ?_)⟩
  rw [show ∀ t, (e' (tensorOn (latticeMap X.q) t)).toMul = _ from
    fun t => tensorOn_map X.q t]
  change affinePointsTarget _ _ _ (e (e.symm (Additive.ofMul x))).toMul = _
  rw [e.apply_symm_apply, toMul_ofMul, hx]

/-- Surjectivity on geometric points makes precomposition with `q_*` injective on
integral maps into the cocharacter lattice. -/
theorem TorusObject.IsValid.cancel_latticeMap (hX : X.IsValid K)
    (l r : Ylat F K X.Sbar →ₗ[ℤ] Ylat F K X.S)
    (h : ∀ y, l (latticeMap X.q y) = r (latticeMap X.q y)) (y : Ylat F K X.Sbar) : l y = r y := by
  have he (t : ytTensor F K X.Sbar) : tensorOn l t = tensorOn r t := by
    obtain ⟨s, rfl⟩ := tensorOn_surjective hX t
    induction s using TensorProduct.inductionOn with
    | tmul a x => rw [tensorOn_tmul, tensorOn_tmul, tensorOn_tmul, h]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  apply cocharacterEvalHom_injective hX.isTorus
  ext a : 1
  have ha := he (Additive.ofMul a ⊗ₜ[ULift.{u} ℤ] y)
  rw [tensorOn_tmul, tensorOn_tmul] at ha
  exact congrArg (fun t => (coefficientEvaluation F K X.S t).toMul) ha

/-- Some positive multiplication factors through the given quotient of tori. -/
theorem TorusObject.IsValid.exists_multiple (hX : X.IsValid K) :
    ∃ (n : ℕ) (_ : 0 < n) (p : X.Sbar ⟶ X.S), X.q ≫ p = (n : ℤ) • 𝟙 X.S := by
  have hs := isSplitTorus_baseChange_of_isSepClosure (E := K) X.S hX.isTorus
  have ht := isSplitTorus_baseChange_of_isSepClosure (E := K) X.Sbar hX.isTorus_bar
  obtain ⟨h₁, h₂⟩ := hs.free_finite_cocharacterLattice
  obtain ⟨h₃, h₄⟩ := ht.free_finite_cocharacterLattice
  obtain ⟨m, hm, r, hr⟩ := TorusSurjectionIsogenySection.exists_leftInverse_zsmul_of_injective
    _ hX.latticeMap_injective
  have he (σ : K ≃ₐ[F] K) (x : Ylat F K X.Sbar) :
      r (torusAction F K X.Sbar σ x) = torusAction F K X.S σ (r x) := by
    refine hX.cancel_latticeMap (r.comp (torusAction F K X.Sbar σ))
      ((torusAction F K X.S σ).comp r) (fun y => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, torusAction_latticeMap, hr, hr, map_zsmul]
  obtain ⟨p, hp⟩ := exists_hom_of_latticeMap hX.isTorus_bar hX.isTorus (m • r) (by
    intro σ x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, he, map_zsmul])
  refine ⟨m.natAbs * m.natAbs, Nat.mul_pos (Int.natAbs_pos.mpr hm) (Int.natAbs_pos.mpr hm), p, ?_⟩
  apply MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective K
  apply hs.hom_ext_of_cocharacters_over_field
  intro y
  change latticeMap (X.q ≫ p) y = latticeMap _ y
  rw [latticeMap_comp_apply, hp, LinearMap.smul_apply, hr, smul_smul, latticeMap_mul,
    Int.natAbs_mul_self]

/-- The given quotient and the `n`-torsion quotient can both map to a single
full torsion object, with underlying maps the identity and `p`, respectively. -/
theorem TorusObject.IsValid.common_multiple (hX : X.IsValid K) (p : T ⟶ X.S)
    (n : ℕ) : ∃ (a : ℕ) (_ : 0 < a) (r : X.Sbar ⟶ X.S)
      (g : X.Z ⟶ (torusTorsionObject X.S (a * n)).Z)
      (g' : (torusTorsionObject T n).Z ⟶ (torusTorsionObject X.S (a * n)).Z),
      X.z ≫ CommGroupScheme.groupHom (𝟙 X.S) = g ≫ (torusTorsionObject X.S (a * n)).z ∧
      X.q ≫ r = 𝟙 X.S ≫ (torusTorsionObject X.S (a * n)).q ∧
      (torusTorsionObject T n).z ≫ CommGroupScheme.groupHom p =
        g' ≫ (torusTorsionObject X.S (a * n)).z ∧
      (torusTorsionObject T n).q ≫ (p ≫ ((a : ℤ) • 𝟙 X.S)) =
        p ≫ (torusTorsionObject X.S (a * n)).q := by
  obtain ⟨m, hm, r, hr⟩ := hX.exists_multiple
  obtain ⟨d, hd, hexp⟩ := hX.exponent
  let := hX.mono
  let a := d * m
  obtain ⟨g, hg⟩ := torusTorsionObject_factor X.z (𝟙 X.S) (a * n) (by
    intro U x
    rw [show a * n = d * (m * n) by exact Nat.mul_assoc _ _ _, pow_mul,
      ← MonObj.pow_comp, hexp, MonObj.one_comp, one_pow])
  obtain ⟨g', hg'⟩ := torusTorsionObject_factor (torsionι T.toGrp n) p (a * n) (by
    intro U x
    have h := (kernelPointsEquiv (multiplication T.toGrp n) U x).property
    change (x ≫ (torsionι T.toGrp n).hom.hom) ≫ (multiplication T.toGrp n).hom.hom = 1 at h
    rw [points_multiplication, zpow_natCast] at h
    rw [Nat.mul_comm a n, pow_mul, ← Category.assoc, ← MonObj.pow_comp,
      h, MonObj.one_comp, one_pow])
  refine ⟨a, Nat.mul_pos hd hm, ((d * n : ℕ) : ℤ) • r, g, g', hg, ?_, hg', ?_⟩
  · change X.q ≫ _ = 𝟙 X.S ≫ (((d * m * n : ℕ) : ℤ) • 𝟙 X.S)
    rw [Category.id_comp, Preadditive.comp_zsmul, hr, smul_smul]
    congr 1
    push_cast
    ring
  · change ((n : ℤ) • 𝟙 T) ≫ (p ≫ ((a : ℤ) • 𝟙 X.S)) = p ≫ (((a * n : ℕ) : ℤ) • 𝟙 X.S)
    rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul,
      Preadditive.comp_zsmul, smul_smul, Nat.cast_mul a n, mul_comm (n : ℤ)]

end Langlands.Endoscopy.Rigid
