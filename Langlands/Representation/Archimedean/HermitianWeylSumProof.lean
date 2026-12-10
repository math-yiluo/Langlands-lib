import Langlands.Representation.Archimedean.HermitianWeylSumStatement

/-! # The Weyl sum for a compact Cartan -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open Langlands.LinearAlgebra.DominantTriangular (reflectionGroup)
open Langlands.LinearAlgebra.WeylCharacter

namespace Langlands.Archimedean

open HermitianCartanRootData (characterValue)

universe u v

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private def evaluate (p : SplitPinning G) (t : rationalPoints p.torus.toGrp) :
    AddMonoidAlgebra ℤ (characterLattice p.torus) →+* k :=
  (SplitCharacterPoint.pointLift (MatrixRepresentation.rationalAffinePoint t)).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom k))

private theorem evaluate_single (p : SplitPinning G) (t : rationalPoints p.torus.toGrp)
    (μ : characterLattice p.torus) (m : ℤ) :
    evaluate p t (AddMonoidAlgebra.single μ m) = (m : k) * characterValue p t μ := by
  simp [evaluate, characterValue, p.value_rationalAffinePoint]

private theorem evaluate_denominator (p : SplitPinning G) [Fintype p.rootIndex]
    [Fintype (PositiveRootIndex p)] (t : rationalPoints p.torus.toGrp)
    (w : characterLattice p.torus ≃ₗ[ℤ] characterLattice p.torus) (δ : characterLattice p.torus) :
    evaluate p t (act w (denominator p.base δ)) =
      characterValue p t (w δ) *
        ∏ i : PositiveRootIndex p, (1 - characterValue p t (w (-p.rootDatum.root i.val))) := by
  simp only [denominator, map_mul, map_prod, map_sub, map_one, act_single, evaluate_single,
    Int.cast_one, one_mul]
  rw [Finset.prod_subtype (p := fun i => p.rootDatum.root i ∈ p.positiveRootMonoid)
    (posRoots p.base) (fun i => mem_posRoots p.base (i := i))]

private theorem evaluate_denominator_at_point (p : SplitPinning G) [Fintype p.rootIndex]
    [Fintype (PositiveRootIndex p)] (t : rationalPoints p.torus.toGrp)
    (δ : characterLattice p.torus) :
    evaluate p t (denominator p.base δ) =
      characterValue p t δ *
        ∏ i : PositiveRootIndex p, (1 - characterValue p t (-p.rootDatum.root i.val)) := by
  have h := evaluate_denominator p t 1 δ
  rw [act_one] at h
  exact h

variable {p : SplitPinning G} {q : SplitPinning H} {I : Type v}
  (D : HermitianCartanRootData p q I)

private theorem compactWeyl_det (w : reflectionGroup q.rootDatum) :
    LinearMap.det (D.weyl w).val.toLinearMap = LinearMap.det w.val.toLinearMap := by
  have h : (D.weyl w).val.toLinearMap =
      D.lattice.toLinearMap ∘ₗ w.val.toLinearMap ∘ₗ D.lattice.symm.toLinearMap := by
    ext x
    simpa using D.weyl_apply w (D.lattice.symm x)
  rw [h, LinearMap.det_conj]

private theorem translated_denominator [Fintype I] [Fintype p.rootIndex] [Fintype q.rootIndex]
    [Fintype (PositiveRootIndex p)] [Fintype (PositiveRootIndex q)]
    (t : rationalPoints p.torus.toGrp) (s : rationalPoints q.torus.toGrp)
    (w : reflectionGroup p.rootDatum) (δ : characterLattice q.torus)
    (hδ : ∀ a : q.base.support, q.rootDatum.toLinearMap δ (q.rootDatum.coroot a) = 1)
    (hs : ∀ μ, characterValue q s μ = characterValue p t (w.val (D.lattice μ))) :
    evaluate p t (act w.val (denominator p.base (D.lattice δ))) =
      q.rationalAlternant s δ *
        ∏ i, (1 - characterValue p t (w.val (-D.plusRoot i))) := by
  let : q.rootDatum.IsReduced := q.isReduced
  obtain ⟨hfree, hfinite⟩ :=
    TorusSurjectionIsogenySection.characterLattice_free_finite q.isSplitTorus
  let : Module.Free ℤ (characterLattice q.torus) := hfree
  let : Module.Finite ℤ (characterLattice q.torus) := hfinite
  rw [show q.rationalAlternant s δ = evaluate q s (alternant q.rootDatum δ) from rfl,
    ← denominator_eq_alternant_of_pairing_eq_one q.base hδ, evaluate_denominator_at_point,
    evaluate_denominator, ← D.positiveRoots.prod_comp (fun i =>
      1 - characterValue p t (w.val (-p.rootDatum.root i.val))), Fintype.prod_sum_type]
  simp only [HermitianCartanRootData.plusRoot, D.compact_root, hs, map_neg, mul_assoc]

private theorem sum_compact_alternants {J : Type v} [Fintype J]
    (c : J → reflectionGroup p.rootDatum)
    (hc : Function.Bijective (fun x : J × reflectionGroup q.rootDatum => c x.1 * D.weyl x.2))
    (t : rationalPoints p.torus.toGrp) (s : J → rationalPoints q.torus.toGrp)
    (hs : ∀ j μ, characterValue q (s j) μ = characterValue p t ((c j).val (D.lattice μ)))
    (ν : characterLattice q.torus) :
    (∑ j, ((LinearMap.det (c j).val.toLinearMap : ℤ) : k) * q.rationalAlternant (s j) ν) =
      p.rationalAlternant t (D.lattice ν) := by
  classical
  let _ := Fintype.ofFinite (reflectionGroup p.rootDatum)
  let _ := Fintype.ofFinite (reflectionGroup q.rootDatum)
  simp_rw [SplitPinning.rationalAlternant_eq_finsum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  let term (x : J × reflectionGroup q.rootDatum) : k :=
    ((LinearMap.det (c x.1).val.toLinearMap : ℤ) : k) *
      (((LinearMap.det x.2.val.toLinearMap : ℤ) : k) * characterValue q (s x.1) (x.2.val ν))
  change (∑ j, ∑ w, term (j, w)) = _
  rw [← Fintype.sum_prod_type term]
  refine Fintype.sum_equiv (Equiv.ofBijective _ hc) _ _ ?_
  rintro ⟨j, w⟩
  change ((LinearMap.det (c j).val.toLinearMap : ℤ) : k) *
      (((LinearMap.det w.val.toLinearMap : ℤ) : k) * characterValue q (s j) (w.val ν)) =
    ((LinearMap.det (c j * D.weyl w).val.toLinearMap : ℤ) : k) *
      characterValue p t ((c j * D.weyl w).val (D.lattice ν))
  rw [hs, ← D.weyl_apply, Subgroup.coe_mul, LinearEquiv.mul_apply,
    LinearEquiv.coe_toLinearMap_mul, map_mul, Int.cast_mul, compactWeyl_det D, mul_assoc]

theorem hermitianWeylSumStatement : HermitianWeylSumStatement.{u, v} := by
  classical
  intro k _ _ G H _ _ p q I _ D J _ c hc δ hδK hδ d dK r rK lam hr hrK t s ht hs
  let _ := Fintype.ofFinite p.rootIndex
  let _ := Fintype.ofFinite q.rootIndex
  let _ := Fintype.ofFinite (PositiveRootIndex p)
  let _ := Fintype.ofFinite (PositiveRootIndex q)
  let : p.rootDatum.IsReduced := p.isReduced
  obtain ⟨hfree, hfinite⟩ :=
    TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus
  let : Module.Free ℤ (characterLattice p.torus) := hfree
  let : Module.Finite ℤ (characterLattice p.torus) := hfinite
  let denom := evaluate p t (denominator p.base (D.lattice δ))
  have hdenom : denom ≠ 0 := by
    change evaluate p t (denominator p.base (D.lattice δ)) ≠ 0
    rw [evaluate_denominator_at_point]
    exact mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr (Ne.symm (ht i)))
  have hfull := p.weylCharacterIntegralShiftTrace (D.lattice δ) hδ d r (D.lattice lam) t hr
  change evaluate p t (alternant p.rootDatum (D.lattice δ)) *
    Matrix.trace (r.rationalMatrix (t ≫ p.inclusion.hom.hom) : Matrix (Fin d) (Fin d) k) =
      p.rationalAlternant t (D.lattice lam + D.lattice δ) at hfull
  rw [← denominator_eq_alternant_of_pairing_eq_one p.base hδ, ← map_add] at hfull
  apply mul_left_cancel₀ hdenom
  rw [Finset.mul_sum, show denom *
    Matrix.trace (r.rationalMatrix (t ≫ p.inclusion.hom.hom) : Matrix (Fin d) (Fin d) k) =
      p.rationalAlternant t (D.lattice (lam + δ)) from hfull, ← sum_compact_alternants D c hc t s hs]
  apply Finset.sum_congr rfl
  intro j _
  let sign : k := ((LinearMap.det (c j).val.toLinearMap : ℤ) : k)
  let rootProduct := ∏ i, (1 - characterValue p t ((c j).val (-D.plusRoot i)))
  let tr := Matrix.trace (rK.rationalMatrix (s j ≫ q.inclusion.hom.hom) :
    Matrix (Fin dK) (Fin dK) k)
  change denom * (tr / rootProduct) = sign * q.rationalAlternant (s j) (lam + δ)
  have hsign : sign * sign = 1 := by
    dsimp only [sign]
    exact_mod_cast det_mul_self_eq_one (c j).val
  have hsplit : sign * denom = q.rationalAlternant (s j) δ * rootProduct := by
    have h := translated_denominator D t (s j) (c j) δ hδK (hs j)
    rw [isAlternating_denominator_of_pairing_eq_one p.base hδ (c j).val (c j).property,
      map_zsmul, zsmul_eq_mul] at h
    exact h
  have hprod : rootProduct ≠ 0 :=
    right_ne_zero_of_mul (hsplit ▸ mul_ne_zero (right_ne_zero_of_mul_eq_one hsign) hdenom)
  have hcompact : q.rationalAlternant (s j) δ * tr =
      q.rationalAlternant (s j) (lam + δ) :=
    q.weylCharacterIntegralShiftTrace δ hδK dK rK lam (s j) hrK
  rw [← mul_div_assoc, div_eq_iff hprod, ← hcompact]
  calc
    denom * tr = (sign * sign) * denom * tr := by rw [hsign, one_mul]
    _ = sign * (sign * denom) * tr := by ac_rfl
    _ = (sign * (q.rationalAlternant (s j) δ * tr)) * rootProduct := by rw [hsplit]; ac_rfl

end Langlands.Archimedean
