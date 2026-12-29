import Langlands.Endoscopy.Weighted.FacetFrobeniusGradeProof
import Langlands.Endoscopy.Weighted.FacetFrobeniusFinitePoints
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetTransportGradeCriterion
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.DiagonalOpenKernel
import Langlands.Endoscopy.Weighted.AuxiliaryFrobenius
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Ngo.Counting.PeriodicSpan
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Algebra.Module.Submodule.Union

/-! # The span of rational toral grades and the split torus centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.Ngo.Counting
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ}

local notation "Ω" => AlgebraicClosure k

/-- The geometric span of the purely toral vectors of all rational grades
at tame depths. The position itself may have arbitrary rational coordinates. -/
def Transport.toralGradeSpan (t : Transport R k) (v : ToralPoint D ℚ) :
    Submodule Ω (ToralPoint D Ω) :=
  Submodule.span Ω {X | ∃ d : ℚ, ¬ ringChar k ∣ d.den ∧ (X, 0) ∈ t.grade v d}

namespace ToralGradeSpan

section Linear

variable {V : Type*} [AddCommGroup V] [Module (AlgebraicClosure k) V]

/-- A power of the residue cardinality acts invertibly on tame cyclic groups. -/
private theorem inverse_exponent {m : ℕ} (hm : 0 < m) (hm' : (m : k) ≠ 0) :
    ∃ b : ℕ, Nat.card k * b ≡ 1 [MOD m] := by
  let := Fintype.ofFinite k
  obtain ⟨n, hp, hn⟩ := FiniteField.card k (ringChar k)
  have hc : (Nat.card k).Coprime m := by
    rw [Nat.card_eq_fintype_card, hn]
    exact (hp.coprime_iff_not_dvd.mpr (fun h => hm' ((ringChar.spec k m).mpr h))).pow_left _
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hm).ne'
  refine ⟨Nat.card k ^ a, ?_⟩
  rw [← pow_succ', ← Nat.succ_eq_add_one, ← ha]
  exact Nat.ModEq.pow_totient hc

omit [Finite k] in
private theorem eigenvalue_pow {T : Module.End Ω V} {a : Ω} {X : V} {m : ℕ}
    (hT : T ^ m = 1) (he : T.HasEigenvector a X) : a ^ m = 1 := by
  apply smul_left_injective Ω he.2
  change a ^ m • X = (1 : Ω) • X
  rw [← he.pow_apply, hT, Module.End.one_apply, one_smul]

/-- If Frobenius conjugates an inertia generator to its `q`-th power,
semilinearity makes each inertia eigenspace Frobenius-stable. -/
private theorem stable {T : Module.End Ω V} {Φ : V →+ V} {m : ℕ}
    (hm : 0 < m) (hm' : (m : k) ≠ 0) (hT : T ^ m = 1)
    (hΦ : PeriodicFrobenius k Ω Φ) (hc : ∀ X, Φ (T X) = (T ^ Nat.card k) (Φ X))
    (a : Ω) (X : V) (hX : X ∈ T.eigenspace a) : Φ X ∈ T.eigenspace a := by
  by_cases h0 : X = 0
  · rw [h0, map_zero]; exact Submodule.zero_mem _
  have he : T.HasEigenvector a X := ⟨hX, h0⟩
  have ha := eigenvalue_pow hT he
  have he' : (T ^ Nat.card k) (Φ X) = a ^ Nat.card k • Φ X := by
    rw [← hc, he.apply_eq_smul, hΦ.semilinear]
  by_cases h1 : Φ X = 0
  · rw [h1]; exact Submodule.zero_mem _
  have he'' : (T ^ Nat.card k).HasEigenvector (a ^ Nat.card k) (Φ X) :=
    ⟨Module.End.mem_eigenspace_iff.mpr he', h1⟩
  obtain ⟨b, hb⟩ := inverse_exponent hm hm'
  have hb' := he''.pow_apply b
  rw [← pow_mul, ← pow_mul, pow_eq_pow_of_modEq hb hT, pow_eq_pow_of_modEq hb ha,
    pow_one, pow_one] at hb'
  exact Module.End.mem_eigenspace_iff.mpr hb'

/-- On an inertia eigenspace the rational vectors span by periodic Frobenius
 descent. The tame order makes the sum of the eigenspaces exhaustive. -/
private theorem eq_top_of_contains_fixed [FiniteDimensional Ω V]
    {T : Module.End Ω V} {Φ : V →+ V} {m : ℕ} {ζ : Ω}
    (hm : 0 < m) (hm' : (m : k) ≠ 0) (hζ : IsPrimitiveRoot ζ m) (hT : T ^ m = 1)
    (hΦ : PeriodicFrobenius k Ω Φ) (hc : ∀ X, Φ (T X) = (T ^ Nat.card k) (Φ X))
    (W : Submodule Ω V) (hW : ∀ (n : ℤ) X, T X = ζ ^ (-n) • X → Φ X = X → X ∈ W) :
    W = ⊤ := by
  have hn : (m : Ω) ≠ 0 := by
    simpa only [map_natCast, map_zero] using (algebraMap k Ω).injective.ne hm'
  have hss : T.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ m - Polynomial.C 1)
    · exact (Polynomial.separable_X_pow_sub_C (1 : Ω) hn one_ne_zero).squarefree
    · simp [hT]
  rw [eq_top_iff, ← hss.iSup_eigenspace_eq_top]
  refine iSup_le fun a => ?_
  let E := T.eigenspace a
  let U : E →+ E := {
    toFun := fun x => ⟨Φ x.val, stable hm hm' hT hΦ hc a _ x.property⟩
    map_zero' := Subtype.ext (map_zero Φ)
    map_add' := fun x y => Subtype.ext (map_add Φ _ _) }
  have hU : PeriodicFrobenius k Ω U := by
    refine ⟨fun c x => Subtype.ext (hΦ.semilinear c x.val), fun x => ?_⟩
    obtain ⟨n, hp, he⟩ := hΦ.periodic x.val
    have hv (j : ℕ) : (U^[j] x).val = Φ^[j] x.val := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Φ]; exact congrArg Φ ih
    exact ⟨n, hp, Subtype.ext ((hv n).trans he)⟩
  have hh : ⊤ ≤ W.comap E.subtype := by
    rw [← hU.span_fixed]
    apply Submodule.span_le.mpr
    intro x hx
    change x.val ∈ W
    by_cases h0 : x.val = 0
    · rw [h0]; exact W.zero_mem
    have he : T.HasEigenvector a x.val := ⟨x.property, h0⟩
    have ha := eigenvalue_pow hT he
    let : NeZero m := ⟨hm.ne'⟩
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one ha
    apply hW (-(j : ℤ)) x.val _ (congrArg Subtype.val (show U x = x from hx))
    rw [neg_neg, zpow_natCast, hj]
    exact he.apply_eq_smul
  exact fun x hx => hh (show (⟨x, hx⟩ : E) ∈ (⊤ : Submodule Ω E) from trivial)

end Linear

omit [Finite k] in
private theorem finite_toral : FiniteDimensional Ω (ToralPoint D Ω) := by
  let b := Module.finBasis ℤ D.X
  let f : ToralPoint D Ω →ₗ[Ω] (Fin (Module.finrank ℤ D.X) → Ω) :=
    { toFun := fun X i => X (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f (fun _ _ h => b.ext (fun i => congrFun h i))

private def inertia (t : Transport R k) (τ : TameOperator k) : Module.End Ω (ToralPoint D Ω) where
  toFun X := X.comp (t.weight τ).symm.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite k] in
private theorem act_pow (t : Transport R k) (v : ToralPoint D ℚ) (τ : TameOperator k)
    (X : ToralPoint D Ω) (n : ℕ) :
    (t.act v τ)^[n] (X, 0) = ((inertia t τ ^ n) X, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    exact Prod.ext rfl (funext fun _ => mul_zero _)

private def twist (t : Transport R k) : ToralPoint D Ω →+ ToralPoint D Ω :=
  toralTwist (arithmeticFrobenius k) (t.weight (frobeniusOperator k)).symm

private theorem frobenius_toral (t : Transport R k) (X : ToralPoint D Ω) :
    t.frobenius (frobeniusOperator k) (X, 0) = (twist t X, 0) := by
  refine Prod.ext rfl (funext fun a => ?_)
  simp [Transport.frobenius]

/-- Each vector returns after some power of Frobenius. A finite extension
contains all its coordinates, and the weight automorphism has finite order. -/
private theorem periodic (ht : C.Realizes t) : PeriodicFrobenius k Ω (twist t) := by
  let w := (t.weight (frobeniusOperator k)).symm
  refine ⟨fun a X => ?_, fun X => ?_⟩
  · change toralTwist (arithmeticFrobenius k) w (a • X) = _
    rw [toralTwist.smul, TransportGeneration.arithmeticFrobenius_apply]
    rfl
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  have hw : w ∈ H := H.inv_mem (show t.weight (frobeniusOperator k) ∈ (H : Set _) by
    rw [hH]; exact Set.mem_range_self _)
  let E := X.valueField k
  let l := Module.finrank k E
  let n := l * Nat.card H
  have hn : 0 < n := Nat.mul_pos (Module.finrank_pos (R := k) (M := E)) Nat.card_pos
  have hw' : w ^ n = 1 := by
    have he : w ^ Nat.card H = 1 := by
      have hh := congrArg H.subtype (pow_card_eq_one' (x := (⟨w, hw⟩ : H)))
      rw [map_pow, map_one] at hh
      exact hh
    rw [show n = Nat.card H * l from Nat.mul_comm _ _, pow_mul, he, one_pow]
  have hfix : arithmeticFrobenius k ^ n ∈ E.fixingSubgroup := by
    rw [show n = l * Nat.card H from rfl, pow_mul]
    exact E.fixingSubgroup.pow_mem (arithmeticFrobenius_pow_finrank_mem_fixingSubgroup E) _
  have hiter (j : ℕ) : (twist t)^[j] X = (toralTwist (arithmeticFrobenius k) w ^ j) X := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
  refine ⟨n, hn, ?_⟩
  rw [hiter]
  apply LinearMap.ext
  intro χ
  rw [toralTwist.pow_apply, hw']
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mp hfix _ (X.mem_valueField k χ)

open SpecialTame in
/-- Remove a rational invariant direction by averaging the weight orbit.
Only the resulting auxiliary position has to have tame root values. -/
private theorem tame_position (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (ht : C.Realizes t) (hv : t.Position v) :
    ∃ v' : ToralPoint D ℚ, t.Position v' ∧ ∀ a : R, ¬ ringChar k ∣ (v' (D.datum.root a)).den := by
  obtain ⟨f⟩ := coordinatesStatement ht
  obtain ⟨e, -, he, hshift, -, -⟩ := denominatorStatement ht f
  have hs : ∀ τ a, Tame (ringChar k) (t.shift τ a) := fun τ a => by
    obtain ⟨n, hn⟩ := hshift τ a
    exact ⟨e, he, n, hn⟩
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let := Fintype.ofFinite H
  have hcard : ¬ ringChar k ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact not_dvd_card_of_lattice hp.1 (by have := hp.2.1; omega) H.subtype Subtype.val_injective
  obtain ⟨u, hu, htame⟩ := exists_average hp.1 t hv H hH hs
  have hne : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨v - (Fintype.card H : ℚ)⁻¹ • u, fun τ a => ?_, fun a => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← t.root, hu]
    have ha := hv τ a
    rw [← t.root] at ha
    linarith
  · apply Tame.not_dvd_den
    apply Tame.of_natCast_mul hp.1 hcard
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ hne]
    exact htame a

end ToralGradeSpan

open ToralGradeSpan in
/-- The purely toral vectors of the rational grades at tame depths span
all toral coordinates over the algebraic closure of the residue field. -/
theorem Transport.toralGradeSpan_eq_top (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (ht : C.Realizes t) (hv : t.Position v) :
    t.toralGradeSpan v = ⊤ := by
  obtain ⟨w, hw, htame⟩ := tame_position hp hr ht hv
  obtain ⟨τ, _, m, ζ, hm, hm', hζ, hτ, -, hmul, hord, -, hgen, -, -, hc, -⟩ :=
    transportGeneration ht hw htame
  let := finite_toral (D := D) (k := k)
  have hT : inertia t τ ^ m = 1 := by
    apply LinearMap.ext
    intro X
    have h := act_pow t w τ X m
    rw [hord, id_eq] at h
    exact congrArg Prod.fst h.symm
  refine eq_top_of_contains_fixed hm hm' hζ hT (periodic ht) ?_ _ ?_
  · intro X
    have h := hc (X, 0)
    rw [show t.act w τ (X, 0) = (inertia t τ X, 0) from
      Prod.ext rfl (funext fun _ => mul_zero _), frobenius_toral, frobenius_toral, act_pow] at h
    exact congrArg Prod.fst h
  · intro n X hX hF
    let d := (n : ℚ) / m
    have hdm : d * m = n := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
    have hd : ¬ ringChar k ∣ d.den := fun h =>
      hm' ((ringChar.spec k m).mpr (h.trans (TransportGeneration.den_dvd_of_mul_eq hdm).1))
    have hgr : (X, 0) ∈ t.geometricGrade w d := by
      apply (Transport.mem_geometricGrade_iff_act_eq htame hm' hτ hmul hgen hdm _).mpr
      refine Prod.ext hX ?_
      change (t.act w τ (X, 0)).2 = ζ ^ (-n) • (0 : R → Ω)
      rw [smul_zero]
      exact funext fun _ => mul_zero _
    have hrat := frobeniusGradeStatement ht hw d (X, 0) hgr (by rw [frobenius_toral, hF])
    refine Submodule.subset_span ⟨d, hd, fun h => absurd h hd, fun _ _ => rfl,
      hrat.2.2.1, fun τ' a => ?_⟩
    simp

local instance splitToralAffine {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k Ω)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k Ω))
  infer_instance

omit [Finite k] in
private theorem exists_regular (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) : ∃ X : ToralPoint D Ω, ToralRegular X := by
  let l (a : D.I) : Module.Dual Ω (ToralPoint D Ω) :=
    { toFun := fun X => X (D.datum.root a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Dual.exists_forall_ne_zero_of_forall_exists l
  intro a
  let b : (Set.univ : Set D.I) := ⟨a, Set.mem_univ _⟩
  refine ⟨toralCoroot Ω b, ?_⟩
  change toralCoroot Ω b (D.datum.root b) ≠ 0
  rw [toralCoroot_apply, RootPairing.root_coroot_two]
  exact_mod_cast two_ne_zero_bar hp hr b

/-- A geometric point of a split chart fixing every purely toral rational
grade vector at every tame depth already belongs to the split torus. -/
theorem SplitChart.exists_point_of_fixes_toral_grades (S : SplitChart R k)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : t.Position v) (g : GeometricLie.Points Ω S.G)
    (hg : ∀ d : ℚ, ¬ ringChar k ∣ d.den → ∀ z : t.grade v d, z.val.2 = 0 →
      adjoint S.G Ω g (S.expand z.val) = S.expand z.val) : ∃ z, g = S.point z := by
  obtain ⟨X, hreg⟩ := exists_regular hp hr
  have hfix : adjoint S.G Ω g (S.expand (X, 0)) = S.expand (X, 0) := by
    have hspan : X ∈ t.toralGradeSpan v := by
      rw [Transport.toralGradeSpan_eq_top hp hr ht hv]; trivial
    unfold Transport.toralGradeSpan at hspan
    clear hreg
    induction hspan using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨d, hd, hz⟩ := hY
      exact hg d hd ⟨(Y, 0), hz⟩ rfl
    | zero => rw [show ((0 : ToralPoint D Ω), (0 : R → Ω)) = 0 from rfl, map_zero, map_zero]
    | add Y Z _ _ hY hZ =>
      rw [show (Y + Z, (0 : R → Ω)) = (Y, 0) + (Z, 0) from Prod.ext rfl (zero_add _).symm,
        map_add, map_add, hY, hZ]
    | smul c Y _ hY =>
      rw [show (c • Y, (0 : R → Ω)) = c • (Y, 0) from Prod.ext rfl (smul_zero _).symm,
        map_smul, map_smul, hY]
  obtain ⟨ξ, hx, he⟩ := S.toral X
  let g' := (Lie.affineBaseChangeEquiv k Ω S.G Ω).symm g
  have hg' : adjoint _ Ω g' (toralVector S.p.toSplitPinning ξ) = toralVector S.p.toSplitPinning ξ := by
    apply (Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω).injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, ← he, show Lie.affineBaseChangeEquiv k Ω S.G Ω g' = g
      from MulEquiv.apply_symm_apply _ _]
    exact hfix
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp
    (GeometricLie.mem_range_of_toralVector_fixed S.p.toSplitPinning
      (weyl_isUnit_of_good_bar S.L hp hr) hx (S.L.unit_discriminant hreg) hg')
  refine ⟨z, ?_⟩
  unfold SplitChart.point
  rw [hz]
  exact (MulEquiv.apply_symm_apply _ _).symm

end Langlands.Endoscopy.Weighted.Facet
