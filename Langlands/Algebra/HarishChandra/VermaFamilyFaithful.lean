import Langlands.Algebra.DerivationStablePolynomialRestriction
import Langlands.Algebra.HarishChandra.CartanVermaCenter
import Langlands.Algebra.InvariantPolynomialRestriction
import Langlands.Algebra.OrderedMonomialBasis

/-! # Faithfulness of the family of Verma modules -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open Langlands.Algebra.UniversalEnveloping MvPolynomial Finsupp

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

open scoped Classical in
private def rootDegree (B : SortedWeightBasis H X) (i : Fin B.n) : ℕ :=
  if B.w i = 0 then 0 else 1

private theorem weight_rootDegree_eq_zero_iff (B : SortedWeightBasis H X)
    (e : Fin B.n →₀ ℕ) :
    weight (rootDegree B) e = 0 ↔
      ∀ i, e i ≠ 0 → realWeight B.w X i = 0 := by
  rw [weight_eq_sum, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, nsmul_eq_mul]
  constructor
  · intro h i hi
    have hz := (Nat.mul_eq_zero.mp (h i)).resolve_left hi
    apply (B.realWeight_eq_zero_iff i).mpr
    by_contra hn
    simp [rootDegree, hn] at hz
  · intro h i
    by_cases hi : e i = 0
    · simp [hi]
    · simp [rootDegree, (B.realWeight_eq_zero_iff i).mp (h i hi)]

private def pbwPolynomial (B : SortedWeightBasis H X) : U →ₗ[ℂ] MvPolynomial (Fin B.n) ℂ :=
  (pbwMonomialBasis B.b).constr ℂ fun e => monomial e 1

private theorem coeff_pbwPolynomial (B : SortedWeightBasis H X) (u : U) (e : Fin B.n →₀ ℕ) :
    (pbwPolynomial B u).coeff e = (pbwMonomialBasis B.b).repr u e := by
  have h : (lcoeff ℂ e).comp (pbwPolynomial B) = (pbwMonomialBasis B.b).coord e := by
    apply (pbwMonomialBasis B.b).ext
    intro a
    by_cases ha : a = e
    · subst a
      simp [pbwPolynomial, Module.Basis.constr_basis, Module.Basis.coord_apply,
        Module.Basis.repr_self, coeff_monomial]
    · simp [pbwPolynomial, Module.Basis.constr_basis, Module.Basis.coord_apply,
        Module.Basis.repr_self, coeff_monomial, ha, Ne.symm ha]
  exact LinearMap.congr_fun h u

private theorem cartanComponent_pbwPolynomial_eq_zero (hC : IsSplitCartan H)
    (B : SortedWeightBasis H X) {u : U} (hu : ∀ lam, u ∈ vermaIdeal H X lam) :
    weightedHomogeneousComponent (rootDegree B) 0 (pbwPolynomial B u) = 0 := by
  classical
  apply MvPolynomial.funext
  intro c
  let lam : H →ₗ[ℂ] ℂ := (B.b.constr ℂ c).comp H.toSubmodule.subtype
  have hParam (i : Fin B.n) (hi : realWeight B.w X i = 0) : B.param lam i = c i := by
    simp only [SortedWeightBasis.param, (B.zero i hi).1, dite_true, lam, LinearMap.comp_apply]
    exact Module.Basis.constr_basis _ _ _ _
  let coord := (orderedPBWBasisOf B.b).coord 0
  have hEval :
      (aeval c).toLinearMap.comp ((weightedHomogeneousComponent (rootDegree B) 0).comp
        (pbwPolynomial B)) = coord.comp (vermaProjection B.b B.w X (B.param lam)) := by
    apply (pbwMonomialBasis B.b).ext
    intro e
    have hMonomial : pbwMonomialBasis B.b e = orderedPBWMonomial B.b e := by
      rw [pbwMonomialBasis_apply, Langlands.Archimedean.Kostant.orderedMonomial,
        LieWeightProjection.word_expand_map, orderedPBWMonomial, List.map_ofFn]
      rfl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, pbwPolynomial,
      Module.Basis.constr_basis]
    rw [hMonomial]
    by_cases he : weight (rootDegree B) e = 0
    · have hZeros := (weight_rootDegree_eq_zero_iff B e).mp he
      rw [(isWeightedHomogeneous_monomial _ e (1 : ℂ) he).weightedHomogeneousComponent_same,
        vermaProjection_monomial_eq B.b B.w X _ _ hZeros,
        Algebra.algebraMap_eq_smul_one, map_smul, aeval_monomial,
        map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
      have hCoord : coord (1 : U) = 1 := by
        rw [← orderedPBWMonomial_zero B.b, ← orderedPBWBasisOf_apply]
        simp only [coord, Module.Basis.coord_apply, Module.Basis.repr_self]
        exact Finsupp.single_eq_same
      rw [hCoord, smul_eq_mul, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : e i = 0
      · simp [hi]
      · rw [ite_eq_left (hZeros i hi), hParam i (hZeros i hi)]
    · rw [(isWeightedHomogeneous_monomial _ e (1 : ℂ) rfl).weightedHomogeneousComponent_ne _
          (Ne.symm he), map_zero,
        vermaProjection_monomial, vermaProjectionValue]
      by_cases hpos : ∃ i, e i ≠ 0 ∧ 0 < realWeight B.w X i
      · rw [ite_eq_left hpos, map_zero]
      · rw [ite_eq_right hpos, map_smul, ← orderedPBWBasisOf_apply]
        have hSome := mt (weight_rootDegree_eq_zero_iff B e).mpr he
        push Not at hSome
        obtain ⟨i, hi, hwi⟩ := hSome
        have hneg : realWeight B.w X i < 0 :=
          lt_of_le_of_ne (le_of_not_gt fun h => hpos ⟨i, hi, h⟩) hwi
        have hExp : (fun j => if realWeight B.w X j < 0 then e j else 0) ≠ 0 := by
          intro h
          exact hi (by simpa [hneg] using congrFun h i)
        simp [coord, Module.Basis.coord_apply, Module.Basis.repr_self, Ne.symm hExp]
  have hProjection : vermaProjection B.b B.w X (B.param lam) u = 0 :=
    vermaProjection_eq_zero_of_mem_basisVermaIdeal B.b B.w B.lie_eq X _ B.zero B.antitone
      (by rw [B.basisVermaIdeal_eq hC.isLieAbelian]; exact hu lam)
  have he := LinearMap.congr_fun hEval u
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_eq_eval,
    hProjection, map_zero] using he

private theorem eq_zero_of_forall_mul_mem_vermaIdeal [FiniteDimensional ℂ L]
    (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (u : U) (hu : ∀ lam y, y * u ∈ vermaIdeal H X lam) : u = 0 := by
  classical
  obtain ⟨B⟩ := hC.nonempty_sortedWeightBasis hX
  by_contra hu0
  let coeffs := (pbwMonomialBasis B.b).repr u
  have hNonempty : coeffs.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hu0 ((pbwMonomialBasis B.b).repr.injective (h.trans (map_zero _).symm))
  let d := coeffs.support.sup Finsupp.degree
  obtain ⟨e, he, hd⟩ := Finset.exists_mem_eq_sup _ hNonempty Finsupp.degree
  have hFiltration : u ∈ degreeFiltration ℂ L d := by
    rw [← (pbwMonomialBasis B.b).linearCombination_repr u, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    rw [pbwMonomialBasis_apply]
    apply degreeFiltration_mono ℂ L (Finset.le_sup ha)
    exact Langlands.Archimedean.Kostant.orderedMonomial_mem_degreeFiltration ℂ L B.b
      (List.nodup_ofFn.mpr Function.injective_id) (fun i => List.mem_ofFn.mpr ⟨i, rfl⟩) a
  let P (p : MvPolynomial (Fin B.n) ℂ) :=
    ∃ a : U, a ∈ degreeFiltration ℂ L d ∧ (∀ lam y, y * a ∈ vermaIdeal H X lam) ∧
      pbwSymbol B.b d a = p
  have hzero (p : MvPolynomial (Fin B.n) ℂ) (hp : P p) :
      weightedHomogeneousComponent (rootDegree B) 0 p = 0 := by
    obtain ⟨a, _, ha, rfl⟩ := hp
    have hCartan := cartanComponent_pbwPolynomial_eq_zero hC B
      (fun lam => by simpa only [one_mul] using ha lam 1)
    ext m
    rw [coeff_weightedHomogeneousComponent, pbwSymbol_coeff]
    by_cases hm : weight (rootDegree B) m = 0
    · have hh := congrArg (fun q : MvPolynomial (Fin B.n) ℂ => q.coeff m) hCartan
      rw [coeff_weightedHomogeneousComponent, ite_eq_left hm, coeff_pbwPolynomial,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hh
      simp [hm, hh]
    · simp [hm]
  have hTop : pbwSymbol B.b d u = 0 := by
    apply InvariantPolynomialRestriction.eq_zero_of_derivation_stable_restriction
      (rootDegree B) (fun i => by simp [rootDegree, apply_ite (· ≤ 1)]) P hzero
      _ _ ⟨u, hFiltration, hu, rfl⟩
    intro p hp i hi
    obtain ⟨a, haFiltration, ha, rfl⟩ := hp
    have hi' : B.w i ≠ 0 := by simpa [rootDegree] using hi
    obtain ⟨x, hx, hxOther⟩ := exists_transverse_weight_bracket B.b B.w B.mem hC B.line i hi'
    let D := pbwCoadjointDerivation B.b x
    let A := weightedHomogeneousComponent (rootDegree B) 0 (pbwLinearPolynomial B.b ⁅x, B.b i⁆)
    refine ⟨D, A, hx, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_, ?_⟩
    · refine ⟨ι x * a - a * ι x,
        commutator_degreeOne_mem ℂ L (generator_mem_degreeOne ℂ L x) haFiltration, ?_,
        pbwSymbol_commutator B.b x haFiltration⟩
      intro lam y
      rw [mul_sub, ← mul_assoc, ← mul_assoc]
      exact (vermaIdeal H X lam).sub_mem (ha lam _) (vermaIdeal_mul_mem X lam (ha lam y) _)
    · intro j hj
      change weightedHomogeneousComponent (rootDegree B) 0
        (pbwCoadjointDerivation B.b x (MvPolynomial.X j)) = _
      rw [pbwCoadjointDerivation_X]
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl]
      · rw [ite_eq_right hji]
        exact hxOther j (by simpa [rootDegree] using hj) hji
  have hCoeff := congrArg (fun p : MvPolynomial (Fin B.n) ℂ => p.coeff e) hTop
  rw [pbwSymbol_coeff, ite_eq_left hd.symm, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hCoeff
  exact (Finsupp.mem_support_iff.mp he) hCoeff

/-- For a fixed real-regular chamber of a split Cartan, the left actions on the Verma
modules of all highest weights have zero common kernel. -/
theorem eq_zero_of_forall_highestWeightVermaAction_eq_zero [FiniteDimensional ℂ L]
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (u : U)
    (hu : ∀ ν, highestWeightVermaAction H X ν u = 0) : u = 0 := by
  have h : (vermaAntipode u).unop = 0 := by
    apply eq_zero_of_forall_mul_mem_vermaIdeal hC hX
    intro lam y
    have hc := LinearMap.congr_fun (hu (-lam)) ((vermaIdeal H X (-(-lam))).mkQ y)
    rw [highestWeightVermaAction_apply_mk, LinearMap.zero_apply] at hc
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, neg_neg] at hc
  have hu' := vermaAntipode_unop_involutive u
  change (vermaAntipode (vermaAntipode u).unop).unop = u at hu'
  rw [h, map_zero, MulOpposite.unop_zero] at hu'
  exact hu'.symm

/-- The ideal annihilating the Verma modules for all highest weights in one chamber. -/
def vermaFamilyAnnihilator (H : LieSubalgebra ℂ L) (X : H) : Ideal U :=
  ⨅ ν : H →ₗ[ℂ] ℂ, RingHom.ker (highestWeightVermaAction H X ν).toRingHom

theorem vermaFamilyAnnihilator_eq_bot [FiniteDimensional ℂ L]
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) :
    vermaFamilyAnnihilator H X = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro u hu
  apply Ideal.mem_bot.mpr
  apply eq_zero_of_forall_highestWeightVermaAction_eq_zero hC hX u
  intro ν
  exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp hu ν)

end Langlands.Algebra.HarishChandra
