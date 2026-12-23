import Langlands.Endoscopy.Weighted.AssociatedExponential
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues
import Langlands.GroupScheme.Lie.PrimePowerCentralizer
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.Geometry.Building.KPParahoricContractionProof
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Contracting an eigenvector of an inner derivation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

namespace EigenvectorContraction

section Arithmetic

variable {K : Type*} [Field K] {a m n : ℕ}

private theorem clear_coefficients (c : Fin a → ℚ) :
    ∃ z : Fin a → ℤ, ∀ t, ((∏ s, (c s).den : ℕ) : ℚ) * c t = z t := by
  have h (t : Fin a) : (c t).den ∣ ∏ s, (c s).den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  choose b hb using h
  refine ⟨fun t => b t * (c t).num, fun t => ?_⟩
  rw [hb t, Nat.cast_mul, mul_comm _ (b t : ℚ), mul_assoc, Rat.den_mul_eq_num]
  push_cast
  rfl

/-- A rational number passing the affine test vanishes if a multiple by a
prime-to-characteristic denominator is an integer vanishing in the field. -/
private theorem zero_of_multiple {x : ℚ} (hx : ZeroOrPrimeUnit (ringChar K) x)
    {d : ℕ} (hd : (d : K) ≠ 0) {z : ℤ} (hz : (d : ℚ) * x = z) (hz' : (z : K) = 0) :
    x = 0 := by
  rcases hx with h | ⟨hn, -⟩
  · exact h
  have he : (d : ℤ) * x.num = z * x.den := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num, ← mul_assoc, hz]
  have heK := congrArg (Int.cast : ℤ → K) he
  push_cast at heK
  rw [hz', zero_mul] at heK
  have hnK := (mul_eq_zero.mp heK).resolve_left hd
  have hdvd := (CharP.intCast_eq_zero_iff K (ringChar K) _).mp hnK
  exact False.elim (hn (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd))

variable (R : RootDatum (Fin m) (Fin n → ℤ) (Fin n → ℤ))

/-- An integral relation on the rows of the pairing matrix holds in the
character lattice, by anisotropy on the root span. -/
private theorem integral_relation {i : Fin a → Fin m} {j : Fin m} {c : Fin a → ℚ}
    (hc : ∑ t, c t • corootValues R (i t) = corootValues R j)
    {d : ℕ} {z : Fin a → ℤ} (hz : ∀ t, (d : ℚ) * c t = z t) :
    ∑ t, z t • R.root (i t) = (d : ℤ) • R.root j := by
  apply sub_eq_zero.mp
  apply R.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
  · exact sub_mem (Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i t, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  rw [RootPairing.rootForm_apply_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  suffices h : R.coroot' k (∑ t, z t • R.root (i t) - (d : ℤ) • R.root j) = 0 by
    rw [h, mul_zero]
  change R.toLinearMap _ (R.coroot k) = 0
  simp only [map_sub, map_sum, LinearMap.sum_apply, LinearMap.sub_apply, map_zsmul,
    LinearMap.smul_apply, RootPairing.root_coroot_eq_pairing, smul_eq_mul, sub_eq_zero]
  apply Int.cast_injective (α := ℚ)
  push_cast
  have h := congrFun hc k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, corootValues] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [← mul_assoc, hz]

/-- A common nonzero differential forces rational expansions of these roots
in an independent subfamily to be affine. -/
private theorem sum_eq_one (ht : RootPrimeTests (ringChar K) R)
    (v : (Fin n → ℤ) →+ K) {b : K} (hb : b ≠ 0)
    {i : Fin a → Fin m} (hi : LinearIndependent ℚ (corootValues R ∘ i))
    (hvi : ∀ t, v (R.root (i t)) = b) {j : Fin m} (hvj : v (R.root j) = b)
    {c : Fin a → ℚ} (hc : ∑ t, c t • corootValues R (i t) = corootValues R j) :
    ∑ t, c t = 1 := by
  obtain ⟨hden, hunit⟩ := ht.1 a i hi c
  have hden' := hden fun k => ⟨R.pairing j k, by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, corootValues] using congrFun hc k⟩
  let d := ∏ t, (c t).den
  have hd : (d : K) ≠ 0 := by
    rw [show d = ∏ t, (c t).den from rfl, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (CharP.cast_eq_zero_iff K (ringChar K) _).not.mpr
      (hden' t)
  obtain ⟨z, hz⟩ := clear_coefficients c
  have hrel := congrArg v (integral_relation R hc hz)
  simp only [map_sum, map_zsmul, hvi, hvj] at hrel
  simp only [zsmul_eq_mul, ← Finset.sum_mul] at hrel
  apply Eq.symm
  apply sub_eq_zero.mp
  apply zero_of_multiple (hunit ⟨j, hc⟩) hd (z := (d : ℤ) - ∑ t, z t)
  · rw [mul_sub, mul_one, Finset.mul_sum]
    push_cast
    simp only [d, hz]
  · rw [Int.cast_sub, sub_eq_zero, Int.cast_sum]
    exact (mul_right_cancel₀ hb hrel).symm

/-- Extend the constant assignment on an independent family of rows. -/
private theorem unit_on_fibre (ht : RootPrimeTests (ringChar K) R)
    (v : (Fin n → ℤ) →+ K) {b : K} (hb : b ≠ 0) :
    ∃ w : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ j, v (R.root j) = b → w (corootValues R j) = 1 := by
  classical
  let S := {j | v (R.root j) = b}
  let u : S → Fin m → ℚ := fun j => corootValues R j
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ u
  have : Finite κ := Finite.of_injective f hf
  let e := (Finite.equivFin κ).symm
  let i : Fin (Nat.card κ) → Fin m := fun t => f (e t)
  have hli : LinearIndependent ℚ (corootValues R ∘ i) := hi.comp e e.injective
  let B := Module.Basis.span hli
  obtain ⟨w, hw⟩ := (B.constr ℚ (fun _ => (1 : ℚ))).exists_extend
  have hw' (t) : w (corootValues R (i t)) = 1 := by
    have h := LinearMap.congr_fun hw (B t)
    rw [Module.Basis.constr_basis] at h
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, B, Module.Basis.coe_span_apply]
      using! h
  refine ⟨w, fun j hj => ?_⟩
  have hj' : corootValues R j ∈ Submodule.span ℚ (Set.range (corootValues R ∘ i)) := by
    change u ⟨j, hj⟩ ∈ Submodule.span ℚ (Set.range ((u ∘ f) ∘ e))
    rw [e.surjective.range_comp, hs]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hj'
  rw [← hc, map_sum]
  simp only [map_smul, Function.comp_apply, hw', smul_eq_mul, mul_one]
  exact sum_eq_one R ht v hb hli (fun t => (f (e t)).property) hj hc

/-- Clearing the denominators of the functional gives an integral combination
of coroots with positive pairing on the chosen roots. -/
private theorem positive_coweight (ht : RootPrimeTests (ringChar K) R)
    (v : (Fin n → ℤ) →+ K) {b : K} (hb : b ≠ 0) :
    ∃ y : Fin n → ℤ, ∀ j, v (R.root j) = b → 0 < R.toLinearMap (R.root j) y := by
  obtain ⟨w, hw⟩ := unit_on_fibre R ht v hb
  let c := fun k => w (Pi.basisFun ℚ (Fin m) k)
  let d := ∏ k, (c k).den
  have hd : 0 < d := Finset.prod_pos fun k _ => (c k).den_pos
  obtain ⟨z, hz⟩ := clear_coefficients c
  refine ⟨∑ k, z k • R.coroot k, fun j hj => ?_⟩
  have h : ∑ k, (R.pairing j k : ℚ) * c k = 1 := by
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, corootValues, c] using
      (congrArg w ((Pi.basisFun ℚ (Fin m)).sum_repr (corootValues R j))).trans (hw j hj)
  have hpair : R.toLinearMap (R.root j) (∑ k, z k • R.coroot k) = (d : ℤ) := by
    rw [map_sum]
    simp only [map_zsmul, RootPairing.root_coroot_eq_pairing, smul_eq_mul]
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc
      _ = (d : ℚ) * ∑ k, (R.pairing j k : ℚ) * c k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm (R.pairing j k : ℚ), ← mul_assoc, hz]
      _ = _ := by rw [h, mul_one]
  rw [hpair]
  exact_mod_cast hd

/-- Apply the two arithmetic tests in finite coordinates, then transport
the coweight to the original lattice. -/
theorem exists_positive_coweight {I M L : Type*} [Finite I] [AddCommGroup M] [AddCommGroup L]
    (P : RootDatum I M L) {N : ℕ} (hN : WaldspurgerGood N (ringChar K)) (hn : n ≤ N)
    (f : M ≃ₗ[ℤ] (Fin n → ℤ)) (v : M →+ K) {b : K} (hb : b ≠ 0) :
    ∃ y : L, ∀ j, v (P.root j) = b → 0 < P.toLinearMap (P.root j) y := by
  let e := Finite.equivFin I
  let g : L ≃ₗ[ℤ] (Fin n → ℤ) :=
    P.flip.toPerfPair.trans (f.symm.dualMap.trans (Pi.basisFun ℤ (Fin n)).dualBasis.equivFun)
  let Q := P.map e f g
  obtain ⟨y, hy⟩ := positive_coweight Q (hN.2.2 _ n hn Q) (v.comp f.symm.toAddMonoidHom) hb
  refine ⟨g.symm y, fun j hj => ?_⟩
  have hroot : Q.root (e j) = f (P.root j) := by
    change f (P.root (e.symm (e j))) = _
    rw [e.symm_apply_apply]
  have h := hy (e j) (by rw [hroot]; simpa using hj)
  rw [hroot] at h
  change 0 < P.toLinearMap (f.symm (f (P.root j))) (g.symm y) at h
  rwa [f.symm_apply_apply] at h

end Arithmetic

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of K))}

/-- Prime powers of a Lie element have the corresponding powers of its
adjoint eigenvalues on the same vectors. -/
private theorem prime_power_eigenvalue [LocallyOfFiniteType H.X.hom]
    {D X : Additive (lieKernel H K)} {b : K} (h : ⁅D, X⁆ = b • X)
    (p r : ℕ) [Fact p.Prime] [CharP K p] :
    ⁅Additive.ofMul (primePowerKernel H D.toMul p r), X⁆ = b ^ (p ^ r) • X := by
  let C := finiteCoordinates H
  let e := C.equiv (.of (CommRingCat.of K) K)
  have hbr (Y : Additive (lieKernel H K)) :
      adjointDifferentialFamily C Y (e X) = e ⁅Y, X⁆ :=
    adjointDifferentialLieHom_apply_bracket C Y X
  have hpow (n : ℕ) : (adjointDifferentialFamily C D ^ n) (e X) = b ^ n • e X := by
    induction n with
    | zero => rw [pow_zero, Module.End.one_apply, pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hbr, h, map_smul, smul_smul, pow_succ]
  apply e.injective
  rw [← hbr, adjointDifferentialFamily_primePowerKernel, ofMul_toMul, hpow, map_smul]

/-- Every root with a prescribed nonzero differential on `Y` pairs positively
with a single cocharacter of the split maximal torus. -/
private theorem positive_on_roots (hH : IsConnectedReductive H)
    {N : ℕ} (hN : WaldspurgerGood N (ringChar K)) (hr : splitRank H ≤ (N : ℕ∞))
    (i : T.toGrp ⟶ H) (hi : IsMaximalTorus i) (hs : IsSplitTorus T.toGrp)
    (Y : lieKernel T.toGrp K) {b : K} (hb : b ≠ 0) :
    ∃ y : cocharacterLattice T, ∀ χ ∈ roots i, LocalExp.tangentValue Y χ = b →
      0 < latticePairing T χ y := by
  obtain ⟨J, hJ, P, hP, -⟩ := rootDatumExistence K H hH T hs i hi
  have hsub : IsSplitSubtorus i := ⟨hs, hi.2.1⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := hs
  have hcard : (Nat.card I : ℕ∞) ≤ N := (hsub.card_le_splitRank I e).trans hr
  have hn : Nat.card I ≤ N := by exact_mod_cast hcard
  let eT : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eL : characterLattice T ≃+ (I → ℤ) :=
    (characterLattice.congr eT).trans (splitTorus.characterLatticeEquiv K I)
  let f : characterLattice T ≃ₗ[ℤ] (Fin (Nat.card I) → ℤ) :=
    eL.toIntLinearEquiv.trans (LinearEquiv.funCongrLeft ℤ ℤ (Finite.equivFin I).symm)
  obtain ⟨y, hy⟩ := exists_positive_coweight P hN hn f (LocalExp.tangentValue Y) hb
  refine ⟨y, fun χ hχ => ?_⟩
  rw [← hP.2.1] at hχ
  obtain ⟨j, rfl⟩ := hχ
  rw [← hP.1]
  exact hy j

/-- Compare the two expressions for the bracket in each summand of the
split torus decomposition. The zero character cannot occur. -/
private theorem mem_positive_of_toral [LocallyOfFiniteType H.X.hom]
    (i : T.toGrp ⟶ H) (hs : IsSplitTorus T.toGrp) (Y : lieKernel T.toGrp K)
    {b : K} (hb : b ≠ 0) (y : cocharacterLattice T)
    (hy : ∀ χ ∈ roots i, LocalExp.tangentValue Y χ = b → 0 < latticePairing T χ y)
    (X : Additive (lieKernel H K)) (hX : ⁅Additive.ofMul (targetMap i K Y), X⁆ = b • X) :
    X ∈ Geometry.Building.cocharacterPositiveLie (CommGroupScheme.groupHom y ≫ i) := by
  classical
  let W := weightSpace i
  let v := LocalExp.tangentValue Y
  let D := Additive.ofMul (targetMap i K Y)
  have hI := isInternal_weightSpace_of_isSplitTorus K H T hs i
  have htop : X ∈ ⨆ χ, W χ := hI.submodule_iSup_eq_top.ge Submodule.mem_top
  obtain ⟨f, hf, hfSum⟩ := (Submodule.mem_iSup_iff_exists_finsupp W X).mp htop
  have hSum : ∑ χ ∈ f.support, f χ = X := hfSum
  have he (χ : characterLattice T) : ⁅D, f χ⁆ = v χ • f χ := by
    let C := finiteCoordinates H
    apply (C.equiv (.of (CommRingCat.of K) K)).injective
    rw [← adjointDifferentialLieHom_apply_bracket C, map_smul]
    exact adjointDifferentialFamily_targetMap_of_mem_weightSpace C i (hf χ) Y
  have hcoef : ∑ χ ∈ f.support, v χ • f χ = ∑ χ ∈ f.support, b • f χ := by
    calc
      _ = ∑ χ ∈ f.support, ⁅D, f χ⁆ := Finset.sum_congr rfl fun χ _ => (he χ).symm
      _ = ⁅D, X⁆ := by rw [← lie_sum, hSum]
      _ = b • X := hX
      _ = _ := by rw [← Finset.smul_sum, hSum]
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq W).mp hI.submodule_iSupIndep f.support
    (fun χ => v χ • f χ) (fun χ => b • f χ)
    (fun χ _ => ⟨(W χ).smul_mem _ (hf χ), (W χ).smul_mem _ (hf χ)⟩) hcoef
  rw [Geometry.Building.cocharacterPositiveLie_eq_iSup_succ, iSup_nat_succ_weightSpace_cocharacter hs,
    ← hSum]
  refine Submodule.sum_mem _ fun χ hχ => ?_
  have hne := Finsupp.mem_support_iff.mp hχ
  have : Module.IsTorsionFree K (Additive (lieKernel H K)) := DivisionSemiring.to_moduleIsTorsionFree
  have hv : v χ = b := smul_left_injective (R := K) (M := Additive (lieKernel H K)) hne (heq χ hχ)
  have hroot : χ ∈ roots i := by
    refine ⟨fun h => hb (hv.symm.trans (h ▸ map_zero v)), fun h => hne ?_⟩
    simpa only [Submodule.mem_bot] using h.le (hf χ)
  exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem (hy χ hroot hv) (hf χ))

end EigenvectorContraction

open EigenvectorContraction

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- A Lie eigenvector of eigenvalue two is contracted by a cocharacter. -/
theorem eigenvectorContraction : EigenvectorContractionStatement.{u} := by
  intro K _ _ H _ hH N hN hp hr D X hX
  let : Smooth H.X.hom := hH.smooth
  let : Fact (ringChar K).Prime := ⟨hN.1⟩
  have h2 : (2 : K) ≠ 0 := by
    have hnd : ¬ ringChar K ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using (CharP.cast_eq_zero_iff K (ringChar K) 2).not.mpr hnd
  obtain ⟨r, hsem⟩ := exists_isSemisimpleElement_primePowerKernel H D.toMul (ringChar K)
  let Z := primePowerKernel H D.toMul (ringChar K) r
  obtain ⟨T, i, hi, ht⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise 1 H [Z] rfl
    (by simpa [Z] using hsem) (by simp)
  obtain ⟨Y, hY⟩ := ht Z List.mem_cons_self
  have hs := hi.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hb := pow_ne_zero (ringChar K ^ r) h2
  obtain ⟨y, hy⟩ := positive_on_roots hH hN hr i hi hs Y hb
  refine ⟨CommGroupScheme.groupHom y ≫ i, mem_positive_of_toral i hs Y hb y hy X ?_⟩
  rw [hY]
  exact prime_power_eigenvalue hX (ringChar K) r

end Langlands.Endoscopy.Weighted.GradedNilpotent
