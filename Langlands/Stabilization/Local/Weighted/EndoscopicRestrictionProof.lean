import Langlands.Stabilization.Local.Weighted.EndoscopicRestrictionStatement
import Langlands.Stabilization.Local.Weighted.StableRestrictionProof
import Langlands.Stabilization.Local.Weighted.Expansions.StableImageProof

/-! # Transfer through class projection and summation by central fibres -/

noncomputable section
open Classical Filter
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Expansions

namespace EndoscopicRestriction

variable {A : Tests.{0,0}} {p : Filter A.Index}
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I K : Type} [Fintype I] [Fintype K]
  {W : Type} [Group W] [TopologicalSpace W] {L : WeightedTransfer A W}
  {X : CoefficientTransfer p L F I K} {R T : EndoscopicRow.{0,0,0,0,0} X N}
  {J : Submodule ℤ (I → ℤ)} (D : EndoscopicRestriction R T J)

private theorem primed (i : R.Slots J) : i.2.val = (D.project i).2.val := by
  apply Submodule.map_injective_of_injective (f := integralPull X.M) X.inj
  exact (Finset.mem_filter.mp i.2.property).2.trans
    (Finset.mem_filter.mp (D.project i).2.property).2.symm

private theorem classes_eq (i : R.Slots J) : R.above i.1 J = T.above (D.project i).1 J := by
  have one (Y : EndoscopicRow.{0,0,0,0,0} X N) (s : Y.Slots J) : Y.above s.1 J = {s.2.val} := by
    ext k
    rw [Finset.mem_singleton]
    exact ⟨fun hk => Finset.card_le_one.mp (Y.above_card s.1 J) k hk s.2.val s.2.property,
      fun h => by rw [h]; exact s.2.property⟩
  rw [one R i, one T (D.project i), D.primed]

/-- The two chains of centres from `Z` to `Q (project i)` have the same total index. -/
private theorem weights (i : R.Slots J) :
    matrixEndoscopicFactor L.datum (R.E i.1).datum * D.factor i =
      (D.Z.relIndex D.ZJ : ℂ)⁻¹ * matrixEndoscopicFactor L.datum (T.E (D.project i).1).datum := by
  obtain ⟨h₁, h₂, hu⟩ := D.upper i
  obtain ⟨h₃, hl⟩ := D.lower (D.project i)
  simp only [matrixEndoscopicFactor, endoscopicFactor, ite_eq_left (R.elliptic _),
    ite_eq_left (T.elliptic _), hu, hl, factor, div_eq_mul_inv]
  rw [mul_assoc, mul_left_comm _ (matrixCenterIndex L.datum : ℂ), ← mul_inv, ← mul_inv,
    ← Nat.cast_mul, ← Nat.cast_mul, Subgroup.relIndex_mul_relIndex _ _ _ h₁ h₂,
    Subgroup.relIndex_mul_relIndex _ _ _ D.inclusion h₃]

private theorem logs_le (i : R.Slots J) :
    rationalU F N (T.S' (D.project i).1) T.n (D.project i).2.val ≤
      rationalU F N (R.S' i.1) R.n i.2.val := by
  rw [D.subsystem, D.rank, ← D.primed]
  apply Submodule.span_mono
  rintro g ⟨m, ⟨hm, hi⟩, he, hg⟩
  exact ⟨m, ⟨fun k => (Finset.mem_filter.mp (hm k)).1, hi⟩, he, hg⟩

/-- Lift the comparison from the primed orbital quotient to the stable quotient.
On stable representatives the projection then commutes with transfer. -/
private theorem transfer (δ : stableFibre X.p' X.s) (h : D.StableComparison δ) (i : R.Slots J) :
    R.transferTerm J i (R.stableTerm J i δ) = D.factor i •
      D.map (T.transferTerm J (D.project i) (T.stableTerm J (D.project i) δ)) := by
  let j := D.project i
  let V := rationalU F N (R.S' i.1) R.n i.2.val
  let V' := rationalU F N (T.S' j.1) T.n j.2.val
  let e := stableCoefficient X.p' X.s (R.r' i.1) (↥V)
  let e' := stableCoefficient X.p' X.s (T.r' j.1) (↥V')
  have hinj : Function.Injective e :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ↥V) _
      (stableInclusion_injective X.p' X.s (R.r' i.1))
  have ha : stableAnn X.p' X.s (T.r' j.1) ≤ stableAnn X.p' X.s (R.r' i.1) :=
    fun _ hz => D.smallerAnn i hz
  let f : T.Primed J j →ₗ[ℂ] R.Primed J i := TensorProduct.map (Submodule.inclusion (D.logs_le i))
    ((stableAnn X.p' X.s (T.r' j.1)).mapQ (stableAnn X.p' X.s (R.r' i.1)) LinearMap.id ha)
  let g := TensorProduct.map (Submodule.inclusion (D.logs_le i))
    ((orbitalAnn X.p' (T.r' j.1)).mapQ (orbitalAnn X.p' (R.r' i.1)) LinearMap.id (D.smallerAnn i))
  have he (x : T.Primed J j) : e (f x) = g (e' x) ∧
      R.transferTerm J i (f x) = D.map (T.transferTerm J j x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx.1, hy.1, hx.2, hy.2, and_self]
    | tmul u q =>
      obtain ⟨z, rfl⟩ := (stableAnn X.p' X.s (T.r' j.1)).mkQ_surjective q
      exact ⟨rfl, rfl⟩
  have ht : R.stableTerm J i δ = D.factor i • f (T.stableTerm J j δ) := by
    apply hinj
    rw [map_smul, (he _).1]
    exact h i (D.logs_le i)
  rw [ht, map_smul, (he _).2]

private theorem total (Y : EndoscopicRow.{0,0,0,0,0} X N) (δ : stableFibre X.p' X.s) :
    rhoEndoscopicJ Y J δ = ∑ i : Y.Slots J, matrixEndoscopicFactor L.datum (Y.E i.1).datum •
      Y.transferTerm J i (Y.stableTerm J i δ) := by
  rw [Fintype.sum_sigma]
  simp only [rhoEndoscopicJ, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  rfl

/-- Each fibre contributes exactly one projected term because its cardinality
cancels the reciprocal index in the weight formula. -/
private theorem regroup (δ : stableFibre X.p' X.s) (h : D.StableComparison δ) :
    rhoEndoscopicJ R J δ = D.map (rhoEndoscopicJ T J δ) := by
  rw [total, total, map_sum, ← Finset.sum_fiberwise_of_maps_to
    (fun i _ => Finset.mem_univ (D.project i))]
  refine Finset.sum_congr rfl fun j hj => ?_
  let k := D.Z.relIndex D.ZJ
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.finite
  let S := Finset.univ.filter (fun i => D.project i = j)
  have hc : S.card = k := by
    refine Eq.trans (congrArg Finset.card ?_) (stableRestrictionLaws.1 _ _ _ _ _ D.fibres j hj)
    ext i
    simp only [S, Finset.mem_filter]
  calc
    _ = ∑ _i ∈ S, (k : ℂ)⁻¹ • (matrixEndoscopicFactor L.datum (T.E j.1).datum •
        D.map (T.transferTerm J j (T.stableTerm J j δ))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [D.transfer δ h, smul_smul, smul_smul, D.weights, (Finset.mem_filter.mp hi).2]
    _ = _ := by
      rw [Finset.sum_const, hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hk,
        one_smul, map_smul]

/-- Compare the two ordinary coefficient maps on the original orbital basis. -/
private theorem ordinary (O : OrbitalWeights.{0,0,0,0,0,0} R) (U : OrbitalWeights.{0,0,0,0,0,0} T)
    (h : SameWeights J O U) : D.map ∘ₗ U.rho J = O.rho J := by
  apply O.basis.ext
  intro k
  obtain ⟨l, hd, hb⟩ := h k
  have he : rationalClassSum F N T.S T.n J (U.weight l) =
      rationalClassSum F N R.S R.n J (O.weight k) := by
    rw [rationalClassSum, D.rank, D.roots, basesIn_restrict _ _ (le_refl J), rationalClassSum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [hb B hB]
  rw [LinearMap.comp_apply, OrbitalWeights.rho, OrbitalWeights.rho, rationalRhoJ, rationalRhoJ,
    Module.Basis.constr_basis O.basis, hd, Module.Basis.constr_basis, map, TensorProduct.map_tmul]
  refine congrArg (fun u : rationalU F N R.S R.n J => u ⊗ₜ[ℂ] (orbitalAnn p R.r).mkQ (U.basis l)) ?_
  exact Subtype.ext (congrArg (germ F I) he)

end EndoscopicRestriction

/-- Restriction of the nonexceptional endoscopic sum and inheritance of the ordinary
comparison from the subsystem, as in Mœglin–Waldspurger III.1.4(i)–(ii). -/
theorem endoscopicRestrictionLaws : EndoscopicRestrictionLaws := by
  intro A p F _ _ _ _ _ N I K _ _ W _ _ L X R T J D
  refine ⟨fun i => ⟨D.classes_eq i, D.weights i⟩, ?_⟩
  intro δ h
  refine ⟨D.transfer δ h, D.regroup δ h, ?_⟩
  intro O U ho hu
  rw [D.regroup δ h, hu]
  exact LinearMap.congr_fun (D.ordinary O U ho) (X.fibre δ)

end Langlands.Stabilization.Local.Weighted
