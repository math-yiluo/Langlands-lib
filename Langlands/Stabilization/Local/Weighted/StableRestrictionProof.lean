import Langlands.Stabilization.Local.Weighted.StableRestrictionStatement
import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSumLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLawsProof

/-! # Comparing two recursive rows by the central fibres

The projection formula of Mœglin–Waldspurger III.1.2(i) and its consequence
for stable representatives, given the comparison data for one class.
-/

noncomputable section
open Classical Filter
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Expansions

/-- Translating by the inverse of the base representative identifies the
fibre with the quotient of `ZJ` by its intersection with `Z`. -/
private theorem ClassFibres.card {ι κ H : Type} [CommGroup H] (a : Finset ι) (b : Finset κ)
    (π : ι → κ) (Z ZJ : Subgroup H) (C : ClassFibres a b π Z ZJ) (j : κ) (hj : j ∈ b) :
    (a.filter (fun i => π i = j)).card = Z.relIndex ZJ := by
  let S := a.filter (fun i => π i = j)
  let x (i : S) : ZJ := ⟨(C.base j)⁻¹ * C.rep i.val, by
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp i.property
    rw [← he]
    exact C.modulo _ hi⟩
  let f : S → (ZJ ⧸ Z.subgroupOf ZJ) := fun i => QuotientGroup.mk (x i)
  have hi : Function.Injective f := by
    intro i k h
    apply Subtype.ext
    apply C.distinct _ (Finset.mem_filter.mp i.property).1 _ (Finset.mem_filter.mp k.property).1
    have hm := QuotientGroup.eq.mp (show (x i : ZJ ⧸ Z.subgroupOf ZJ) = x k from h)
    change ((C.base j)⁻¹ * C.rep i.val)⁻¹ * ((C.base j)⁻¹ * C.rep k.val) ∈ Z at hm
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hm
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, ha, he, hz⟩ := C.complete _ hj z.val z.property
    refine ⟨⟨i, Finset.mem_filter.mpr ⟨ha, he⟩⟩, Eq.symm (QuotientGroup.eq.mpr ?_)⟩
    change z.val⁻¹ * ((C.base j)⁻¹ * C.rep i) ∈ Z
    rwa [mul_inv_rev, mul_assoc] at hz
  have h := Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

namespace StableRestriction

variable {A : Tests.{0,0}} {p : Filter A.Index} {s : A.Index → A.Index →₀ ℂ}
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I : Type} [Fintype I]
  {W : Type} [Group W] [TopologicalSpace W]
  {R T : StableRow.{0,0,0,0,0,0} p s F N I W} {J : Submodule ℤ (I → ℤ)}
  (D : StableRestriction R T J)

private theorem active_iff (i : Option R.U) : i ∈ R.active J ↔
    R.elliptic i ∧ J ∈ classes (R.rootsAt i) R.n := by
  rw [StableRow.active, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  cases i <;> rfl

private theorem identity_mem (h : J ∈ classes R.S R.n) : none ∈ R.active J :=
  (active_iff _).mpr ⟨trivial, h⟩

/-- Restriction retains the class. The two chains of centres from `P none`
to `Q (project i)` give the same index. -/
private theorem compare (i : Option R.U) (hi : i ∈ R.active J) :
    D.project i ∈ T.active J ∧ endoscopicFactor (R.elliptic i) 1 (R.index i) * D.factor i =
      D.factor none * endoscopicFactor (T.elliptic (D.project i)) 1 (T.index (D.project i)) := by
  obtain ⟨he, hj⟩ := (active_iff i).mp hi
  have ht := D.elliptic i hi
  have hp : D.project i ∈ T.active J := by
    refine (active_iff _).mpr ⟨ht, ?_⟩
    rw [D.subsystem _ hi, D.rank, mem_classes_rootsIn]
    exact ⟨hj, le_rfl⟩
  refine ⟨hp, ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := D.upper _ hi
  obtain ⟨h₄, h₅⟩ := D.lower _ hp
  have h₀ := (D.upper none (identity_mem D.member)).2.1
  rw [D.unit] at h₀
  simp only [endoscopicFactor, ite_eq_left he, ite_eq_left ht, Nat.cast_one, one_div, factor,
    D.unit, h₃, h₅]
  rw [← mul_inv, ← mul_inv, ← Nat.cast_mul, ← Nat.cast_mul,
    Subgroup.relIndex_mul_relIndex _ _ _ h₁ h₂, Subgroup.relIndex_mul_relIndex _ _ _ h₀ h₄]

/-- Compare the class sums on orbital generators before restricting the
input to the stable fibre, as in II.3.3(i). -/
private theorem ordinary (v : stableFibre p s) : D.map (T.rho J v) = R.rho J v := by
  have h : D.map ∘ₗ rationalRhoJ F N p T.r T.D T.S T.n J T.b (T.hb J) =
      rationalRhoJ F N p R.r R.D R.S R.n J R.b (R.hb J) := by
    apply R.D.ext
    intro k
    obtain ⟨l, hd, hb⟩ := D.basis k
    have he : rationalClassSum F N T.S T.n J (T.b l) = rationalClassSum F N R.S R.n J (R.b k) := by
      rw [rationalClassSum, D.rank, D.roots, basesIn_restrict _ _ (le_refl J), rationalClassSum]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [hb B hB]
    rw [LinearMap.comp_apply, rationalRhoJ, rationalRhoJ, Module.Basis.constr_basis R.D,
      hd, Module.Basis.constr_basis, map, TensorProduct.map_tmul]
    refine congrArg (fun u : rationalU F N R.S R.n J => u ⊗ₜ[ℂ] (orbitalAnn p R.r).mkQ (T.D l)) ?_
    exact Subtype.ext (congrArg (germ F I) he)
  exact LinearMap.congr_fun h (forgetStable p s v)

private def weight (R : StableRow.{0,0,0,0,0,0} p s F N I W) (i : Option R.U) : ℂ :=
  endoscopicFactor (R.elliptic i) 1 (R.index i)

/-- The sum in III.1.2(1), with zero contributions omitted. -/
private theorem total (hJ : J ∈ classes R.S R.n) (v : stableFibre p s) :
    ∑ i ∈ R.active J, weight R i • R.entry J v i = R.rho J v := by
  have hu : ∑ i, weight R i • R.entry J v i = R.rho J v := by
    rw [Fintype.sum_option]
    change endoscopicFactor True 1 1 • R.sigma J v + _ = R.rho J v
    rw [← rhoIdentityJ_eq, rhoIdentityJ, LinearMap.add_apply, LinearMap.sum_apply]
    simp only [endoscopicFactor, ite_true, Nat.cast_one, div_one, one_smul, LinearMap.smul_apply,
      weight, StableRow.entry, StableRow.elliptic, StableRow.index]
  refine Eq.trans ?_ hu
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  cases i with
  | none => exact (hi (identity_mem hJ)).elim
  | some i =>
    have hn : ¬contributes R.E R.S' R.n J i := fun h => hi ((active_iff _).mpr h)
    simp only [StableRow.entry, StableRow.projected, dite_eq_right hn, LinearMap.zero_apply, smul_zero]

/-- On each fibre the number of lifts cancels the reciprocal index at
the identity. This comparison uses no induction on the smaller groups. -/
private theorem regroup (v : stableFibre p s) :
    ∑ i ∈ R.active J, weight R i • (D.factor i • D.map (T.entry J v (D.project i))) =
      D.map (T.rho J v) := by
  have ht : J ∈ classes T.S T.n := by
    rw [D.roots, D.rank, mem_classes_rootsIn]
    exact ⟨D.member, le_rfl⟩
  rw [← total ht v, map_sum, ← Finset.sum_fiberwise_of_maps_to (fun i hi => (D.compare i hi).1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  let k := (D.P none).relIndex (D.Q none)
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.finite
  let S := (R.active J).filter (fun i => D.project i = j)
  have hc : S.card = k := by
    refine Eq.trans (congrArg Finset.card ?_) (ClassFibres.card _ _ _ _ _ D.fibres j hj)
    ext i
    simp only [S, Finset.mem_filter]
  have he : D.factor none = (k : ℂ)⁻¹ := by rw [factor, D.unit]
  calc
    _ = ∑ _i ∈ S, D.factor none • (weight T j • D.map (T.entry J v j)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi', hp⟩ := Finset.mem_filter.mp hi
      rw [smul_smul, smul_smul, weight, (D.compare i hi').2, hp]
      rfl
    _ = _ := by
      rw [Finset.sum_const, hc, he, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hk,
        one_smul, map_smul]

/-- Remove only the original identity term. All other terms agree by
induction, even when their projection is the identity. -/
private theorem restrict (v : stableFibre p s) (h : D.Smaller v) :
    R.sigma J v = D.factor none • D.map (T.sigma J v) := by
  let a := fun i => weight R i • R.entry J v i
  let b := fun i => weight R i • (D.factor i • D.map (T.entry J v (D.project i)))
  have hz : ∑ i ∈ R.active J, a i = ∑ i ∈ R.active J, b i :=
    (total D.member v).trans ((D.regroup v).trans (D.ordinary v)).symm
  have hs : ∑ i ∈ (R.active J).erase none, a i = ∑ i ∈ (R.active J).erase none, b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
    unfold a b
    rw [h i hi' hne]
  rw [← Finset.sum_erase_add _ a (identity_mem D.member),
    ← Finset.sum_erase_add _ b (identity_mem D.member), hs] at hz
  have h0 := congrArg (fun x => -(∑ i ∈ (R.active J).erase none, b i) + x) hz
  rw [← add_assoc, ← add_assoc, TensorProduct.neg_add_cancel, zero_add, zero_add] at h0
  simpa only [a, b, D.unit, StableRow.entry, weight, StableRow.elliptic, StableRow.index,
    endoscopicFactor, ite_true, Nat.cast_one, div_one, one_smul] using h0

/-- On pure tensors the same stable representative works in both quotients. -/
private theorem lifted (v : stableFibre p s) (h : D.Smaller v)
    (hm : T.sigma J v ∈ LinearMap.range (stableCoefficient p s T.r (rationalU F N T.S T.n J))) :
    R.sigma J v ∈ LinearMap.range (stableCoefficient p s R.r (rationalU F N R.S R.n J)) := by
  obtain ⟨x, hx⟩ := hm
  rw [D.restrict v h, ← hx]
  apply Submodule.smul_mem
  clear hx
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul u q =>
    obtain ⟨z, rfl⟩ := (stableAnn p s T.r).mkQ_surjective q
    exact ⟨Submodule.inclusion D.logs u ⊗ₜ[ℂ] (stableAnn p s R.r).mkQ z, rfl⟩

end StableRestriction

/-- The central fibre count, comparison of weights and ordinary coefficients,
and projection of the stable coefficient under the smaller-term hypothesis. -/
theorem stableRestrictionLaws : StableRestrictionLaws := by
  refine ⟨ClassFibres.card, ?_⟩
  intro A p s F _ _ _ _ _ N I _ W _ _ R T J D
  exact ⟨D.compare, fun v => ⟨D.ordinary v, fun h => ⟨D.restrict v h, D.lifted v h⟩⟩⟩

end Langlands.Stabilization.Local.Weighted
