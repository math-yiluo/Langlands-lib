import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominator
import Langlands.Ngo.GoodCharacteristicProof

/-! # Bounds on the character cokernels of torus descent -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open Polynomial Module Nonstandard

-- The cyclotomic argument and displacement calculation follow the private
-- auxiliary lemmas in Langlands.Ngo.GoodCharacteristicProof.
/-- A rational representation of a group of prime order is trivial in dimension less
than the degree of the corresponding cyclotomic polynomial. -/
private theorem end_eq_one_rat {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {p : ℕ} (hp : p.Prime) (hdim : finrank ℚ V < p - 1) (f : Module.End ℚ V)
    (hf : f ^ p = 1) : f = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : IsCoprime (cyclotomic p ℚ) f.charpoly := by
    apply (cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd.mpr
    intro h
    have hle := natDegree_le_of_dvd h f.charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Nat.totient_prime hp, f.charpoly_natDegree] at hle
    exact hdim.not_ge hle
  have hΦ : aeval f (cyclotomic p ℚ) * (f - 1) = 0 := by
    calc
      _ = aeval f (cyclotomic p ℚ * (X - 1)) := by simp
      _ = 0 := by rw [cyclotomic_prime_mul_X_sub_one]; simp [hf]
  obtain ⟨u, v, huv⟩ := hcop
  have hu := congrArg (aeval f) huv
  rw [map_add, map_mul, map_mul, f.aeval_self_charpoly, mul_zero, add_zero, map_one] at hu
  apply sub_eq_zero.mp
  calc
    f - 1 = (aeval f u * aeval f (cyclotomic p ℚ)) * (f - 1) := by rw [hu, one_mul]
    _ = 0 := by rw [mul_assoc, hΦ, mul_zero]

private theorem end_eq_one_int {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {p : ℕ} (hp : p.Prime) (hdim : finrank ℤ M < p - 1) (f : Module.End ℤ M)
    (hf : f ^ p = 1) : f = 1 := by
  apply LinearMap.baseChangeHom_injective ℤ M ℚ
  change f.baseChange ℚ = (1 : Module.End ℤ M).baseChange ℚ
  rw [LinearMap.baseChange_one]
  apply end_eq_one_rat hp
  · rwa [Module.finrank_baseChange]
  · rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_one]

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

private theorem weyl_sub_mem (w : P.weylGroup) (x : X) : w • x - x ∈ P.rootSpan ℤ := by
  obtain ⟨g, hg⟩ := w
  change g • x - x ∈ P.rootSpan ℤ
  induction hg using RootPairing.weylGroup.induction generalizing x with
  | mem i =>
    change P.reflection i x - x ∈ P.rootSpan ℤ
    rw [P.reflection_apply, sub_right_comm, sub_self, zero_sub]
    exact (P.rootSpan ℤ).neg_mem ((P.rootSpan ℤ).smul_mem _ (P.rootSpanMem ℤ i).property)
  | one => simp
  | mul g h _ _ ihg ihh =>
    rw [mul_smul, ← sub_add_sub_cancel (g • h • x) (h • x) x]
    exact (P.rootSpan ℤ).add_mem (ihg _) (ihh _)


private theorem order_prime_to {Y Γ : Type*} [AddCommGroup Y] [Free ℤ Y] [Module.Finite ℤ Y]
    [Group Γ] [Finite Γ] (ρ : Representation ℤ Γ Y) (hρ : Function.Injective ρ)
    {p : ℕ} (hp : p.Prime) (hdim : finrank ℤ Y + 1 < p) : ¬ p ∣ Nat.card Γ := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
  have he := end_eq_one_int hp (by omega : finrank ℤ Y < p - 1) (ρ g) (by
    rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one])
  have h1 : g = 1 := hρ (by rw [he, map_one])
  rw [h1, orderOf_one] at hg
  exact hp.ne_one hg.symm

private theorem norm_fixed {Γ : Type*} [Group Γ] [Fintype Γ] (ρ : Representation ℤ Γ Y)
    (y : Y) (hy : y ∈ ρ.invariants) : ρ.norm y = Nat.card Γ • y := by
  simp only [Representation.norm, LinearMap.sum_apply, (ρ.mem_invariants y).mp hy,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

private theorem fixed_lift {Γ : Type*} [Group Γ] [Finite Γ] (ρ : Representation ℤ Γ Y)
    (χ : Dual ℤ ρ.invariants) : Nat.card Γ • χ ∈ (fixedPull ρ).range := by
  let := Fintype.ofFinite Γ
  let N := ρ.norm.codRestrict ρ.invariants fun y g => ρ.self_norm_apply g y
  have hi : χ.comp N ∈ ρ.dual.invariants := by
    intro g
    ext y
    change χ (N (ρ g⁻¹ y)) = χ (N y)
    exact congrArg χ (Subtype.ext (ρ.norm_self_apply _ _))
  refine ⟨⟨_, hi⟩, ?_⟩
  ext y
  change χ (N y.val) = Nat.card Γ • χ y
  rw [← map_nsmul]
  exact congrArg χ (Subtype.ext (norm_fixed ρ y.val y.property))

private theorem weyl_faithful : Function.Injective P.weylGroupRootRep := by
  intro g h he
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  ext x
  exact DFunLike.congr_fun he x

private theorem weyl_fixed_iff [Module.Free ℤ X] (x : X) :
    x ∈ P.weylGroupRootRep.invariants ↔ ∀ i, P.coroot' i x = 0 := by
  constructor
  · intro hx i
    have hi : P.reflection i x = x := hx (RootPairing.weylGroup.ofIdx P i)
    rw [P.reflection_apply, sub_eq_self] at hi
    exact (smul_eq_zero.mp hi).resolve_right (P.ne_zero i)
  · intro hx w
    obtain ⟨g, hg⟩ := w
    change g • x = x
    induction hg using RootPairing.weylGroup.induction with
    | mem i =>
      change P.reflection i x = x
      rw [P.reflection_apply, hx, zero_smul, sub_zero]
    | one => exact one_smul _ _
    | mul g h _ _ ihg ihh => rw [mul_smul, ihh, ihg]

private theorem norm_kills_span [Finite ι] [Module.Free ℤ X] [Fintype P.weylGroup]
    (x : X) (hx : x ∈ P.rootSpan ℤ) : P.weylGroupRootRep.norm x = 0 := by
  let := Fintype.ofFinite ι
  have hfix : P.weylGroupRootRep.norm x ∈ P.weylGroupRootRep.invariants :=
    fun g => P.weylGroupRootRep.self_norm_apply g x
  have hv := (weyl_fixed_iff P _).mp hfix
  apply Submodule.disjoint_def.mp P.disjoint_rootSpan_ker_rootForm
  · rw [Representation.norm, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun w _ => ?_
    change w • x ∈ P.rootSpan ℤ
    simpa only [sub_add_cancel] using (P.rootSpan ℤ).add_mem (weyl_sub_mem P w x) hx
  · rw [LinearMap.mem_ker]
    ext y
    simp only [P.rootForm_apply_apply, hv, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]

universe i x y u v

private theorem norm_mem_central (D : BasedDatum) [Fintype D.datum.flip.weylGroup] (y : D.Y) :
    D.datum.flip.weylGroupRootRep.norm y ∈ centralLattice D := by
  let P := D.datum.flip
  refine (Submodule.mem_iInf (fun j => LinearMap.ker (D.datum.root' j))).mpr
    fun j => LinearMap.mem_ker.mpr ?_
  exact (weyl_fixed_iff P _).mp (fun g => P.weylGroupRootRep.self_norm_apply g y) j

private theorem sub_norm_mem_coroot (D : BasedDatum) [Fintype D.datum.flip.weylGroup] (y : D.Y) :
    Nat.card D.datum.flip.weylGroup • y - D.datum.flip.weylGroupRootRep.norm y ∈ corootLattice D := by
  rw [Representation.norm, LinearMap.sum_apply, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun w _ => ?_
  change y - w • y ∈ D.datum.flip.rootSpan ℤ
  simpa only [neg_sub] using (D.datum.flip.rootSpan ℤ).neg_mem (weyl_sub_mem D.datum.flip w y)

private theorem central_lift (D : BasedDatum.{i,x,y})
    (χ : Dual ℤ (centralLattice D) × Dual ℤ (corootLattice D)) :
    Nat.card D.datum.flip.weylGroup • χ ∈ (centralPull D).range := by
  let P := D.datum.flip
  have := Langlands.Ngo.finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  let ρ := P.weylGroupRootRep
  let n := Nat.card P.weylGroup
  let A := ρ.norm.codRestrict (centralLattice D) (norm_mem_central D)
  let B := (n • LinearMap.id - ρ.norm).codRestrict (corootLattice D) (sub_norm_mem_coroot D)
  obtain ⟨x, hx⟩ := D.datum.toPerfPair.surjective (χ.1.comp A + χ.2.comp B)
  change D.datum.toLinearMap x = χ.1.comp A + χ.2.comp B at hx
  refine ⟨x, Prod.ext ?_ ?_⟩
  · ext z
    have hz : ρ.norm z.val = n • z.val := norm_fixed ρ _ ((weyl_fixed_iff P _).mpr
      fun j => LinearMap.mem_ker.mp ((Submodule.mem_iInf (fun j => LinearMap.ker (D.datum.root' j))).mp z.property j))
    have ha : A z.val = n • z := Subtype.ext hz
    have hb : B z.val = 0 := Subtype.ext (sub_eq_zero.mpr hz.symm)
    change D.datum.toLinearMap x z.val = n • χ.1 z
    rw [hx, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ha, hb, map_zero, add_zero, map_nsmul]
  · ext r
    have hr : ρ.norm r.val = 0 := norm_kills_span P _ r.property
    have ha : A r.val = 0 := Subtype.ext hr
    have hb : B r.val = n • r := by
      apply Subtype.ext
      change n • r.val - ρ.norm r.val = n • r.val
      rw [hr, sub_zero]
    change D.datum.toLinearMap x r.val = n • χ.2 r
    rw [hx, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ha, hb, map_zero, zero_add, map_nsmul]

/-- A fixed character is determined by its values on the fixed lattice. -/
theorem fixedPull_injective {Γ : Type*} [Group Γ] [Finite Γ] (ρ : Representation ℤ Γ Y) :
    Function.Injective (fixedPull ρ) := by
  let := Fintype.ofFinite Γ
  have eval (x : ρ.dual.invariants) (y : Y) :
      x.val (ρ.norm y) = Fintype.card Γ • x.val y := by
    have hinv (g : Γ) : x.val (ρ g y) = x.val y := by
      have h := DFunLike.congr_fun (x.property g⁻¹) y
      change x.val (ρ g⁻¹⁻¹ y) = x.val y at h
      rwa [inv_inv] at h
    simp only [Representation.norm, LinearMap.sum_apply, map_sum, hinv, Finset.sum_const,
      Finset.card_univ]
  intro a b he
  apply Subtype.ext
  ext y
  apply nsmul_right_injective (Fintype.card_ne_zero (α := Γ))
  refine (eval a y).symm.trans (Eq.trans ?_ (eval b y))
  exact DFunLike.congr_fun he ⟨ρ.norm y, fun g => ρ.self_norm_apply g y⟩

/-- The two restrictions together determine an integral character. -/
theorem centralPull_injective (D : BasedDatum) : Function.Injective (centralPull D) := by
  let P := D.datum.flip
  have := Langlands.Ngo.finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  let ρ := P.weylGroupRootRep
  intro a b he
  apply D.datum.toPerfPair.injective
  ext y
  have hz := norm_mem_central D y
  have hr := sub_norm_mem_coroot D y
  apply nsmul_right_injective (Nat.card_pos (α := P.weylGroup)).ne'
  have ha : D.datum.toPerfPair a (ρ.norm y) = D.datum.toPerfPair b (ρ.norm y) :=
    DFunLike.congr_fun (congrArg Prod.fst he) ⟨_, hz⟩
  have hb := DFunLike.congr_fun (congrArg Prod.snd he) ⟨_, hr⟩
  change D.datum.toPerfPair a (_ - _) = D.datum.toPerfPair b (_ - _) at hb
  rwa [map_sub, map_sub, ha, sub_left_inj, map_nsmul, map_nsmul] at hb

theorem isogenyDenominator : IsogenyDenominatorStatement.{i,x,y,u,v} := by
  intro p hp
  constructor
  · intro Y Γ _ _ _ _ _ ρ hρ hr
    exact ⟨order_prime_to ρ hρ hp hr, fixed_lift ρ⟩
  · intro D hr
    have := Langlands.Ngo.finite_weylGroup D.datum.flip
    exact ⟨order_prime_to _ (weyl_faithful D.datum.flip) hp hr, central_lift D⟩

end Langlands.Endoscopy.Weighted.CentralProjection
