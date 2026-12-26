import Langlands.Endoscopy.Weighted.DiagonalLiftRamification

/-! # Ramification above simple zeros of the endoscopic discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

/-- A simple zero in terms of the first two powers of an ideal. -/
def SimpleZeroAt {A : Type*} [CommRing A] (p : Ideal A) (a : A) : Prop := a ∈ p ∧ a ∉ p ^ 2

private theorem simple_even {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    [IsDedekindDomain A] [IsDedekindDomain C] [Module.IsTorsionFree A C]
    (q : Ideal C) [q.IsPrime] (a : A) (ha : SimpleZeroAt (q.under A) a)
    (hs : IsSquare (Ideal.span {algebraMap A C a})) : Even (q.ramificationIdx A) := by
  let p := q.under A
  have ha0 : a ≠ 0 := fun e => ha.2 (e.symm ▸ Ideal.zero_mem _)
  have hp : p ≠ ⊥ := fun e => ha0 (Ideal.mem_bot.mp (e ▸ (show a ∈ p from ha.1)))
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have hq' := Ideal.prime_of_isPrime hq inferInstance
  have hm : emultiplicity p (Ideal.span {a}) = ↑(1 : ℕ) := by
    apply emultiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha.1
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha.2
  have he := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (I := Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha0)
    (Ideal.prime_of_isPrime hp inferInstance).irreducible hq'.irreducible hq
  obtain ⟨J, hJ⟩ := hs
  rw [Ideal.map_span, Set.image_singleton, hJ, ← sq, emultiplicity_pow hq', hm,
    Nat.cast_one, mul_one, Ideal.ramificationIdx'_eq_ramificationIdx p q hp] at he
  apply even_iff_two_dvd.mpr
  refine ⟨(emultiplicity q J).toNat, ?_⟩
  simpa only [ENat.toNat_mul, ENat.toNat_natCast] using congrArg ENat.toNat he.symm

private theorem paired_product {C ι : Type*} [CommRing C] (z : ι → C) (g : ι → ι)
    (hg : Function.Involutive g) (hn : ∀ i, g i ≠ i) (hz : ∀ i, z (g i) = -z i)
    (s : Finset ι) (hs : ∀ i ∈ s, g i ∈ s) : IsSquare (Ideal.span {∏ i ∈ s, z i}) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨1, by simp⟩
    have hj := Finset.mem_erase.mpr ⟨hn i, hs i hi⟩
    let t := (s.erase i).erase (g i)
    have hlt : t ⊂ s := Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _)
      (Finset.erase_ssubset hi)
    have ht : ∀ l ∈ t, g l ∈ t := by
      intro l hl
      simp only [t, Finset.mem_erase] at hl ⊢
      exact ⟨hg.injective.ne hl.2.1, fun h => hl.1 ((hg l).symm.trans (congrArg g h)), hs l hl.2.2⟩
    obtain ⟨J, hJ⟩ := ih t hlt ht
    rw [← Finset.mul_prod_erase s z hi, ← Finset.mul_prod_erase (s.erase i) z hj, hz,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_neg, hJ]
    exact ⟨Ideal.span {z i} * J, by ac_rfl⟩

private theorem even_of_root_product {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] (E : Type*) [Field E] [Algebra A E]
    [IsFractionRing A E] [Algebra E L] [IsScalarTower A E L] [FiniteDimensional E L]
    [IsGalois E L] (q : @Ideal (integralClosure A L)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
    (Z : X →ₗ[ℤ] L) (hZ : ∀ χ, IsIntegral A (Z χ))
    (a : A) (ha : SimpleZeroAt (chartContraction q) a)
    (he : algebraMap A L a = ∏ i, Z (P.root i)) : Even (chartRamificationIdx q) := by
  have := integralClosure.isDedekindDomain A E L
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  apply simple_even q a ha
  let z := fun i => (⟨Z (P.root i), hZ _⟩ : integralClosure A L)
  have eq : algebraMap A (integralClosure A L) a = ∏ i, z i := by
    apply Subtype.ext
    change algebraMap A L a = (integralClosure A L).val (∏ i, z i)
    rw [map_prod]
    exact he
  rw [eq]
  let g := fun i => P.reflectionPerm i i
  have hg (i) : P.root (g i) = -P.root i :=
    (P.root_reflectionPerm i i).trans (P.reflection_apply_self i)
  refine paired_product z g ?_ ?_ ?_ _ (fun _ _ => Finset.mem_univ _)
  · intro i
    apply P.root.injective
    rw [hg, hg, neg_neg]
  · intro i hi
    have h := P.pairing_reflectionPerm_self_left i i
    change P.reflectionPerm i i = i at hi
    rw [hi, P.pairing_same] at h
    norm_num at h
  · intro i
    apply Subtype.ext
    change Z (P.root (g i)) = -Z (P.root i)
    rw [hg, map_neg]

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
namespace FiniteLift
variable {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]

local notation "A" => B.twist.P.rationalPatch true

theorem even_ramification_of_simple
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x)) :
    Even (chartRamificationIdx q) := by
  let _ := Fintype.ofFinite S
  refine even_of_root_product E q R.endoscopicDatum U.lift.vector U.lift.vector_isIntegral _ hs ?_
  let y := fun i => B.twist.P.sectionComponent true (x i)
  change IsScalarTower.toAlgHom B.k A U.T (aeval y (R.endoscopicDiscriminant B.data.T)) = _
  rw [comp_aeval_apply]
  exact R.aeval_endoscopicDiscriminant B.data.T U.lift.image

theorem inertia_ne_bot_of_simple
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x)) :
    q.inertia Gal(U.T/E) ≠ ⊥ := by
  intro he
  have h := U.even_ramification_of_simple q hs
  rw [U.ramification_eq_card q, he] at h
  simp at h

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
