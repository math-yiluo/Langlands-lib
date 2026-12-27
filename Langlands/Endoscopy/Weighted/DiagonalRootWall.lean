import Langlands.Endoscopy.Weighted.DiagonalQuadraticRamification
import Langlands.Endoscopy.Weighted.ToralRootWall

/-! # The pair of vanishing roots above a simple endoscopic zero -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard MvPolynomial InducedDiagramProof
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

/-- A zero of exact order two, measured by ideal powers. -/
def DoubleZeroAt {C : Type*} [CommRing C] (q : Ideal C) (a : C) : Prop :=
  a ∈ q ^ 2 ∧ a ∉ q ^ 3

theorem SimpleZeroAt.double_of_ramification_eq_two {A C : Type*} [CommRing A] [CommRing C]
    [Algebra A C] [IsDedekindDomain A] [IsDedekindDomain C] [Module.IsTorsionFree A C]
    (q : Ideal C) [q.IsPrime] {a : A} (ha : SimpleZeroAt (q.under A) a)
    (hr : q.ramificationIdx A = 2) : DoubleZeroAt q (algebraMap A C a) := by
  let p := q.under A
  have ha0 : a ≠ 0 := fun e => ha.2 (e.symm ▸ Ideal.zero_mem _)
  have hp : p ≠ ⊥ := fun e => ha0 (Ideal.mem_bot.mp (e ▸ (show a ∈ p from ha.1)))
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have hm : emultiplicity p (Ideal.span {a}) = ↑(1 : ℕ) := by
    apply emultiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha.1
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha.2
  have he := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (I := Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha0)
    (Ideal.prime_of_isPrime hp inferInstance).irreducible
    (Ideal.prime_of_isPrime hq inferInstance).irreducible hq
  rw [Ideal.map_span, Set.image_singleton, hm, Nat.cast_one, mul_one,
    Ideal.ramificationIdx'_eq_ramificationIdx p q hp, hr] at he
  unfold DoubleZeroAt
  simp only [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    pow_dvd_iff_le_emultiplicity, he]
  norm_num

theorem DoubleZeroAt.rootWall {C : Type*} [CommRing C] (q : Ideal C) [q.IsPrime]
    {D : BasedDatum} [Fintype D.I] (z : D.I → C) (Y : ToralPoint D q.ResidueField)
    (hy : ∀ j, Y (D.datum.root j) = 0 ↔ z j ∈ q)
    (hd : DoubleZeroAt q (∏ j, z j)) :
    (∃ i, Y (D.datum.root i) = 0) ∧
    ∀ i, Y (D.datum.root i) = 0 → ToralRootWall Y i ∧ SimpleZeroAt q (z i) := by
  classical
  have hq : ∏ j, z j ∈ q := (Ideal.pow_le_self (by decide : 2 ≠ 0)) hd.1
  obtain ⟨k, _, hk⟩ := Ideal.IsPrime.prod_mem_iff.mp hq
  refine ⟨⟨k, (hy k).mpr hk⟩, ?_⟩
  intro i hi
  let m := D.datum.reflectionPerm i i
  have hm : D.datum.root m = -D.datum.root i :=
    (D.datum.root_reflectionPerm i i).trans (D.datum.reflection_apply_self i)
  have hmi : m ≠ i := by
    intro e
    have h := D.datum.pairing_reflectionPerm_self_left i i
    change D.datum.reflectionPerm i i = i at e
    rw [e, D.datum.pairing_same] at h
    norm_num at h
  have hzi := (hy i).mp hi
  have hzm := (hy m).mp (by rw [hm, map_neg, hi, neg_zero])
  let t := (Finset.univ.erase i).erase m
  have h3 : z i * (z m * ∏ j ∈ t, z j) ∉ q ^ 3 := by
    have h := hd.2
    rw [← Finset.mul_prod_erase _ z (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ z (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩)] at h
    exact h
  refine ⟨⟨hi, ?_⟩, hzi, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · exact .inl (congrArg D.datum.root hji)
    by_cases hjm : j = m
    · exact .inr ((congrArg D.datum.root hjm).trans hm)
    have ht : ∏ l ∈ t, z l ∈ q := Ideal.IsPrime.prod_mem_iff.mpr
      ⟨j, by simp [t, hji, hjm], (hy j).mp hj⟩
    exfalso
    apply h3
    rw [pow_succ, sq, ← mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hzi hzm) ht
  · intro h2
    apply h3
    rw [pow_succ]
    exact Ideal.mul_mem_mul h2 (q.mul_mem_right _ hzm)

private theorem double_of_product {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] (E : Type*) [Field E] [Algebra A E]
    [IsFractionRing A E] [Algebra E L] [IsScalarTower A E L] [FiniteDimensional E L]
    [IsGalois E L] (q : @Ideal (integralClosure A L)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]
    {ι : Type*} [Fintype ι] (z : ι → integralClosure A L)
    (a : A) (ha : SimpleZeroAt (chartContraction q) a) (hr : chartRamificationIdx q = 2)
    (he : algebraMap A L a = ∏ i, (z i : L)) : DoubleZeroAt q (∏ i, z i) := by
  have := integralClosure.isDedekindDomain A E L
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  have eq : algebraMap A (integralClosure A L) a = ∏ i, z i := by
    apply Subtype.ext
    change algebraMap A L a = (integralClosure A L).val (∏ i, z i)
    rw [map_prod]
    exact he
  rw [← eq]
  exact SimpleZeroAt.double_of_ramification_eq_two q ha hr

private theorem unit_in_residue {k A L : Type*} [Field k] [CommRing A] [Algebra k A]
    [Field L] [Algebra A L] (q : @Ideal (integralClosure A L)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]
    {m : ℕ} (hm : IsUnit (m : k)) : IsUnit (m : q.ResidueField) := by
  let f := (algebraMap (integralClosure A L) q.ResidueField).comp
    ((algebraMap A (integralClosure A L)).comp (algebraMap k A))
  simpa only [map_natCast] using hm.map f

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
    (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]

local notation "A" => B.twist.P.rationalPatch true

theorem rootWall_of_simple (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x)) :
    (∃ i : S, U.reductionAt q (D.datum.root i) = 0) ∧
    ∀ i : S, U.reductionAt q (D.datum.root i) = 0 →
      ToralRootWall (D := subBased S R.endoscopic_closed.reflect) (U.reductionAt q) i ∧
      SimpleZeroAt q (U.lift.integralVector (D.datum.root i)) := by
  let _ := Fintype.ofFinite S
  let z := fun i : S => U.lift.integralVector (D.datum.root i)
  have hd : DoubleZeroAt q (∏ i, z i) := by
    refine double_of_product E q z _ hs (U.ramification_eq_two q hW hs) ?_
    let y := fun i => B.twist.P.sectionComponent true (x i)
    change IsScalarTower.toAlgHom B.k A U.T (aeval y (R.endoscopicDiscriminant B.data.T)) = _
    rw [comp_aeval_apply]
    exact R.aeval_endoscopicDiscriminant B.data.T U.lift.image
  let _ : Fintype (subBased S R.endoscopic_closed.reflect).I := ‹Fintype S›
  exact DoubleZeroAt.rootWall (D := subBased S R.endoscopic_closed.reflect)
    q z (U.reductionAt q) (fun _ => Ideal.algebraMap_residueField_eq_zero) hd

theorem inertia_reflection (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x))
    (i : S) (hi : U.reductionAt q (D.datum.root i) = 0)
    {τ : Gal(U.T/E)} (hτ : τ ∈ q.inertia Gal(U.T/E)) (hn : τ ≠ 1) :
    (U.coverWeyl τ).val = D.datum.reflection i := by
  have hu : IsUnit (Nat.card R.endoscopicDatum.weylGroup : B.k) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom B.k) R.endoscopicChart.weyl_card_dvd) hW
  have hw := (le_of_eq (leviWeyl_sub S R.endoscopic_closed.reflect S
    (Set.Subset.refl S)).symm) (U.coverWeyl τ).property
  have hz := ((U.rootWall_of_simple q hW hs).2 i hi).1
  have he := hz.stabilizer (unit_in_residue q hu) (S := {j | j.val ∈ S}) i.property
    (U.coverWeyl τ).val hw (U.inertia_fixes q hτ)
  refine he.resolve_left fun h => hn (U.coverWeyl_injective ?_)
  rw [map_one]
  exact Subtype.ext h

theorem exists_inertia_reflection (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x)) :
    ∃ i : S, SimpleZeroAt q (U.lift.integralVector (D.datum.root i)) ∧
      ∃ τ ∈ q.inertia Gal(U.T/E), τ ≠ 1 ∧ (U.coverWeyl τ).val = D.datum.reflection i := by
  obtain ⟨⟨i, hi⟩, hw⟩ := U.rootWall_of_simple q hW hs
  obtain ⟨τ, hτ, hn⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left
    (U.inertia_ne_bot_of_simple q hs)
  exact ⟨i, (hw i hi).2, τ, hτ, hn, U.inertia_reflection q hW hs i hi hτ hn⟩

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
