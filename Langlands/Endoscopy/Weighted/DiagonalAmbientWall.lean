import Langlands.Endoscopy.Weighted.DiagonalRootWall
import Langlands.Endoscopy.Weighted.DiagonalTransverseRamification

/-! # Ambient root hyperplanes above transverse zeros -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

section Orders
variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    [IsDedekindDomain A] [IsDedekindDomain C] [Module.IsTorsionFree A C]
    (q : Ideal C) [q.IsPrime]

theorem SimpleZeroAt.map_order {a : A} (ha : SimpleZeroAt (q.under A) a) :
    Prime q ∧ emultiplicity q (Ideal.span {algebraMap A C a}) = ↑(q.ramificationIdx A) := by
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
  have hq' := Ideal.prime_of_isPrime hq inferInstance
  have he := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (I := Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha0)
    (Ideal.prime_of_isPrime hp inferInstance).irreducible hq'.irreducible hq
  rw [Ideal.map_span, Set.image_singleton, hm, Nat.cast_one, mul_one,
    Ideal.ramificationIdx'_eq_ramificationIdx p q hp] at he
  exact ⟨hq', he⟩

private theorem double_factorization (a b : A) (d : ℕ)
    (h : (SimpleZeroAt (q.under A) a ∧ b ∉ q.under A ∧ q.ramificationIdx A = 2) ∨
      (a ∉ q.under A ∧ SimpleZeroAt (q.under A) b ∧ q.ramificationIdx A = 1)) :
    DoubleZeroAt q (algebraMap A C (a * (-1)^d * b^2)) := by
  let f := algebraMap A C
  have h0 (z : A) (hz : z ∉ q.under A) : emultiplicity q (Ideal.span {f z}) = 0 := by
    rw [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hz
  have hm : Prime q ∧ emultiplicity q (Ideal.span {f a}) +
      ↑(2 : ℕ) * emultiplicity q (Ideal.span {f b}) = 2 := by
    rcases h with ⟨ha, hb, hr⟩ | ⟨ha, hb, hr⟩
    · obtain ⟨hq, he⟩ := ha.map_order q
      exact ⟨hq, by simp [h0 b hb, f, he, hr]⟩
    · obtain ⟨hq, he⟩ := hb.map_order q
      exact ⟨hq, by simp [h0 a ha, f, he, hr]⟩
  have hs : Ideal.span {f ((-1)^d)} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr (((isUnit_one.neg).pow d).map f)
  have he : emultiplicity q (Ideal.span {f (a * (-1)^d * b^2)}) = 2 := by
    rw [map_mul, map_mul, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton, hs, Ideal.mul_top, map_pow, ← Ideal.span_singleton_pow,
      emultiplicity_mul hm.1, emultiplicity_pow hm.1]
    exact hm.2
  change DoubleZeroAt q (f _)
  unfold DoubleZeroAt
  simp only [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    pow_dvd_iff_le_emultiplicity, he]
  norm_num

end Orders

private theorem double_ambient {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] (E : Type*) [Field E] [Algebra A E]
    [IsFractionRing A E] [Algebra E L] [IsScalarTower A E L] [FiniteDimensional E L]
    [IsGalois E L] (q : @Ideal (integralClosure A L)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]
    {ι : Type*} [Fintype ι] (z : ι → integralClosure A L) (a b : A) (d : ℕ)
    (h : (SimpleZeroAt (chartContraction q) a ∧ b ∉ chartContraction q ∧
      chartRamificationIdx q = 2) ∨ (a ∉ chartContraction q ∧
      SimpleZeroAt (chartContraction q) b ∧ chartRamificationIdx q = 1))
    (he : algebraMap A L (a * (-1)^d * b^2) = ∏ i, (z i : L)) : DoubleZeroAt q (∏ i, z i) := by
  have := integralClosure.isDedekindDomain A E L
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  have eq : algebraMap A (integralClosure A L) (a * (-1)^d * b^2) = ∏ i, z i := by
    apply Subtype.ext
    change algebraMap A L _ = (integralClosure A L).val (∏ i, z i)
    rw [map_prod]
    exact he
  rw [← eq]
  exact double_factorization q a b d h

private theorem product_mem_iff {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsPrime] {ι : Type*} [Fintype ι] (z : ι → integralClosure A L) (a : A)
    (he : algebraMap A L a = ∏ i, (z i : L)) :
    a ∈ chartContraction q ↔ ∃ i, algebraMap _ q.ResidueField (z i) = 0 := by
  have eq : algebraMap A (integralClosure A L) a = ∏ i, z i := by
    apply Subtype.ext
    change algebraMap A L a = (integralClosure A L).val (∏ i, z i)
    rw [map_prod]
    exact he
  rw [chartContraction, Ideal.mem_under, eq, Ideal.IsPrime.prod_mem_iff]
  simp only [Finset.mem_univ, true_and, Ideal.algebraMap_residueField_eq_zero]

private theorem map_factorization {A C : Type*} [CommRing A] [CommRing C]
    {F : Type*} [FunLike F A C] [RingHomClass F A C] (f : F) (a b : A) (d : ℕ) :
    f (a * (-1)^d * b^2) = f a * (-1)^d * f b^2 := by
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow]

namespace FiniteLift
universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)
    (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]

local notation "A" => B.twist.P.rationalPatch true

/-- The ambient reduction lies on the root hyperplane through `i` alone,
and its defining root has a simple zero on the normalization. -/
def SimpleWall (i : D.I) : Prop := ToralRootWall (U.reductionAt q) i ∧
  SimpleZeroAt q (U.lift.integralVector (D.datum.root i))

theorem endoscopic_mem_iff : B.chartEndoscopicDiscriminant x ∈ chartContraction q ↔
    ∃ i : S, U.reductionAt q (D.datum.root i) = 0 := by
  let _ := Fintype.ofFinite S
  apply product_mem_iff q (fun i : S => U.lift.integralVector (D.datum.root i))
  let y := fun i => B.twist.P.sectionComponent true (x i)
  change IsScalarTower.toAlgHom B.k A U.T (aeval y (R.endoscopicDiscriminant B.data.T)) = _
  rw [comp_aeval_apply]
  exact R.aeval_endoscopicDiscriminant B.data.T U.lift.image

theorem endoscopic_iff_of_wall {i : D.I} (hi : U.SimpleWall q i) :
    B.chartEndoscopicDiscriminant x ∈ chartContraction q ↔ i ∈ S := by
  rw [U.endoscopic_mem_iff q]
  refine ⟨?_, fun h => ⟨⟨i, h⟩, hi.1.1⟩⟩
  rintro ⟨j, hj⟩
  rcases hi.1.2 j hj with h | h
  · exact D.datum.root.injective h ▸ j.property
  · have he : D.datum.reflectionPerm j j = i := by
      apply D.datum.root.injective
      rw [D.datum.root_reflectionPerm, D.datum.reflection_apply_self, h, neg_neg]
    exact he ▸ R.endoscopic_closed.reflect _ j.property _ j.property

variable {r : TameResultant B.k D.datum R.endoscopicDatum}

theorem ambientWall_of_transverse (hs : Transverse.{u,v,u} B r x)
    (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hd : B.chartDiscriminant r x ∈ chartContraction q) :
    (∃ i, U.SimpleWall q i) ∧ ∀ i, U.reductionAt q (D.datum.root i) = 0 → U.SimpleWall q i := by
  let _ := Fintype.ofFinite D.I
  let z := fun i => U.lift.integralVector (D.datum.root i)
  have hz : DoubleZeroAt q (∏ i, z i) := by
    refine double_ambient E q z (B.chartEndoscopicDiscriminant x) (B.chartResultant r x)
      r.half.card ?_ ?_
    · rcases hs.chart_cases (chartContraction q) ht with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (h hd).elim
      · exact .inl ⟨ha, hb, U.ramification_eq_two q hW ha⟩
      · exact .inr ⟨ha, hb, U.ramification_of_endoscopic q hW ha⟩
    · let y := fun i => B.twist.P.sectionComponent true (x i)
      have he : algebraMap A U.T (aeval y (R.endoscopicChart.ambientDiscriminant B.data.T)) =
          ∏ i, (z i : U.T) := by
        change IsScalarTower.toAlgHom B.k A U.T (aeval y _) = _
        rw [comp_aeval_apply]
        exact R.aeval_ambientDiscriminant B.data.T U.lift.image
      rw [R.ambientDiscriminant_factorization B.data.T r,
        map_factorization (aeval (R := B.k) y)] at he
      exact he
  obtain ⟨⟨i, hi⟩, hw⟩ := DoubleZeroAt.rootWall (D := D) q z (U.reductionAt q)
    (fun _ => Ideal.algebraMap_residueField_eq_zero) hz
  exact ⟨⟨i, hw i hi⟩, hw⟩

theorem inertia_iff_of_wall (hs : Transverse.{u,v,u} B r x)
    (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) {i : D.I} (hi : U.SimpleWall q i) :
    q.inertia Gal(U.T/E) = ⊥ ↔ i ∉ S := by
  rw [U.transverse_inertia_iff q hs ht hW, U.endoscopic_iff_of_wall q hi]

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
