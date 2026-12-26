import Langlands.Endoscopy.Weighted.DiagonalUniformizer

/-! # Closed points on the marked fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
  {n : ℕ} (P : DiagonalPencil k K n) (s : Bool) [NeZero n]

include P in
private theorem descend_root {L : Type*} [Field L] [Algebra K L] {x : L} {y : K}
    (hy : y ≠ 0) (he : x ^ n = algebraMap K L (y ^ n)) : ∃ z : K, algebraMap K L z = x := by
  let j := algebraMap K L
  have hy' : j y ≠ 0 := (map_ne_zero_iff j j.injective).mpr hy
  have hu : (x / j y) ^ n = 1 := by
    rw [div_pow, ← map_pow, he, div_self ((map_ne_zero_iff j j.injective).mpr (pow_ne_zero _ hy))]
  obtain ⟨m, _, hm⟩ := (P.primitive.map_of_injective j.injective).eq_pow_of_pow_eq_one hu
  exact ⟨P.ζ ^ m * y, by rw [map_mul, map_pow]; exact (eq_div_iff hy').mp hm⟩

private theorem factor_point {L : Type u} [Field L] [Algebra K L]
    (f : P.Patch s →ₐ[K] L) (ht : f ((P.chart s).t n) = 0) :
    ∃ o : P.FibrePoint s, ∀ a, algebraMap K L (o.val a) = f a := by
  let D := P.chart s
  have h (i) : ∃ z : K, algebraMap K L z = f (D.z n i) := by
    have he : P.origin s (D.z n i) ^ n = D.a i := by
      rw [← map_pow, D.z_pow, DiagonalChart.rhs, map_add, map_mul, map_pow, P.origin_t,
        zero_pow (NeZero.ne n), mul_zero, add_zero, AlgHom.commutes]
      rfl
    have hn : P.origin s (D.z n i) ≠ 0 := by
      intro h0
      exact D.ne i (he.symm.trans (by rw [h0, zero_pow (NeZero.ne n)]))
    apply P.descend_root hn
    rw [he, ← map_pow, D.z_pow, DiagonalChart.rhs, map_add, map_mul, map_pow, ht,
      zero_pow (NeZero.ne n), mul_zero, add_zero, AlgHom.commutes]
  choose z hz using h
  have hh (i) : z i ^ n = D.rhs n (0 : K) i := by
    apply (algebraMap K L).injective
    rw [map_pow, hz, ← map_pow, D.z_pow, DiagonalChart.rhs, DiagonalChart.rhs,
      map_add, map_mul, map_pow, ht, map_add, map_mul, map_pow, map_zero]
    simp [NeZero.ne n]
    exact f.commutes _
  let o : P.FibrePoint s := ⟨D.lift n 0 z hh, D.lift_t n 0 z hh⟩
  have hfg : (Algebra.ofId K L).comp o.val = f := by
    apply D.hom_ext n
    · rw [AlgHom.comp_apply, o.property, map_zero, ht]
    · intro i
      change algebraMap K L (D.lift n 0 z hh (D.z n i)) = _
      rw [D.lift_z, hz]
  exact ⟨o, fun a => DFunLike.congr_fun hfg a⟩

private theorem residue_with_constants (k K : Type u) [Field k] [Field K] [Algebra k K] [Finite K]
    {A : Type u} [CommRing A] [Algebra k A] (Q : Ideal A) [Q.IsMaximal] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k K L)
      (g : A →ₐ[k] L), ∀ a, g a = 0 ↔ a ∈ Q := by
  let H := A ⧸ Q
  let : Field H := Ideal.Quotient.field Q
  let L := AlgebraicClosure H
  let g : A →ₐ[k] L := (IsScalarTower.toAlgHom k H L).comp (Ideal.Quotient.mkₐ k Q)
  let j : K →ₐ[k] L := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, g, ?_⟩
  intro a
  change algebraMap H L (Ideal.Quotient.mk Q a) = 0 ↔ _
  rw [map_eq_zero_iff _ (algebraMap H L).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Every closed point on the marked fibre is represented by a split fibre point. -/
theorem exists_fibrePoint (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal]
    (ht : P.parameter s ∈ Q) : ∃ o : P.FibrePoint s, o.place = Q := by
  obtain ⟨L, _, _, _, _, g, hg⟩ := residue_with_constants k K Q
  let f := ((AlgHom.liftEquiv k K _ L) g).comp (P.splitEquiv s).symm.toAlgHom
  have hf (a : P.rationalPatch s) : f a.val = 0 ↔ a ∈ Q := by
    simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, splitEquiv_symm_fixed,
      AlgHom.liftEquiv_tmul, one_smul]
    exact hg a
  obtain ⟨o, ho⟩ := P.factor_point s f ((hf _).mpr ht)
  refine ⟨o, ?_⟩
  ext a
  change o.val a.val = 0 ↔ _
  rw [← map_eq_zero_iff _ (algebraMap K L).injective, ho, hf]

/-- Closed points of the quotient chart in its marked fibre. -/
def zeroFibre : Set (Ideal (P.deckFixed s)) :=
  {q | q.IsMaximal ∧ P.fixedParameter s ∈ q}

theorem zeroFibre_eq : P.zeroFibre s = Set.range (FibrePoint.basePlace (P := P) (s := s)) := by
  ext q
  constructor
  · rintro ⟨hq, ht⟩
    obtain ⟨Q, hQ, ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := P.rationalPatch s) q
    have he : q = Q.under (P.deckFixed s) := ho.over
    rw [he] at ht
    obtain ⟨o, rfl⟩ := P.exists_fibrePoint s Q ht
    exact ⟨o, o.basePlace_eq_under.trans he.symm⟩
  · rintro ⟨o, rfl⟩
    exact ⟨inferInstance, o.fixedParameter_mem_basePlace⟩

theorem zeroFibre_finite : (P.zeroFibre s).Finite := by
  rw [P.zeroFibre_eq]
  exact Set.finite_range _

variable {P s}

omit [NeZero n] in
theorem FibrePoint.basePlace_move (o : P.FibrePoint s) (g : Gal(K/k) × rootsOfUnity n K) :
    (o.move g).basePlace = o.basePlace := by
  ext a
  rw [FibrePoint.mem_basePlace, FibrePoint.mem_basePlace]
  change (o.conjugate g.1).residue (P.rationalDeck s g.2 a.val) = 0 ↔ o.val a.val.val = 0
  rw [a.property, FibrePoint.residue_apply, FibrePoint.conjugate_apply, show P.transport s g.1⁻¹ a.val.val =
    a.val.val from a.val.property _, map_eq_zero_iff _ g.1.injective]

end Langlands.Endoscopy.Weighted.DiagonalPencil
