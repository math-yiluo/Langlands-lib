import Langlands.Covering.KazhdanPatterson.KPResidueBlocks
import Langlands.Covering.KazhdanPatterson.KPArtinianPowerRoot
import Mathlib.RingTheory.Artinian.Ring

/-! # Testing the adjusted commutator on a finite algebra -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.KPCommutatorData

open BaseChange JacquetLanglands
open scoped Classical
attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal

variable {F R A : Type} [Field F] [CommRing R] [CommGroup A] {H : Fˣ →* Fˣ →* A}
  (D : KPCommutatorData H) {r n : ℕ} {c : ℤ}

private theorem units_surjective [IsArtinianRing R] [IsReduced R]
    (w : ∀ m : MaximalSpectrum R, (R ⧸ m.asIdeal)ˣ) :
    ∃ u : Rˣ, ∀ m, kpResidueUnit m u = w m := by
  let e := IsArtinianRing.equivPi R
  let y : (∀ m : MaximalSpectrum R, R ⧸ m.asIdeal)ˣ :=
    ⟨fun m => (w m).val, fun m => ↑(w m)⁻¹, funext fun m => (w m).val_inv,
      funext fun m => (w m).inv_val⟩
  exact ⟨Units.map e.symm.toMonoidHom y, fun m => Units.ext (congrFun (e.apply_symm_apply y.val) m)⟩

private theorem factor_one {I : Type} {k : ℕ} (hk : k ≤ r) (h1 : KPMezoAssumptionOne n r c)
    (hA : ∀ a : A, a ^ n = 1) (m : Fin k → I) (p : I) (hp : p ∈ Set.range m)
    (f : I → A) (hf : ∀ q, q ≠ p → f q = 1) (h : ∏ i, f (m i) = 1) : f p = 1 := by
  let S := Finset.univ.filter fun i => m i = p
  have hs : 1 ≤ S.card := by
    obtain ⟨i, hi⟩ := hp
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hle : S.card ≤ r := (Finset.card_le_univ S).trans (by simpa using hk)
  have hc : n.Coprime S.card := by
    rcases hs.eq_or_lt with h' | h'
    · rw [← h']; exact Nat.coprime_one_right _
    exact (h1 _ h' hle).1
  have he : f p ^ S.card = 1 := calc
    _ = ∏ _i ∈ S, f p := (Finset.prod_const _).symm
    _ = ∏ i ∈ S, f (m i) := Finset.prod_congr rfl fun i hi =>
      congrArg f (Finset.mem_filter.mp hi).2.symm
    _ = ∏ i, f (m i) := Finset.prod_subset (Finset.subset_univ _) fun i hi hni =>
      hf _ fun heq => hni (Finset.mem_filter.mpr ⟨hi, heq⟩)
    _ = 1 := h
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hA (f p))) (orderOf_dvd_of_pow_eq_one he)
  rw [hc.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

/-- The left radical on every finite extension is contained in the power subgroup. -/
def FieldPowerCriterion (n : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] (a : Eˣ),
    (∀ b, D.fieldPairing E a b = 1) → ∃ w : Eˣ, w ^ n = a

variable [Algebra F R] [FiniteDimensional F R]

/-- Over a reduced algebra, triviality against its own units suffices to
extract a root in the represented algebra under the rank coprimalities. -/
theorem reduced_root [IsReduced R] (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c)
    (hA : ∀ a : A, a ^ n = 1)
    (hfield : D.FieldPowerCriterion n)
    (ρ : R →ₐ[F] Matrix (Fin r) (Fin r) F) (u : Rˣ)
    (h : ∀ v : Rˣ, D.adjusted (Units.map ρ.toMonoidHom u) (Units.map ρ.toMonoidHom v) = 1) :
    ∃ w : Rˣ, (Units.map ρ.toMonoidHom w) ^ n = Units.map ρ.toMonoidHom u := by
  let : IsArtinianRing R := .of_finite F R
  obtain ⟨k, m, hk, hpair, hdetect⟩ := D.adjusted_residues hr ρ
  have hroot (p : MaximalSpectrum R) : ∃ w : (R ⧸ p.asIdeal)ˣ,
      p ∈ Set.range m → w ^ n = kpResidueUnit p u := by
    by_cases hp : p ∈ Set.range m
    · suffices ∃ w, w ^ n = kpResidueUnit p u by
        obtain ⟨w, hw⟩ := this
        exact ⟨w, fun _ => hw⟩
      apply hfield (R ⧸ p.asIdeal)
      intro b
      obtain ⟨v, hv⟩ := units_surjective (R := R) (Pi.mulSingle p b)
      let f (q : MaximalSpectrum R) :=
        D.fieldPairing (R ⧸ q.asIdeal) (kpResidueUnit q u) (kpResidueUnit q v)
      have he : f p = 1 := by
        apply factor_one hk h1 hA m p hp f
        · intro q hq
          unfold f
          rw [hv, Pi.mulSingle_eq_of_ne hq, map_one]
        exact (hpair u v).symm.trans (h v)
      unfold f at he
      rwa [hv, Pi.mulSingle_eq_same] at he
    exact ⟨1, fun h' => (hp h').elim⟩
  choose w hw using hroot
  obtain ⟨t, ht⟩ := units_surjective w
  refine ⟨t, ?_⟩
  rw [← map_pow]
  apply hdetect
  intro i
  rw [map_pow, ht]
  exact hw _ ⟨i, rfl⟩

variable [CharZero F] [NeZero n]

private theorem section_mod_nilradical (F R : Type) [Field F] [CharZero F] [CommRing R]
    [Algebra F R] [FiniteDimensional F R] :
    ∃ σ : (R ⧸ nilradical R) →ₐ[F] R, ∀ x, Ideal.Quotient.mk (nilradical R) (σ x) = x := by
  let : IsArtinianRing R := .of_finite F R
  let S := R ⧸ nilradical R
  have : Algebra.Etale F S := by
    apply (Algebra.Etale.iff_exists_algEquiv_prod F S).mpr
    exact ⟨MaximalSpectrum R, inferInstance, fun m => R ⧸ m.asIdeal, inferInstance,
      inferInstance, (IsArtinianRing.quotNilradicalEquivPi R).restrictScalars F,
      fun _ => ⟨inferInstance, inferInstance⟩⟩
  let h : IsNilpotent (nilradical R) := IsArtinianRing.isNilpotent_nilradical
  exact ⟨Algebra.FormallySmooth.lift _ h (AlgHom.id F S),
    Algebra.FormallySmooth.mk_lift _ h (AlgHom.id F S)⟩

private theorem root_of_equal_residues (F : Type) [Field F] [CharZero F] [Algebra F R]
    [FiniteDimensional F R] (n : ℕ) [NeZero n] (u v : Rˣ)
    (h : Ideal.Quotient.mk (nilradical R) u.val = Ideal.Quotient.mk (nilradical R) v.val) :
    ∃ w : Rˣ, w ^ n * v = u := by
  let : IsArtinianRing R := .of_finite F R
  have hn : IsUnit (n : R) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : F) ≠ 0)).map
      (algebraMap F R)
  have hr (m : MaximalSpectrum R) : ∃ b : R ⧸ m.asIdeal,
      b ^ n = Ideal.Quotient.mk m.asIdeal (u / v).val := by
    have he : kpResidueUnit m u = kpResidueUnit m v :=
      Units.ext (congrFun (congrArg (IsArtinianRing.quotNilradicalEquivPi R) h) m)
    refine ⟨1, ?_⟩
    change 1 ^ n = (kpResidueUnit m (u / v)).val
    rw [one_pow, map_div, he, div_self', Units.val_one]
  obtain ⟨b, hb⟩ := exists_pow_of_maximal hn (u / v).isUnit hr
  have hu : IsUnit b := (isUnit_pow_iff (NeZero.ne n)).mp (hb.symm ▸ (u / v).isUnit)
  refine ⟨hu.unit, eq_div_iff_mul_eq'.mp (Units.ext ?_)⟩
  rw [Units.val_pow_eq_pow_val]
  exact hb

omit [CharZero F] in
private theorem adjusted_pow_left {x y : GeneralLinear r F} (h : Commute x y) (l : ℕ) :
    D.adjusted (x ^ l) y = D.adjusted x y ^ l := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ, D.mul_left (h.pow_left l) h, ih, pow_succ]

/-- Extract a root in the image of an arbitrary finite commutative algebra.
A section of the reduced quotient separates off a principal unit. -/
theorem artinian_root (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c)
    (hA : ∀ a : A, a ^ n = 1)
    (hfield : D.FieldPowerCriterion n)
    (ρ : R →ₐ[F] Matrix (Fin r) (Fin r) F) (u : Rˣ)
    (h : ∀ v : Rˣ, D.adjusted (Units.map ρ.toMonoidHom u) (Units.map ρ.toMonoidHom v) = 1) :
    ∃ w : Rˣ, (Units.map ρ.toMonoidHom w) ^ n = Units.map ρ.toMonoidHom u := by
  let S := R ⧸ nilradical R
  obtain ⟨σ, hσ⟩ := section_mod_nilradical F R
  let j := Units.map σ.toMonoidHom
  let a : Sˣ := Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom u
  obtain ⟨w, hw⟩ := root_of_equal_residues F n u (j a) (hσ a.val).symm
  let f := Units.map ρ.toMonoidHom
  have hc (b d : Rˣ) : Commute (f b) (f d) := (Commute.all b d).map f
  have hh (b : Sˣ) : D.adjusted (f (j a)) (f (j b)) = 1 := by
    have h' : D.adjusted (f u) (f (j b)) = 1 := h _
    rw [← hw, map_mul, map_pow, D.mul_left ((hc _ _).pow_left n) (hc _ _),
      D.adjusted_pow_left (hc _ _), hA, one_mul] at h'
    exact h'
  let : IsArtinianRing R := .of_finite F R
  have : IsReduced (R ⧸ nilradical R) := by
    let e := IsArtinianRing.quotNilradicalEquivPi R
    constructor
    intro x hx
    apply e.injective
    rw [map_zero]
    exact funext fun m => (hx.map ((Pi.evalRingHom _ m).comp e.toRingHom)).eq_zero
  obtain ⟨t, ht⟩ := D.reduced_root hr h1 hA hfield (ρ.comp σ) a hh
  change f (j t) ^ n = f (j a) at ht
  refine ⟨w * j t, ?_⟩
  change f (w * j t) ^ n = f u
  rw [map_mul, (hc _ _).mul_pow, ht, ← map_pow, ← map_mul, hw]

/-- The adjusted commutator detects powers on every centralizer, with no
condition on the Jordan blocks of the matrix. -/
theorem general_root (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c)
    (hA : ∀ a : A, a ^ n = 1)
    (hfield : D.FieldPowerCriterion n)
    (g : GeneralLinear r F) (h : ∀ y, Commute g y → D.adjusted g y = 1) :
    ∃ w : GeneralLinear r F, w ^ n = g := by
  let R := AdjoinRoot g.val.charpoly
  let : Module.Finite F R := g.val.charpoly_monic.finite_adjoinRoot
  let ρ := charpolyRootEvaluation g.val
  let u : Rˣ := (isUnit_charpolyRoot g).unit
  let f := Units.map ρ.toMonoidHom
  have he : f u = g := Units.ext (charpolyRootEvaluation_root _)
  have hh (v : Rˣ) : D.adjusted (f u) (f v) = 1 := by
    have hc := (Commute.all u v).map f
    rw [he] at hc ⊢
    exact h _ hc
  obtain ⟨w, hw⟩ := D.artinian_root hr h1 hA hfield ρ u hh
  exact ⟨f w, hw.trans he⟩

end Langlands.KazhdanPatterson.KPCommutatorData
