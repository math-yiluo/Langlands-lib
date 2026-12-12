import Langlands.BaseChange.Unitary.CompletedUnramifiedFieldChart
import Langlands.BaseChange.Unitary.SimilitudeEtaleCycle
import Mathlib.Data.ZMod.Units

/-! # Arithmetic cycle coordinates on an unramified étale algebra -/

noncomputable section

set_option autoImplicit false

open Topology ValuativeRel
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

private theorem exists_coprime_lift {d l j : ℕ} (h : d ∣ l) (hl : 0 < l)
    (hj : j.Coprime d) : ∃ k : ℕ, k.Coprime l ∧ k ≡ j [MOD d] := by
  let : NeZero l := ⟨hl.ne'⟩
  let u := ZMod.unitOfCoprime j hj
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective h u
  refine ⟨(v : ZMod l).val, ZMod.val_coe_unit_coprime v, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hm := congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val (v : ZMod l))
  rw [map_natCast] at hm
  exact hm.trans (congrArg Units.val hv)

private theorem cyclic_coprime_pow {F L : Type*} [Field F] [CommRing L] [Algebra F L]
    {σ : L ≃ₐ[F] L} {l j : ℕ} (h : IsCyclicAlgebra σ l) (hj : j.Coprime l) :
    IsCyclicAlgebra (σ ^ j) l := by
  have hord := h.2.2.2.1
  have hj' : j.Coprime (orderOf σ) := hord.symm ▸ hj
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime hj'
  refine ⟨h.1, h.2.1, h.2.2.1, hj'.symm.orderOf_pow.trans hord, fun x hx => ?_⟩
  have hfix (k : ℕ) : ((σ ^ j) ^ k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  exact h.2.2.2.2 x (ha ▸ hfix a)

private theorem wrap_power {F L B : Type*} [Field F] [CommRing L] [Field B]
    [Algebra F L] [Algebra F B] {σ : L ≃ₐ[F] L} {τ : B ≃ₐ[F] B}
    {m : ℕ} {c : L ≃ₐ[F] (Fin (m + 1) → B)} {π : L →ₐ[F] B}
    (hc : ∀ (x : L) (i : Fin (m + 1)), c x i = π ((σ ^ i.val) x))
    (hw : ∀ x : L, c (σ x) (Fin.last m) = τ (c x 0))
    (a : ℕ) (x : L) : π (((σ ^ (m + 1)) ^ a) x) = (τ ^ a) (π x) := by
  have h₁ (y : L) : π ((σ ^ (m + 1)) y) = τ (π y) := by
    rw [pow_succ, AlgEquiv.mul_apply, ← Fin.val_last m, ← hc, hw, hc]
    rfl
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ' (σ ^ (m + 1)), pow_succ' τ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h₁, ih]

variable {F : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)
  (σ : E.L ≃ₐ[F] E.L) (l : ℕ)

/-- A cycle with arithmetic Frobenius at its wrap. The prescribed generator is a
coprime power of the cycle generator. -/
structure CompletedScalarCycle where
  generator : E.L ≃ₐ[F] E.L
  power : ℕ
  coprime : power.Coprime l
  generator_pow : generator ^ power = σ
  cycle : E.Cycle generator l
  chart : CompletedUnramifiedFieldChart F (E.B cycle.index)
  wrap_eq : cycle.fieldAction = chart.arithmetic

namespace CompletedScalarCycle

/-- Reorient the cycle so that one full turn is arithmetic Frobenius on the field. -/
theorem nonempty (hσ : IsCyclicAlgebra σ l) : Nonempty (CompletedScalarCycle E σ l) := by
  classical
  let i : E.I := Classical.choice inferInstance
  let π := Pi.evalAlgHom F (fun j => E.B j) i
  have hπ : Function.Surjective π := fun b => ⟨Pi.single i b, Pi.single_eq_same i b⟩
  obtain ⟨m, d, c, τ, hd, hτ, hc, hshift, hw⟩ := exists_cyclicCoordinates hσ hπ
  let : FiniteDimensional F (E.B i) := hτ.1
  obtain ⟨Q⟩ := CompletedUnramifiedFieldChart.nonempty_of_unramified F (E.B i)
    (E.continuous_componentAlgebraMap i) (E.unramified i)
  obtain ⟨r, hr⟩ := Q.powers_arithmetic τ
  have ho : orderOf Q.arithmetic = d := Q.order_arithmetic.trans hτ.2.1
  have hrc : r.Coprime d := by
    have h := hτ.2.2.2.1
    rw [← hr, orderOf_pow, ho, Nat.div_eq_self] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm]; exact h.resolve_left hτ.pos.ne')
  have hdl : d ∣ l := hd ▸ dvd_mul_left d (m + 1)
  obtain ⟨j, hj, hjr⟩ := exists_coprime_lift hdl hσ.pos hrc
  have hjτ : Q.arithmetic ^ j = τ := by
    rw [← hr, pow_eq_pow_iff_modEq, ho]
    exact hjr
  have hoσ := hσ.2.2.2.1
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime (x := σ) (hoσ.symm ▸ hj)
  have hja : j * a ≡ 1 [MOD l] := by
    rw [← hoσ, ← pow_eq_pow_iff_modEq (x := σ), pow_mul, ha, pow_one]
  have haσ : (σ ^ a) ^ j = σ := by rw [← pow_mul, mul_comm a j, pow_mul, ha]
  have hac : a.Coprime l := by
    have hσj := cyclic_coprime_pow hσ hj
    have hfinite : IsOfFinOrder (σ ^ j) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨l, hσj.pos, hσj.pow_eq_one⟩
    have h := hσ.2.2.2.1
    rw [← ha, IsOfFinOrder.orderOf_pow (σ ^ j) a hfinite, hσj.2.2.2.1, Nat.div_eq_self] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm]; exact h.resolve_left hσ.pos.ne')
  have hτa : τ ^ a = Q.arithmetic := by
    rw [← hjτ, ← pow_mul]
    have hp : Q.arithmetic ^ (j * a) = Q.arithmetic ^ 1 :=
      pow_eq_pow_iff_modEq.mpr (ho.symm ▸ Nat.ModEq.of_dvd hdl hja)
    exact hp.trans (pow_one _)
  obtain ⟨m', d', c', τ', hd', hτ', hc', hshift', hw'⟩ :=
    exists_cyclicCoordinates (cyclic_coprime_pow hσ hac) hπ
  have hdd : d' = d := hτ'.2.1.symm.trans hτ.2.1
  have hmm : m' = m := by
    have he : (m' + 1) * d = (m + 1) * d := by rw [← hdd, hd', hdd, hd]
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hτ.pos he)
  have hτeq : τ' = Q.arithmetic := by
    apply AlgEquiv.ext
    intro b
    obtain ⟨x, rfl⟩ := hπ b
    have hp := wrap_power hc' hw' 1 x
    rw [pow_one, pow_one] at hp
    rw [← hp, hmm, ← pow_mul, mul_comm a (m + 1), pow_mul, wrap_power hc hw, hτa]
  exact ⟨⟨σ ^ a, j, hj, haσ, ⟨i, m', d', τ', c', hd', hτ', hshift', hw'⟩, Q, hτeq⟩⟩

variable {E σ l} (A : CompletedScalarCycle E σ l)

local notation "K" => FractionRing (Integers F)

/-- Evaluate the scalar cycle in the completed field, one component at a time. -/
def coordinate (i : Fin (A.cycle.lengthPred + 1)) : E.L →+* K :=
  A.chart.embedding.fieldMap.comp
    ((Pi.evalRingHom (fun _ => E.B A.cycle.index) i).comp A.cycle.coordinates.toRingHom)

theorem coordinate_algebraMap (P : CompletedUnramifiedFieldChart F F)
    (i : Fin (A.cycle.lengthPred + 1)) :
    (A.coordinate i).comp (algebraMap F E.L) = P.embedding.fieldMap := by
  apply RingHom.ext
  intro x
  change A.chart.embedding.fieldMap (A.cycle.coordinates (algebraMap F E.L x) i) = _
  rw [A.cycle.coordinates.commutes]
  exact DFunLike.congr_fun (A.chart.base_map_eq P) x

theorem coordinate_shift (x : E.L) (i : Fin A.cycle.lengthPred) :
    A.coordinate i.castSucc (A.generator x) = A.coordinate i.succ x :=
  congrArg A.chart.embedding.fieldMap (A.cycle.shift x i)

theorem coordinate_wrap (x : E.L) :
    A.coordinate (Fin.last A.cycle.lengthPred) (A.generator x) =
      fractionArithmeticFrobenius F (A.coordinate 0 x) := by
  change A.chart.embedding.fieldMap (A.cycle.coordinates (A.generator x) _) =
    fractionArithmeticFrobenius F (A.chart.embedding.fieldMap (A.cycle.coordinates x 0))
  rw [A.cycle.wrap, A.chart.embedding.map_frobenius, A.wrap_eq]
  rfl

theorem isEmbedding_coordinates :
    letI := A.chart.embedding.isDomain
    letI := A.chart.embedding.isDVR
    letI := frobeniusCompletionTopology F
    IsEmbedding (fun x : E.L => fun i => A.coordinate i x) := by
  let := A.chart.embedding.isDomain
  let := A.chart.embedding.isDVR
  let := frobeniusCompletionTopology F
  let e : E.L ≃ₜ (Fin (A.cycle.lengthPred + 1) → E.B A.cycle.index) :=
    { A.cycle.coordinates.toEquiv with
      continuous_toFun := A.cycle.continuous_coordinates
      continuous_invFun := A.cycle.continuous_coordinates_symm }
  exact (IsEmbedding.piMap fun _ : Fin (A.cycle.lengthPred + 1) =>
    A.chart.embedding.isEmbedding).comp e.isEmbedding

/-- After one turn for each field degree, the fixed scalars are the original étale algebra. -/
theorem fixed_coordinates (x : Fin (A.cycle.lengthPred + 1) → K) :
    (∀ i, (fractionArithmeticFrobenius F ^ A.cycle.fieldDegree) (x i) = x i) ↔
      ∃ s : E.L, ∀ i, A.coordinate i s = x i := by
  have hdeg := A.cycle.cyclic.2.1
  have hx (i : Fin (A.cycle.lengthPred + 1)) :
      (fractionArithmeticFrobenius F ^ A.cycle.fieldDegree) (x i) = x i ↔
        x i ∈ Set.range A.chart.embedding.fieldMap := by
    rw [← A.chart.embedding.fixedField]
    change _ ↔ (fractionArithmeticFrobenius F ^ Module.finrank F (E.B A.cycle.index)) (x i) = x i
    rw [hdeg]
  constructor
  · intro h
    choose b hb using fun i => (hx i).1 (h i)
    refine ⟨A.cycle.coordinates.symm b, fun i => ?_⟩
    change A.chart.embedding.fieldMap (A.cycle.coordinates (A.cycle.coordinates.symm b) i) = x i
    rw [A.cycle.coordinates.apply_symm_apply, hb]
  · rintro ⟨s, hs⟩ i
    exact (hx i).2 ⟨A.cycle.coordinates s i, hs i⟩

end CompletedScalarCycle

end Langlands.BaseChange.Unitary
