import Langlands.Global.Arithmetic.TotallyRealGrunwaldWangStatement
import Langlands.Global.Arithmetic.CharacterPrescriptionReduction
import Langlands.Global.Arithmetic.GrunwaldWangTwoPowerDescent

/-! # Exact-exponent character prescription over totally real fields -/

noncomputable section

open Filter
open scoped NumberField

namespace Langlands.Global

open Arithmetic.LocalPowerDescent Arithmetic.PowerDescent BaseChange.Unitary

private theorem prescription_power_comap_le_ker
    (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) (n : ℕ)
    (η : (v : S) → (FiniteCompletion K v.val)ˣ →ₜ* ℂˣ)
    (hη : ∀ v, η v ^ n = 1)
    (hlocal : ∀ a : Kˣ,
      (∀ v : FinitePlace K, v ∉ S → ∃ b : (FiniteCompletion K v)ˣ,
        b ^ n = Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom a) →
      ∀ v : S, ∃ b : (FiniteCompletion K v.val)ˣ,
        b ^ n = Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom a) :
    (powMonoidHom (α := IdeleClasses K) n).range.comap
        (prescriptionClassMap K S).toMonoidHom ≤
      (prescriptionLocalCharacter K S η 1).toMonoidHom.ker := by
  classical
  rintro a ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (principalIdeles K) c
  change (ideleClassMap K x) ^ n =
    ideleClassMap K (prescriptionIdeleInclusion K S a) at hc
  rw [← map_pow] at hc
  change QuotientGroup.mk' (principalIdeles K) (x ^ n) =
    QuotientGroup.mk' (principalIdeles K) (prescriptionIdeleInclusion K S a) at hc
  obtain ⟨z, hz, hxz⟩ := (QuotientGroup.mk'_eq_mk' (principalIdeles K)).mp hc
  obtain ⟨k, rfl⟩ := hz
  have houtside (v : FinitePlace K) (hv : v ∉ S) :
      ∃ b : (FiniteCompletion K v)ˣ,
        b ^ n = Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom k := by
    refine ⟨(finiteIdeleProjection K v x)⁻¹, ?_⟩
    have h := congrArg (finiteIdeleProjection K v) hxz
    rw [map_mul, map_pow, finiteIdeleProjection_diagonalUnits,
      finiteIdeleProjection_prescription_of_not_mem K S v hv] at h
    rwa [inv_pow, inv_eq_iff_mul_eq_one]
  have hfinite (v : S) : η v (a.2 v) = 1 := by
    obtain ⟨b, hb⟩ := hlocal k houtside v
    have h := congrArg (finiteIdeleProjection K v.val) hxz
    rw [map_mul, map_pow, finiteIdeleProjection_diagonalUnits, ← hb,
      ← mul_pow, finiteIdeleProjection_prescription K S v] at h
    rw [← h, map_pow]
    simpa only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun, Pi.one_apply] using
      DFunLike.congr_fun (hη v) (finiteIdeleProjection K v.val x * b)
  change (1 : (InfiniteAdeles K)ˣ →ₜ* ℂˣ) a.1 * (∏ v, η v (a.2 v)) = 1
  simp [hfinite]

set_option maxHeartbeats 800000 in
private theorem exactPrescription_of_localPowers
    (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) (n : ℕ) (hn : 0 < n)
    (η : (v : S) → (FiniteCompletion K v.val)ˣ →ₜ* ℂˣ)
    (hη : ∀ v, η v ^ n = 1)
    (hlocal : ∀ a : Kˣ,
      (∀ v : FinitePlace K, v ∉ S → ∃ b : (FiniteCompletion K v)ˣ,
        b ^ n = Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom a) →
      ∀ v : S, ∃ b : (FiniteCompletion K v.val)ˣ,
        b ^ n = Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom a) :
    ∃ χ : HeckeCharacter K, χ ^ n = 1 ∧
      χ.HasPrescribedFiniteComponents S η ∧ χ.HasPrescribedInfinityComponent 1 := by
  classical
  let θ := prescriptionLocalCharacter K S η 1
  let P := (powMonoidHom (α := IdeleClasses K) n).range
  let : P.Normal := ⟨fun a ha b => by rwa [mul_comm b a, mul_assoc, mul_inv_cancel, mul_one]⟩
  let g := (QuotientGroup.mk' P).comp (prescriptionClassMap K S).toMonoidHom
  obtain ⟨h₂, hc, hd⟩ := ideleClassPowerQuotientProfinite_proof K n hn
  let : T2Space (IdeleClasses K ⧸ P) := h₂
  let : CompactSpace (IdeleClasses K ⧸ P) := hc
  let : TotallyDisconnectedSpace (IdeleClasses K ⧸ P) := hd
  let : (powMonoidHom (α := PrescriptionLocalProduct K S) n).range.FiniteIndex :=
    prescriptionLocalProduct_power_finiteIndex K S n hn.ne'
  have hpower : (powMonoidHom (α := PrescriptionLocalProduct K S) n).range ≤ g.ker := by
    rintro a ⟨b, rfl⟩
    change (QuotientGroup.mk (prescriptionClassMap K S (b ^ n)) :
      IdeleClasses K ⧸ P) = 1
    exact (QuotientGroup.eq_one_iff _).2 ⟨prescriptionClassMap K S b,
      (map_pow (prescriptionClassMap K S) b n).symm⟩
  let : g.ker.FiniteIndex := Subgroup.finiteIndex_of_le hpower
  let : Finite g.range := Finite.of_equiv (PrescriptionLocalProduct K S ⧸ g.ker)
    (QuotientGroup.quotientKerEquivRange g).toEquiv
  obtain ⟨N, hNopen, hNfinite, hNP, hNpre⟩ :=
    Langlands.Topology.exists_open_subgroup_through_profinite_quotient
      (prescriptionClassMap K S) P θ.toMonoidHom.ker
      (prescription_power_comap_le_ker K S n η hη hlocal)
  let := hNfinite
  obtain ⟨χ, hχ, hχcomp⟩ :=
    Langlands.Topology.exists_character_of_open_finite_quotient
      (prescriptionClassMap K S) θ N hNopen n (fun x => hNP ⟨x, rfl⟩) hNpre.le
  refine ⟨χ, hχ, ?_, ?_⟩
  · intro v
    apply ContinuousMonoidHom.ext
    intro a
    have h := DFunLike.congr_fun hχcomp
      ((1 : (InfiniteAdeles K)ˣ), Pi.mulSingle (M := fun w : S =>
        (FiniteCompletion K w.val)ˣ) v a)
    change χ (prescriptionClassMap K S (1, Pi.mulSingle v a)) =
      θ (1, Pi.mulSingle v a) at h
    change χ (finiteClassInclusion K v.val a) = η v a
    simpa only [θ, prescriptionClassMap_finite, prescriptionLocalCharacter_finite] using h
  · apply ContinuousMonoidHom.ext
    intro a
    have h := DFunLike.congr_fun hχcomp (a, 1)
    change χ (prescriptionClassMap K S (a, 1)) = θ (a, 1) at h
    change χ (ideleClassMap K (infiniteIdelesInclusion K a)) =
      (1 : (InfiniteAdeles K)ˣ →ₜ* ℂˣ) a
    simpa only [θ, prescriptionClassMap_infinity, prescriptionLocalCharacter_infinity] using h

private theorem exactPrescription_of_twoPower
    (htwo : ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
      (S : Finset (FinitePlace K)) (t : ℕ), 2 ≤ t → HasFreeGrunwaldWangPlace K S (2 ^ t) →
      ∀ a : K, a ≠ 0 →
        (∀ v : FinitePlace K, v ∉ S → ∃ b : FiniteCompletion K v,
          b ^ (2 ^ t) = algebraMap K (FiniteCompletion K v) a) →
        ∀ v : S, ∃ b : FiniteCompletion K v.val,
          b ^ (2 ^ t) = algebraMap K (FiniteCompletion K v.val) a) :
    TotallyRealGrunwaldWangStatement := by
  intro K _ _ _ S n hn hfree η hη
  apply exactPrescription_of_localPowers K S n hn η hη
  intro a ha v
  apply exists_unit_pow_eq_of_prime_power_dvd hn.ne'
  intro ℓ t hℓ ht hdiv
  apply (exists_unit_pow_eq_iff _ _).2
  have hlocal (w : FinitePlace K) (hw : w ∉ S) :
      ∃ b : FiniteCompletion K w,
        b ^ (ℓ ^ t) = algebraMap K (FiniteCompletion K w) a := by
    obtain ⟨b, hb⟩ := local_power_of_dvd hdiv w (ha w hw)
    exact ⟨b, congrArg Units.val hb⟩
  have hev := S.eventually_cofinite_notMem.mono hlocal
  by_cases hℓ2 : ℓ = 2
  · subst ℓ
    by_cases ht2 : 2 ≤ t
    · have hfree' : HasFreeGrunwaldWangPlace K S (2 ^ t) := by
        intro r hr hd
        exact hfree r hr (hd.trans hdiv)
      exact htwo K S t ht2 hfree' a a.ne_zero hlocal v
    · have h : t = 1 := by omega
      subst t
      rw [pow_one] at hev ⊢
      obtain ⟨b, hb⟩ := exists_pow_eq_of_eventually_prime Nat.prime_two
        (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) hev
      exact ⟨algebraMap K (FiniteCompletion K v.val) b, by rw [← map_pow, hb]; rfl⟩
  · obtain ⟨b, hb⟩ := exists_pow_eq_of_eventually_oddPrimePow hℓ hℓ2 t a.ne_zero hev
    exact ⟨algebraMap K (FiniteCompletion K v.val) b, by rw [← map_pow, hb]; rfl⟩

/-- Exact-exponent Grunwald–Wang character prescription with trivial infinite components. -/
theorem totallyRealGrunwaldWang : TotallyRealGrunwaldWangStatement :=
  exactPrescription_of_twoPower Arithmetic.twoPower_local_descent

end Langlands.Global
