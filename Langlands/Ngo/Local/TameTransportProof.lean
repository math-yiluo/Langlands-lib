import Langlands.Ngo.Local.TameTransport
import Langlands.Ngo.Local.TameLeadingProof

/-! # Changing tame coordinates and cyclic generators -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative

universe u v w u' v' w'

section Lattice

variable {X : Type w} [AddCommGroup X] {X' : Type w'} [AddCommGroup X']
    {s : Module.End ℤ X} {s' : Module.End ℤ X'} {b : X' →ₗ[ℤ] X} {n a : ℕ}

private theorem weight_product {G : Type*} [CommGroup G] (ζ : G) (s : Module.End ℤ X)
    (y : X →ₗ[ℤ] ℤ) (x : X) (n : ℕ) :
    ζ ^ y (cyclicWeight s n x) = (∏ i ∈ Finset.range n, (ζ ^ i) ^ y ((s ^ i) x))⁻¹ := by
  simp only [cyclicWeight, LinearMap.neg_apply, map_neg, zpow_neg, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_nsmul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, zpow_add, ih, nsmul_eq_mul,
      zpow_mul, zpow_natCast]

/-- The sum and the root-of-unity evaluation of the weight transform together when
the generator is replaced by a coprime power. -/
theorem cyclic_transport (hs : s ^ n = 1) (hn : 0 < n) (ha : a.Coprime n)
    (hb : ∀ x, b (s' x) = (s ^ a) (b x)) (x : X') :
    b (cyclicSum s' n x) = cyclicSum s n (b x) ∧
      ∀ {G : Type*} [CommGroup G] (ζ : G), ζ ^ n = 1 → ∀ y : X →ₗ[ℤ] ℤ,
        (ζ ^ a) ^ y (b (cyclicWeight s' n x)) = ζ ^ y (cyclicWeight s n (b x)) := by
  let r (i : ℕ) := a * i % n
  have hr : ∀ i ∈ Finset.range n, r i ∈ Finset.range n :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have hi : Set.InjOn r (Finset.range n : Set ℕ) := by
    intro i hi j hj he
    exact (Nat.ModEq.cancel_left_of_coprime ha.symm he).eq_of_lt_of_lt
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have hu := Finset.surjOn_of_injOn_of_card_le r (s := Finset.range n)
    (t := Finset.range n) (fun i h => hr i h) hi le_rfl
  have he (i : ℕ) : b ((s' ^ i) x) = (s ^ r i) (b x) := by
    rw [show s ^ r i = (s ^ a) ^ i from (pow_eq_pow_mod _ hs).symm.trans (pow_mul _ _ _)]
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, hb, ih, pow_succ', Module.End.mul_apply]
  constructor
  · simp only [cyclicSum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_nbij r hr hi hu (fun i _ => he i)
  · intro G _ ζ hζ y
    change (ζ ^ a) ^ (y.comp b) (cyclicWeight s' n x) = _
    rw [weight_product, weight_product]
    congr 1
    refine Finset.prod_nbij r hr hi hu ?_
    intro i _
    rw [LinearMap.comp_apply, he, ← pow_mul, pow_eq_pow_mod (a * i) hζ]

end Lattice

section Field

open PowerSeries

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)
  {K' : Type u'} {L' : Type v'} [Field K'] [Field L']
  [Algebra (LaurentSeries K') L'] [Algebra (PowerSeries K') L']
  [IsScalarTower (PowerSeries K') (LaurentSeries K') L']
  [FiniteDimensional (LaurentSeries K') L'] (d : Coordinates K' L')
  {f : K →+* K'} {F : L →+* L'} (hF : TameBaseCompatible f F)

/-- A compatible map on splitting fields restricts to the integral closures. -/
def TameBaseCompatible.integralMap (hF : TameBaseCompatible f F) :
    integralClosure (PowerSeries K) L →+* integralClosure (PowerSeries K') L' :=
  (F.comp (integralClosure (PowerSeries K) L).val.toRingHom).codRestrict _
    fun a => a.property.map_of_comp_eq (PowerSeries.map f) F hF

private theorem integerEquiv_base (t : PowerSeries K) :
    c.integerEquiv (algebraMap (PowerSeries K) (integralClosure (PowerSeries K) L) t) =
      expand (Module.finrank (LaurentSeries K) L) Module.finrank_pos.ne' t := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [← LaurentSeries.coe_algebraMap, c.integer_map]
  exact c.base_map t

private theorem transport_residue (hF : TameBaseCompatible f F)
    (a : integralClosure (PowerSeries K) L) :
    constantCoeff (d.integerEquiv (hF.integralMap a)) = f (constantCoeff (c.integerEquiv a)) := by
  let P := (constantCoeff.comp d.integerEquiv.toRingHom).comp
    (hF.integralMap.comp c.integerEquiv.symm.toRingHom)
  have hp (t : PowerSeries K) :
      P (expand (Module.finrank (LaurentSeries K) L) Module.finrank_pos.ne' t) =
        f (constantCoeff t) := by
    rw [← integerEquiv_base c]
    have hm : hF.integralMap (algebraMap (PowerSeries K) (integralClosure (PowerSeries K) L) t) =
        algebraMap (PowerSeries K') (integralClosure (PowerSeries K') L') (PowerSeries.map f t) :=
      Subtype.ext (DFunLike.congr_fun hF t).symm
    change constantCoeff (d.integerEquiv (hF.integralMap (c.integerEquiv.symm
      (c.integerEquiv (algebraMap (PowerSeries K) (integralClosure (PowerSeries K) L) t))))) = _
    rw [RingEquiv.symm_apply_apply, hm, integerEquiv_base, constantCoeff_expand,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  have hx : P X = 0 := by
    have h := hp X
    rw [expand_X, map_pow, constantCoeff_X, map_zero] at h
    exact eq_zero_of_pow_eq_zero h
  have hc (k : K) : P (C k) = f k := by simpa only [expand_C, constantCoeff_C] using hp (C k)
  have ht (t : PowerSeries K) : P t = f (constantCoeff t) := by
    conv => lhs; rw [eq_X_mul_shift_add_const t]
    rw [map_add, map_mul, hx, zero_mul, zero_add, hc]
  rw [← ht]
  change _ = constantCoeff (d.integerEquiv (hF.integralMap
    (c.integerEquiv.symm (c.integerEquiv a))))
  rw [RingEquiv.symm_apply_apply]

theorem tameResidue_transport (hF : TameBaseCompatible f F)
    (a : (integralClosure (PowerSeries K) L)ˣ) :
    tameResidue d (Units.map hF.integralMap.toMonoidHom a) =
      Units.map f.toMonoidHom (tameResidue c a) :=
  Units.ext (transport_residue c d hF a.val)

theorem tameLeading_transport_of_integral (hF : TameBaseCompatible f F)
    (t : Lˣ) (ht : tameOrder c t = 1) :
    tameLeading d (Units.map F.toMonoidHom t) = Units.map f.toMonoidHom (tameLeading c t) := by
  obtain ⟨a, rfl⟩ := (tameOrder_one_iff c t).mp ht
  rw [(tame_integral_spec c a).2, ← tameResidue_transport c d hF]
  exact (tame_integral_spec d (Units.map hF.integralMap.toMonoidHom a)).2

theorem tameOrder_transport (hF : TameBaseCompatible f F)
    (hn : Module.finrank (LaurentSeries K) L = Module.finrank (LaurentSeries K') L')
    (t : Lˣ) : tameOrder d (Units.map F.toMonoidHom t) = tameOrder c t := by
  let n := Module.finrank (LaurentSeries K) L
  have hp : Units.map F.toMonoidHom (tameParameter c) ^ n = tameParameter d ^ n := by
    rw [← map_pow]
    apply Units.ext
    simp only [Units.coe_map, Units.val_pow_eq_pow_val]
    change F (c.u ^ Module.finrank (LaurentSeries K) L) = d.u ^ Module.finrank (LaurentSeries K) L
    rw [c.pow_eq, hn, d.pow_eq]
    simpa only [RingHom.comp_apply, PowerSeries.map_X] using (DFunLike.congr_fun hF X).symm
  have hv : tameOrder d (Units.map F.toMonoidHom (tameParameter c)) =
      tameOrder c (tameParameter c) := by
    have he := congrArg toAdd (congrArg (tameOrder d) hp)
    rw [map_pow (tameOrder d), map_pow (tameOrder d), toAdd_pow, toAdd_pow,
      (tame_parameter_spec d).1] at he
    apply toAdd.injective
    rw [(tame_parameter_spec c).1]
    exact smul_right_injective ℤ (Int.natCast_ne_zero.mpr (show n ≠ 0 from Module.finrank_pos.ne'))
      (by simpa only [Nat.cast_smul_eq_nsmul] using he)
  obtain ⟨a, ha⟩ := tame_factor c t
  have hu : tameOrder d (Units.map F.toMonoidHom (integralUnit K L a)) = 1 :=
    (tame_integral_spec d (Units.map hF.integralMap.toMonoidHom a)).1
  conv => lhs; rw [ha]
  rw [map_mul, map_zpow, map_mul, map_zpow, hu, hv, mul_one, ← map_zpow,
    (tame_parameter_zpow c _).1, ofAdd_toAdd]

end Field

theorem tameTransport : TameTransportStatement.{u,v,w,u',v',w'} := by
  intro K L _ _ _ _ _ _ c K' L' _ _ _ _ _ _ d f F hF n hn
  have hv := tameOrder_transport c d hF hn
  have hl := tameLeading_transport_of_integral c d hF
  refine ⟨hv, hl, ?_⟩
  intro X _ X' _ s s' b ζ a hs hζ ha hb p y hp
  have ht := cyclic_transport hs (show 0 < n from Module.finrank_pos) ha hb
  constructor
  · intro x
    change (tameOrder d (Units.map F.toMonoidHom (p (ofAdd (b x))))).toAdd =
      y (b (cyclicSum s' (Module.finrank (LaurentSeries K') L') x))
    rw [← hn, (ht x).1, hv]
    exact hp.1 (b x)
  · intro x hx
    rw [← hn] at hx
    have hz : cyclicSum s n (b x) = 0 := by rw [← (ht x).1, hx, map_zero]
    have ho : tameOrder c (p (ofAdd (b x))) = 1 := by
      apply toAdd.injective
      rw [hp.1, hz, map_zero, toAdd_one]
    change tameLeading d (Units.map F.toMonoidHom (p (ofAdd (b x)))) =
      (Units.map f.toMonoidHom ζ ^ a) ^ y (b (cyclicWeight s' (Module.finrank (LaurentSeries K') L') x))
    have hw := (ht x).2 ζ hζ y
    rw [← hn, hl _ ho, hp.2 _ hz, ← hw, map_zpow, map_pow]

end Langlands.Ngo.Local
