import Langlands.BaseChange.Unitary.SimilitudeSplitGroup
import Langlands.Group.GL.IntegralSubgroup
import Langlands.AllField.LocalField.Foundation

/-! # Hyperspecial subgroups in split similitude coordinates -/

noncomputable section

set_option autoImplicit false

open Set Topology Langlands.Shimura

namespace Langlands.BaseChange.Unitary

/-- The powers of an element lie in a compact subset of its coefficient algebra. -/
def HasCompactPowers {S : Type*} [Monoid S] [TopologicalSpace S] (s : S) : Prop :=
  ∃ K : Set S, IsCompact K ∧ ∀ k : ℕ, s ^ k ∈ K

namespace HasCompactPowers

theorem map {R S : Type*} [Monoid R] [Monoid S] [TopologicalSpace R] [TopologicalSpace S]
    {x : R} (hx : HasCompactPowers x) (f : R →* S) (hf : Continuous f) :
    HasCompactPowers (f x) := by
  obtain ⟨K, hK, hx⟩ := hx
  exact ⟨f '' K, hK.image hf, fun k => ⟨x ^ k, hx k, map_pow f x k⟩⟩

theorem pi_iff {ι : Type*} {A : ι → Type*} [∀ i, Monoid (A i)]
    [∀ i, TopologicalSpace (A i)] (x : ∀ i, A i) :
    HasCompactPowers x ↔ ∀ i, HasCompactPowers (x i) := by
  constructor
  · intro hx i
    exact hx.map (Pi.evalMonoidHom A i) (continuous_apply i)
  · intro hx
    choose K hK hx using hx
    exact ⟨univ.pi K, isCompact_univ_pi hK, fun k i _ => hx i k⟩

theorem prod_iff {S : Type*} [Monoid S] [TopologicalSpace S] (x : S × S) :
    HasCompactPowers x ↔ HasCompactPowers x.1 ∧ HasCompactPowers x.2 := by
  constructor
  · intro hx
    exact ⟨hx.map (MonoidHom.fst S S) continuous_fst,
      hx.map (MonoidHom.snd S S) continuous_snd⟩
  · rintro ⟨⟨K₁, hK₁, h₁⟩, ⟨K₂, hK₂, h₂⟩⟩
    exact ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, fun k => ⟨h₁ k, h₂ k⟩⟩

theorem iff_mem_integers {F : Type*} [Field F] (T : LocalFieldData F) (x : F) :
    @HasCompactPowers F _ T.topology x ↔ x ∈ T.Integers := by
  let := T.topology
  constructor
  · rintro ⟨K, hK, hx⟩
    apply (T.normalizedAbs_le_one_iff_mem_integers x).mp
    by_contra! h
    obtain ⟨M, hM⟩ := hK.bddAbove_image T.continuous_normalizedAbs.continuousOn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M h
    have hp (m : ℕ) : T.normalizedAbs (x ^ m) = T.normalizedAbs x ^ m := by
      induction m with
      | zero => rw [pow_zero, pow_zero, T.normalizedAbs_one]
      | succ m ih => rw [pow_succ, pow_succ, T.normalizedAbs_mul, ih]
    exact hk.not_ge (hp k ▸ hM ⟨x ^ k, hx k, rfl⟩)
  · intro hx
    exact ⟨T.Integers, T.isCompact_integers, fun k => pow_mem hx k⟩

end HasCompactPowers

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)

/-- The product of the integer rings in the unramified étale coordinates. -/
def integralCoefficients : Subring E.L where
  carrier := {x | ∀ i, x i ∈ (E.localData i).Integers}
  mul_mem' hx hy i := mul_mem (hx i) (hy i)
  one_mem' _i := one_mem _
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _i := zero_mem _
  neg_mem' hx i := neg_mem (hx i)

theorem hasCompactPowers_iff (x : E.L) : HasCompactPowers x ↔ x ∈ E.integralCoefficients := by
  rw [HasCompactPowers.pi_iff]
  exact forall_congr' fun i => HasCompactPowers.iff_mem_integers (E.localData i) (x i)

theorem isCompact_integralCoefficients : IsCompact (E.integralCoefficients : Set E.L) :=
  have h : (E.integralCoefficients : Set E.L) = univ.pi (fun i => ↑(E.localData i).Integers) :=
    Set.ext fun _ => mem_univ_pi.symm
  h ▸ isCompact_univ_pi (fun i => (E.localData i).isCompact_integers)

theorem isOpen_integralCoefficients : IsOpen (E.integralCoefficients : Set E.L) := by
  rw [show (E.integralCoefficients : Set E.L) =
    univ.pi (fun i => ↑(E.localData i).Integers) from Set.ext fun _ => mem_univ_pi.symm]
  exact isOpen_set_pi Set.finite_univ (fun i _ => (E.localData i).isOpen_integers)

end UnramifiedEtaleCoordinates

namespace SimilitudeModel.SplitCoefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}
  (P : C.SplitCoefficients)

theorem matrixEquiv_scalar (s : S) :
    P.matrixEquiv (C.scalarMatrix s) = (Matrix.scalar (Fin n) s, Matrix.scalar (Fin n) s) := by
  apply Prod.ext
  · ext i j
    rw [P.matrixEquiv_fst_apply]
    by_cases h : i = j
    · simp [h, P.scalar_apply, Matrix.scalar_apply]
    · simp only [C.scalarMatrix_apply, h, ite_false, Matrix.scalar_apply, Matrix.diagonal_apply]
      exact congrArg Prod.fst (map_zero P.ringEquiv)
  · ext i j
    rw [P.matrixEquiv_snd_apply]
    by_cases h : i = j
    · simp [h, P.scalar_apply, Matrix.scalar_apply]
    · simp only [C.scalarMatrix_apply, h, ite_false, Matrix.scalar_apply, Matrix.diagonal_apply]
      exact congrArg Prod.snd (map_zero P.ringEquiv)

theorem matrixEquiv_snd_apply_group (g : C.G) (i j : Fin n) :
    (P.matrixEquiv (C.matrixUnit g).val).2 i j =
      (C.multiplier g).val * ((P.groupEquiv g).1⁻¹ : GeneralLinear n S) j.rev i.rev := by
  have hg := g.property
  change g.val.1 = AlgebraInvolution.scalarUnits g.val.2 * C.adjoint.units g.val.1⁻¹ at hg
  have h : (C.matrixUnit g).val = C.scalarMatrix (C.multiplier g).val *
      C.adjoint (C.matrixUnit g⁻¹).val := congrArg Units.val hg
  conv_lhs => rw [h, map_mul, P.matrixEquiv_scalar, P.matrixEquiv_adjoint]
  change (Matrix.scalar (Fin n) (C.multiplier g).val *
      antidiagonalTranspose (P.matrixEquiv (C.matrixUnit g⁻¹).val).1) i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_mul]
  change (C.multiplier g).val * (P.groupEquiv g⁻¹).1 j.rev i.rev = _
  rw [map_inv]
  rfl

private theorem mem_order_iff (O : Subring S) (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O)
    (A : C.unitary.R) :
    A ∈ C.unitary.order ↔
      (∀ i j, (P.matrixEquiv A).1 i j ∈ O) ∧ (∀ i j, (P.matrixEquiv A).2 i j ∈ O) := by
  have h (x : C.M) : (∀ w, x w ∈ (C.unitary.localData w).Integers) ↔
      (P.ringEquiv x).1 ∈ O ∧ (P.ringEquiv x).2 ∈ O := by
    simp only [← HasCompactPowers.iff_mem_integers, ← hO, ← HasCompactPowers.pi_iff,
      ← HasCompactPowers.prod_iff]
    constructor
    · intro hx
      exact hx.map P.ringEquiv.toMonoidHom P.homeomorph.continuous
    · intro hx
      have hh := hx.map P.ringEquiv.symm.toMonoidHom P.homeomorph.symm.continuous
      change HasCompactPowers (P.ringEquiv.symm (P.ringEquiv x)) at hh
      simpa only [RingEquiv.symm_apply_apply] using hh
  change (∀ w i j, A w i j ∈ (C.unitary.localData w).Integers) ↔ _
  simp_rw [P.matrixEquiv_fst_apply, P.matrixEquiv_snd_apply]
  constructor
  · intro hA
    exact ⟨fun i j => (h _).mp (fun w => hA w i j) |>.1,
      fun i j => (h _).mp (fun w => hA w i j) |>.2⟩
  · intro hA w i j
    exact (h _).mpr ⟨hA.1 i j, hA.2 i j⟩ w

/-- Split hyperspecial membership is integrality in the general linear and multiplier factors. -/
theorem mem_K_iff [NeZero n] [IsTopologicalRing S] [T2Space S]
    (O : Subring S) (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O) (g : C.G) :
    g ∈ C.K.subgroup ↔
      (P.groupEquiv g).1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) O ∧
      (P.groupEquiv g).2 ∈ O.toSubmonoid.units := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hfirst (x : C.G) : (P.matrixEquiv (C.matrixUnit x).val).1 =
      (P.groupEquiv x).1.val := rfl
  have hfirstInv (x : C.G) : (P.matrixEquiv (C.matrixUnit x⁻¹).val).1 =
      ((P.groupEquiv x).1⁻¹ : GeneralLinear n S).val := by
    rw [hfirst, map_inv]
    rfl
  have hinv (x : C.G) : (C.matrixUnit x).inv = (C.matrixUnit x⁻¹).val := rfl
  change ((C.matrixUnit g).val ∈ C.unitary.order ∧
    (C.matrixUnit g).inv ∈ C.unitary.order) ↔ _
  constructor
  · have hs (x : C.G) (hx : (C.matrixUnit x).val ∈ C.unitary.order) :
        (C.multiplier x).val ∈ O := by
      have he : (C.matrixUnit x).val * C.unitary.involution (C.matrixUnit x).val =
          C.scalarMatrix (C.multiplier x).val := (C.adjoint.mem_similitudes_iff _).mp x.property
      have hx' : C.scalarMatrix (C.multiplier x).val ∈ C.unitary.order :=
        he ▸ mul_mem hx (C.unitary.involution_mem_order hx)
      have hh := ((P.mem_order_iff O hO _).mp hx').1 i₀ i₀
      simpa only [P.matrixEquiv_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using hh
    rintro ⟨hA, hAi⟩
    rw [hinv] at hAi
    change (P.groupEquiv g).1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) O ∧
      (C.multiplier g).val ∈ O ∧ (C.multiplier g⁻¹).val ∈ O
    rw [GeneralLinearGroup.mem_integralSubgroup]
    refine ⟨⟨?_, ?_⟩, hs g hA, hs g⁻¹ hAi⟩
    · simpa only [hfirst] using ((P.mem_order_iff O hO _).mp hA).1
    · simpa only [hfirstInv] using ((P.mem_order_iff O hO _).mp hAi).1
  · rintro ⟨hg, hμ⟩
    have hg' := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hg
    refine ⟨(P.mem_order_iff O hO _).mpr ⟨hg'.1, fun i j => ?_⟩, ?_⟩
    · rw [P.matrixEquiv_snd_apply_group]
      exact mul_mem hμ.1 (hg'.2 j.rev i.rev)
    rw [hinv]
    refine (P.mem_order_iff O hO _).mpr ⟨?_, fun i j => ?_⟩
    · simpa only [hfirstInv] using hg'.2
    · rw [P.matrixEquiv_snd_apply_group, map_inv]
      change (C.multiplier g⁻¹).val * (((P.groupEquiv g).1⁻¹)⁻¹ : GeneralLinear n S)
        j.rev i.rev ∈ O
      rw [inv_inv]
      exact mul_mem hμ.2 (hg'.1 j.rev i.rev)

end SimilitudeModel.SplitCoefficients
end Langlands.BaseChange.Unitary
