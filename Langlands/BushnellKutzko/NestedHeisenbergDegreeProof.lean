import Langlands.BushnellKutzko.NestedHeisenbergDegreeStatement
import Langlands.BushnellKutzko.NestedBetaExtensionGroups
import Langlands.BushnellKutzko.BetaExtensionTwist.QuotientPairing
import Langlands.BushnellKutzko.BetaExtensionTwist.SimpleLayerDual
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof
import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.CharacterCommutatorDepth
import Langlands.BushnellKutzko.PureStratumApproximationCandidateBound

/-!
# Degrees of Heisenberg representations along nested orders (BK93 (5.1.2), (5.1.17))

This file proves `NestedHeisenbergDegreeStatement` (`nestedHeisenbergDegree`). Every group index
is measured against a deep congruence subgroup `U^N(𝔄₂)` contained in both `H¹` groups, where it
becomes an index of `𝒪_F`-lattices of `End_F(V)`. The lattice identity comes from trace duality
(BK93 (5.1.5)) and the description `𝔥¹* = a_β(𝔍¹) + 𝔄` of the trace dual of `𝔥¹`.
-/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uV uW₁ uW₂

section UnitIndex

variable {R : Type*} [Ring R]

/-- **Unit groups and additive lattices.** Let `K` and `K'` be groups of units of a ring whose
members are the units `g` with `g - 1` in additive subgroups `X` and `D` respectively. If every
`x ∈ X` is `g - 1` for a unit `g`, and left multiplication by members of `K` preserves `D`, then
`g K' ↦ (g - 1) + D` is a bijection `K / (K ∩ K') → X / (X ∩ D)`. -/
theorem relIndex_eq_of_sub_one_mem {K K' : Subgroup Rˣ} {X D : AddSubgroup R}
    (hK : ∀ g : Rˣ, g ∈ K ↔ (g : R) - 1 ∈ X) (hK' : ∀ g : Rˣ, g ∈ K' ↔ (g : R) - 1 ∈ D)
    (hmul : ∀ g ∈ K, ∀ d ∈ D, (g : R) * d ∈ D)
    (hsurj : ∀ x ∈ X, ∃ g : Rˣ, (g : R) - 1 = x) :
    K'.relIndex K = D.relIndex X := by
  choose u hu using hsurj
  let e : K ≃ X :=
    { toFun := fun g => ⟨((g : Rˣ) : R) - 1, (hK g).mp g.2⟩
      invFun := fun x => ⟨u x x.2, (hK _).mpr ((hu x x.2).symm ▸ x.2)⟩
      left_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        have h := hu (((g : Rˣ) : R) - 1) ((hK g).mp g.2)
        exact sub_left_injective h
      right_inv := fun x => Subtype.ext (hu x x.2) }
  have hrel : ∀ a b : K, QuotientGroup.leftRel (K'.subgroupOf K) a b ↔
      QuotientAddGroup.leftRel (D.addSubgroupOf X) (e a) (e b) := by
    intro a b
    rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, Subgroup.mem_subgroupOf,
      AddSubgroup.mem_addSubgroupOf, hK']
    have h1 : (((a⁻¹ * b : K) : Rˣ) : R) - 1 =
        (((a : Rˣ)⁻¹ : Rˣ) : R) * (((b : Rˣ) : R) - ((a : Rˣ) : R)) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_sub, Units.inv_mul]
    have h2 : (((-(e a) + e b : X)) : R) = ((b : Rˣ) : R) - ((a : Rˣ) : R) := by
      change -(((a : Rˣ) : R) - 1) + (((b : Rˣ) : R) - 1) = _
      abel
    rw [h1, h2]
    constructor
    · intro h
      have h' := hmul _ a.2 _ h
      rwa [← mul_assoc, Units.mul_inv, one_mul] at h'
    · intro h
      exact hmul _ (K.inv_mem a.2) _ h
  change Nat.card (K ⧸ K'.subgroupOf K) = Nat.card (X ⧸ D.addSubgroupOf X)
  exact Nat.card_congr (Quotient.congr e hrel)

end UnitIndex

section SubmoduleIndex

variable {R M M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]

theorem submodule_relIndex_mul_relIndex {P Q T : Submodule R M} (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    P.toAddSubgroup.relIndex Q.toAddSubgroup * Q.toAddSubgroup.relIndex T.toAddSubgroup =
      P.toAddSubgroup.relIndex T.toAddSubgroup :=
  AddSubgroup.relIndex_mul_relIndex P.toAddSubgroup Q.toAddSubgroup T.toAddSubgroup
    ((Submodule.toAddSubgroup_le _ _).mpr hPQ) ((Submodule.toAddSubgroup_le _ _).mpr hQT)

theorem submodule_inf_relIndex_right (P Q : Submodule R M) :
    (P ⊓ Q).toAddSubgroup.relIndex Q.toAddSubgroup = P.toAddSubgroup.relIndex Q.toAddSubgroup := by
  have h : (P ⊓ Q).toAddSubgroup = P.toAddSubgroup ⊓ Q.toAddSubgroup := rfl
  rw [h]
  exact AddSubgroup.inf_relIndex_right P.toAddSubgroup Q.toAddSubgroup

theorem submodule_relIndex_sup_left (P Q : Submodule R M) :
    P.toAddSubgroup.relIndex (P ⊔ Q).toAddSubgroup = P.toAddSubgroup.relIndex Q.toAddSubgroup := by
  rw [Submodule.sup_toAddSubgroup]
  exact AddSubgroup.relIndex_sup_left _ _

theorem submodule_relIndex_sup_right (P Q : Submodule R M) :
    P.toAddSubgroup.relIndex (Q ⊔ P).toAddSubgroup = P.toAddSubgroup.relIndex Q.toAddSubgroup := by
  rw [sup_comm]
  exact submodule_relIndex_sup_left P Q

theorem submodule_relIndex_comap (f : M →ₗ[R] M₂) (P : Submodule R M₂) (Q : Submodule R M) :
    (P.comap f).toAddSubgroup.relIndex Q.toAddSubgroup =
      P.toAddSubgroup.relIndex (Q.map f).toAddSubgroup :=
  AddSubgroup.relIndex_comap (H := P.toAddSubgroup) (f := (f : M →+ M₂)) (K := Q.toAddSubgroup)

theorem submodule_relIndex_inf_mul_relIndex (P Q T : Submodule R M) :
    P.toAddSubgroup.relIndex (Q ⊓ T).toAddSubgroup * Q.toAddSubgroup.relIndex T.toAddSubgroup =
      (P ⊓ Q).toAddSubgroup.relIndex T.toAddSubgroup := by
  have h1 : (Q ⊓ T).toAddSubgroup = Q.toAddSubgroup ⊓ T.toAddSubgroup := rfl
  have h2 : (P ⊓ Q).toAddSubgroup = P.toAddSubgroup ⊓ Q.toAddSubgroup := rfl
  rw [h1, h2]
  exact AddSubgroup.relIndex_inf_mul_relIndex P.toAddSubgroup Q.toAddSubgroup T.toAddSubgroup

/-- If `(T : P ∩ T)` is finite, so is `(Q : P ∩ Q)` for every `Q ≤ T`. -/
theorem submodule_relIndex_ne_zero_of_le_right {P Q T : Submodule R M} (hQT : Q ≤ T)
    (h : P.toAddSubgroup.relIndex T.toAddSubgroup ≠ 0) :
    P.toAddSubgroup.relIndex Q.toAddSubgroup ≠ 0 := fun h0 =>
  h (AddSubgroup.relIndex_eq_zero_of_le_right ((Submodule.toAddSubgroup_le _ _).mpr hQT) h0)

/-- In a chain `P ≤ Q ≤ T` with `(T : P)` finite, both steps are finite. -/
theorem submodule_relIndex_ne_zero_of_le {P Q T : Submodule R M} (hPQ : P ≤ Q) (hQT : Q ≤ T)
    (h : P.toAddSubgroup.relIndex T.toAddSubgroup ≠ 0) :
    P.toAddSubgroup.relIndex Q.toAddSubgroup ≠ 0 ∧ Q.toAddSubgroup.relIndex T.toAddSubgroup ≠ 0 := by
  rw [← submodule_relIndex_mul_relIndex hPQ hQT] at h
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

end SubmoduleIndex

section TraceDuality

variable {F : Type uF} [Field F] [ValuativeRel F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "tr" => LinearMap.trace F V

private theorem char_eq_one_of_mem_maximalIdealInField' {ψ : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψ) {x : F} (hx : x ∈ maximalIdealInField 𝒪[F] F) :
    ψ x = 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact hψ.1 z hz

private theorem mem_maximalIdealInField_of_char_mul_eq_one' {ψ : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψ) {x : F} (hx : ∀ z : 𝒪[F], ψ ((z : F) * x) = 1) :
    x ∈ maximalIdealInField 𝒪[F] F := by
  by_cases hv : valuation F x < 1
  · exact ⟨⟨x, hv.le⟩, (valuation F).mem_maximalIdeal_iff.mpr hv, rfl⟩
  have hvx := le_of_not_gt hv
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hv
  obtain ⟨s, hs⟩ := hψ.2
  have hdiv : valuation F ((s : F) / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_one.trans_le hvx)]
    exact s.property.trans hvx
  exact (hs (by simpa only [div_mul_cancel₀ _ hx0] using hx ⟨(s : F) / x, hdiv⟩)).elim

/-- The pairing `(x, y) ↦ ψ(tr(x y))` between two lattices of `End_F(V)`. -/
private def latticeTracePairing (ψ : AddChar F ℂ) (P Q : Submodule 𝒪[F] A) :
    P.toAddSubgroup →+ AddChar Q.toAddSubgroup ℂ where
  toFun x := ψ.compAddMonoidHom
    (((endTracePairing (x : A)).restrictScalars 𝒪[F]).comp Q.subtype).toAddMonoidHom
  map_zero' := by
    ext y : 1
    change ψ (tr (0 * (y : A))) = 1
    rw [zero_mul, map_zero, AddChar.map_zero_eq_one]
  map_add' x z := by
    ext y : 1
    change ψ (tr (((x : A) + z) * y)) = ψ (tr ((x : A) * y)) * ψ (tr ((z : A) * y))
    rw [add_mul, map_add, AddChar.map_add_eq_mul]

/-- **A trace pairing bounds an index.** Let `P₀ ≤ P` and `Q₀ ≤ Q` be lattices such that
`tr(x y) ∈ 𝔭_F` whenever `x ∈ P₀, y ∈ Q` or `x ∈ P, y ∈ Q₀`, and such that an `x ∈ P` with
`tr(x Q) ⊆ 𝔭_F` lies in `P₀`. If `(Q : Q₀)` is finite, then so is `(P : P₀)`, and
`(P : P₀) ≤ (Q : Q₀)`. -/
theorem relIndex_le_of_trace_pairing {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ)
    {P P₀ Q Q₀ : Submodule 𝒪[F] A}
    (hU : ∀ x ∈ P₀, ∀ y ∈ Q, tr (x * y) ∈ maximalIdealInField 𝒪[F] F)
    (hV : ∀ x ∈ P, ∀ y ∈ Q₀, tr (x * y) ∈ maximalIdealInField 𝒪[F] F)
    (hker : ∀ x ∈ P, (∀ y ∈ Q, tr (x * y) ∈ maximalIdealInField 𝒪[F] F) → x ∈ P₀)
    (hQ : Q₀.toAddSubgroup.relIndex Q.toAddSubgroup ≠ 0) :
    P₀.toAddSubgroup.relIndex P.toAddSubgroup ≠ 0 ∧
      P₀.toAddSubgroup.relIndex P.toAddSubgroup ≤ Q₀.toAddSubgroup.relIndex Q.toAddSubgroup := by
  let b := latticeTracePairing ψ P Q
  let U := P₀.toAddSubgroup.addSubgroupOf P.toAddSubgroup
  let W := Q₀.toAddSubgroup.addSubgroupOf Q.toAddSubgroup
  have hbU : ∀ x ∈ U, b x = 0 := by
    intro x hx
    ext y : 1
    exact char_eq_one_of_mem_maximalIdealInField' hψ (hU _ hx _ y.2)
  have hbW : ∀ x y, y ∈ W → b x y = 1 := fun x y hy =>
    char_eq_one_of_mem_maximalIdealInField' hψ (hV _ x.2 _ hy)
  have hker' : ∀ x, (∀ y, b x y = 1) → x ∈ U := by
    intro x hx
    apply hker _ x.2
    intro y hy
    apply mem_maximalIdealInField_of_char_mul_eq_one' hψ
    intro c
    have h := hx ⟨c • y, Q.smul_mem c hy⟩
    change ψ (tr ((x : A) * (c • y))) = 1 at h
    rwa [mul_smul_comm, LinearMap.map_smul_of_tower, Algebra.smul_def] at h
  have : W.FiniteIndex := ⟨hQ⟩
  refine ⟨?_, index_le_of_quotientCharacterPairing U W b hbU hbW hker'⟩
  let f := quotientCharacterPairing U W b hbU hbW
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective U x
    apply (QuotientAddGroup.eq_zero_iff z).mpr
    apply hker'
    intro y
    exact congrArg (fun χ : AddChar (Q.toAddSubgroup ⧸ W) ℂ => χ (QuotientAddGroup.mk' W y)) hx
  have : Finite (Q.toAddSubgroup ⧸ W) := AddSubgroup.finite_quotient_of_finiteIndex
  have : Finite (P.toAddSubgroup ⧸ U) := Finite.of_injective f hf
  exact AddSubgroup.index_ne_zero_of_finite

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **BK93 (5.1.5), the index of trace duals.** For lattices `X ≤ Y` of `End_F(V)` with `X`
finitely generated and `(Y : X)` finite, `(X^* : Y^*) = (Y : X)`, where `^*` is the dual with
respect to the trace and `𝔭_F`. -/
theorem relIndex_traceLatticeDual [FiniteDimensional F V] {ψ : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψ) {X Y : Submodule 𝒪[F] A} (hX : X.FG)
    (hfin : X.toAddSubgroup.relIndex Y.toAddSubgroup ≠ 0) :
    (traceLatticeDual Y).toAddSubgroup.relIndex (traceLatticeDual X).toAddSubgroup =
      X.toAddSubgroup.relIndex Y.toAddSubgroup := by
  have h1 := relIndex_le_of_trace_pairing hψ (P := traceLatticeDual X) (P₀ := traceLatticeDual Y)
    (Q := Y) (Q₀ := X)
    (fun x hx y hy => mem_traceLatticeDual.mp hx y hy)
    (fun x hx y hy => mem_traceLatticeDual.mp hx y hy)
    (fun x _ h => mem_traceLatticeDual.mpr h) hfin
  have h2 := relIndex_le_of_trace_pairing hψ (P := Y) (P₀ := X) (Q := traceLatticeDual X)
    (Q₀ := traceLatticeDual Y)
    (fun x hx y hy => by
      rw [LinearMap.trace_mul_comm]
      exact mem_traceLatticeDual.mp hy x hx)
    (fun x hx y hy => by
      rw [LinearMap.trace_mul_comm]
      exact mem_traceLatticeDual.mp hy x hx)
    (fun x _ h => by
      rw [← traceLatticeDual_dual_of_fg hX]
      exact mem_traceLatticeDual.mpr h)
    h1.1
  exact le_antisymm h1.2 h2.2

/-- The trace dual of `𝔄 ∩ a_β(A)` is `𝔓 + ker a_β`, given a projection onto the centralizer
of `β` that preserves `𝔓`. -/
theorem traceLatticeDual_order_inf_range (L : LatticeChain 𝒪[F] F V) (β : A) (p : A →ₗ[F] A)
    (hp : ∀ x, adjointMap F β (p x) = 0) (hfix : ∀ x, adjointMap F β x = 0 → p x = x)
    (hP : ∀ x ∈ L.endFiltration 1, p x ∈ L.endFiltration 1) :
    traceLatticeDual (L.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β)) =
      L.endFiltration 1 ⊔ LinearMap.ker (adjointMap 𝒪[F] β) := by
  let := L.finiteDimensional
  let e := endTracePairing.toDual (endTracePairing_nondegenerate (F := F) (V := V))
  have h10 : traceLatticeDual (L.endFiltration 0) = L.endFiltration 1 := by
    rw [traceLatticeDual_endFiltration, sub_zero]
  have h01 : traceLatticeDual (L.endFiltration 1) = L.endFiltration 0 := by
    rw [traceLatticeDual_endFiltration, sub_self]
  apply le_antisymm
  · intro x hx
    let pd : A → A := fun y => e.symm ((endTracePairing y).comp p)
    have hpd (y z : A) : tr (pd y * z) = tr (y * p z) := by
      change e (e.symm ((endTracePairing y).comp p)) z = tr (y * p z)
      rw [e.apply_symm_apply]
      rfl
    have hpdO {y : A} (hy : y ∈ L.endFiltration 0) : pd y ∈ L.endFiltration 0 := by
      rw [← h01]
      apply mem_traceLatticeDual.mpr
      intro z hz
      rw [hpd]
      rw [← h01] at hy
      exact mem_traceLatticeDual.mp hy _ (hP z hz)
    have hpdR (y : A) : y - pd y ∈ LinearMap.range (adjointMap 𝒪[F] β) := by
      have h : y - pd y ∈ LinearMap.range (adjointMap F β) := by
        rw [range_adjoint_eq_traceAnnilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
        intro z hz
        change tr ((y - pd y) * z) = 0
        rw [sub_mul, map_sub, hpd, hfix z hz, sub_self]
      obtain ⟨w, hw⟩ := h
      exact ⟨w, hw⟩
    refine Submodule.mem_sup.mpr ⟨x - p x, ?_, p x, hp x, sub_add_cancel _ _⟩
    rw [← h10]
    apply mem_traceLatticeDual.mpr
    intro y hy
    have hsplit : tr ((x - p x) * y) = tr (x * (y - pd y)) := by
      rw [sub_mul, mul_sub, map_sub, map_sub, LinearMap.trace_mul_comm F (p x) y, ← hpd,
        LinearMap.trace_mul_comm F (pd y) x]
    rw [hsplit]
    exact mem_traceLatticeDual.mp hx _ ⟨sub_mem hy (hpdO hy), hpdR y⟩
  · refine sup_le ?_ ?_
    · rw [← h10]
      exact traceLatticeDual_antitone inf_le_left
    · intro z hz
      apply mem_traceLatticeDual.mpr
      rintro y ⟨-, w, rfl⟩
      have hz' : β * z = z * β := sub_eq_zero.mp hz
      have h0 : tr (z * adjointMap 𝒪[F] β w) = 0 := by
        change tr (z * (β * w - w * β)) = 0
        rw [mul_sub, map_sub, ← mul_assoc, ← hz', mul_assoc,
          LinearMap.trace_mul_comm F z (w * β), mul_assoc, LinearMap.trace_mul_comm F w (β * z),
          mul_assoc, sub_self]
      rw [h0]
      exact ⟨0, zero_mem _, by simp⟩

/-- **Indices from a trace-dual description.** Let `D ≤ H ≤ P` and `H ≤ J` be lattices of
`End_F(V)`, `P` finitely generated, and `a` an `𝒪_F`-linear endomorphism of `End_F(V)` such that
`P^* = O`, `H^* = a(J) + O`, and `a x ∈ H^*` forces `a x ∈ a(J)`. If `a(D) ⊆ O`, `(P : D)` is
finite and `Q = J ∩ ker a`, then
`(P : D) · (O ∩ a(End_F V) : a(D)) · (Q : D ∩ Q) = (J : D) · (H : D)`. -/
theorem relIndex_mul_of_traceLatticeDual [FiniteDimensional F V] {ψ : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψ) {a : A →ₗ[𝒪[F]] A} {O P H J Q D : Submodule 𝒪[F] A}
    (hPd : traceLatticeDual P = O) (hHd : traceLatticeDual H = J.map a ⊔ O)
    (hHa : ∀ x, a x ∈ traceLatticeDual H → a x ∈ J.map a)
    (hHP : H ≤ P) (hPfg : P.FG) (hHJ : H ≤ J) (hQ : LinearMap.ker a ⊓ J = Q)
    (hDH : D ≤ H) (hDa : D.map a ≤ O)
    (hD : D.toAddSubgroup.relIndex P.toAddSubgroup ≠ 0) :
    D.toAddSubgroup.relIndex P.toAddSubgroup *
        ((D.map a).toAddSubgroup.relIndex (O ⊓ LinearMap.range a).toAddSubgroup *
          D.toAddSubgroup.relIndex Q.toAddSubgroup) =
      D.toAddSubgroup.relIndex J.toAddSubgroup * D.toAddSubgroup.relIndex H.toAddSubgroup := by
  have hfinH := (submodule_relIndex_ne_zero_of_le hDH hHP hD).2
  have hDL := relIndex_traceLatticeDual hψ (hPfg.of_le hHP) hfinH
  rw [hPd, hHd, submodule_relIndex_sup_right, ← submodule_relIndex_comap,
    ← submodule_inf_relIndex_right (O.comap a) J] at hDL
  have hDM : D ≤ O.comap a ⊓ J :=
    le_inf (fun x hx => hDa (Submodule.mem_map_of_mem hx)) (hDH.trans hHJ)
  have hker : LinearMap.ker a ⊓ (O.comap a ⊓ J) = Q := by
    rw [← hQ]
    apply le_antisymm
    · exact inf_le_inf_left _ inf_le_right
    · intro x hx
      refine ⟨hx.1, ?_, hx.2⟩
      change a x ∈ O
      rw [LinearMap.mem_ker.mp hx.1]
      exact zero_mem _
  have hMa : (O.comap a ⊓ J).map a = O ⊓ LinearMap.range a := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨hx.1, LinearMap.mem_range_self a x⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy.2
      have h : a x ∈ traceLatticeDual H := by
        rw [hHd]
        exact Submodule.mem_sup_right hy.1
      obtain ⟨j, hj, hja⟩ := Submodule.mem_map.mp (hHa x h)
      refine Submodule.mem_map.mpr ⟨j, ⟨?_, hj⟩, hja⟩
      change a j ∈ O
      rw [hja]
      exact hy.1
  have hQM : D ⊔ Q ≤ O.comap a ⊓ J := sup_le hDM (by rw [← hker]; exact inf_le_right)
  have h1 := submodule_relIndex_mul_relIndex (le_sup_left : D ≤ D ⊔ Q) hQM
  rw [submodule_relIndex_sup_left] at h1
  have h2 : (D ⊔ Q).toAddSubgroup.relIndex (O.comap a ⊓ J).toAddSubgroup =
      (D.map a).toAddSubgroup.relIndex (O ⊓ LinearMap.range a).toAddSubgroup := by
    rw [← hMa, ← submodule_relIndex_comap, Submodule.comap_map_eq,
      ← submodule_inf_relIndex_right (D ⊔ LinearMap.ker a) (O.comap a ⊓ J),
      sup_inf_assoc_of_le _ hDM, hker]
  rw [h2] at h1
  rw [← submodule_relIndex_mul_relIndex hDH hHP,
    ← submodule_relIndex_mul_relIndex hDM (inf_le_right : O.comap a ⊓ J ≤ J), hDL, ← h1]
  ring

/-- **Indices of the level-one lattices of a simple stratum.** For a simple stratum
`[𝔄, n, 0, β]` and a lattice `D ⊆ 𝔥¹(β, 𝔄)` with `a_β(D) ⊆ 𝔄` and `(𝔓 : D)` finite,
`(𝔓 : D) · (𝔄 ∩ a_β(A) : a_β(D)) · (𝔔 : D ∩ 𝔔) = (𝔍¹ : D) · (𝔥¹ : D)`, where `𝔔 = 𝔓 ∩ B`. -/
theorem simpleLayer_relIndex_mul {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ)
    (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {D : Submodule 𝒪[F] A} (hDH : D ≤ simpleHLayer S.chain S.n S.b q.tail 1)
    (hDa : D.map (adjointMap 𝒪[F] S.b) ≤ S.chain.endFiltration 0)
    (hD : D.toAddSubgroup.relIndex (S.chain.endFiltration 1).toAddSubgroup ≠ 0) :
    D.toAddSubgroup.relIndex (S.chain.endFiltration 1).toAddSubgroup *
        ((D.map (adjointMap 𝒪[F] S.b)).toAddSubgroup.relIndex
            (S.chain.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] S.b)).toAddSubgroup *
          D.toAddSubgroup.relIndex (centralizerLattice S.chain S.b 1).toAddSubgroup) =
      D.toAddSubgroup.relIndex (simpleJLayer S.chain S.n S.b q.tail 1).toAddSubgroup *
        D.toAddSubgroup.relIndex (simpleHLayer S.chain S.n S.b q.tail 1).toAddSubgroup := by
  have := S.chain.finiteDimensional
  have hl := simpleStratumLatticeProperties F V S hr hs q
  have hHJ : simpleHLayer S.chain S.n S.b q.tail 1 ≤ simpleJLayer S.chain S.n S.b q.tail 1 :=
    (hl.2.1.2.2.2.2.2.2.2 1).2.2
  have hdual := simpleLayer_traceDual_adjoint S hr q
  have hd1 : traceLatticeDual (S.chain.endFiltration 1) = S.chain.endFiltration 0 := by
    rw [traceLatticeDual_endFiltration, sub_self]
  have hd2 : traceLatticeDual (simpleHLayer S.chain S.n S.b q.tail 1) =
      (simpleJLayer S.chain S.n S.b q.tail 1).map (adjointMap 𝒪[F] S.b) ⊔
        S.chain.endFiltration 0 := hdual.2
  have hd3 : ∀ x, adjointMap 𝒪[F] S.b x ∈ traceLatticeDual (simpleHLayer S.chain S.n S.b q.tail 1) →
      adjointMap 𝒪[F] S.b x ∈ (simpleJLayer S.chain S.n S.b q.tail 1).map (adjointMap 𝒪[F] S.b) :=
    fun x => (hdual.1 x).mp
  have hQ : LinearMap.ker (adjointMap 𝒪[F] S.b) ⊓ simpleJLayer S.chain S.n S.b q.tail 1 =
      centralizerLattice S.chain S.b 1 := by
    apply le_antisymm
    · intro x hx
      exact ⟨(inf_le_right : simpleJLayer S.chain S.n S.b q.tail 1 ≤ _) hx.2, hx.1⟩
    · intro x hx
      exact ⟨hx.2, (centralizer_le_simpleLayers S.chain S.n S.b q.tail).2 hx⟩
  exact relIndex_mul_of_traceLatticeDual hψ hd1 hd2 hd3 inf_le_right (S.chain.fg_endFiltration 1)
    hHJ hQ hDH hDa hD

/-- **The radicals of a refined lattice chain.** Let the lattice chain `L₂` refine `L₁`, and let
`p` be an `F`-linear projection of `End_F(V)` onto the centralizer `B` of `β` preserving `𝔓₁`.
If `(𝔓₂ : 𝔓₁)` is finite, then
`(𝔓₂ : 𝔓₁) = (𝔄₁ ∩ a_β(A) : 𝔄₂ ∩ a_β(A)) · (𝔔₂ : 𝔔₁)`, where `𝔔ᵢ = 𝔓ᵢ ∩ B`. The proof applies
the duality of indices BK93 (5.1.5) to `𝔓₁ ⊆ 𝔓₂`, giving `(𝔓₂ : 𝔓₁) = (𝔄₁ : 𝔄₂)`, and to
`𝔄₂ + (𝔄₁ ∩ a_β(A)) ⊆ 𝔄₁`, whose dual inclusion `𝔓₁ ⊆ 𝔓₁ + 𝔔₂` has index `(𝔔₂ : 𝔔₁)`.
Multiplicativity of indices along `𝔄₂ ⊆ 𝔄₂ + (𝔄₁ ∩ a_β(A)) ⊆ 𝔄₁` then supplies the remaining
factor `(𝔄₂ + (𝔄₁ ∩ a_β(A)) : 𝔄₂) = (𝔄₁ ∩ a_β(A) : 𝔄₂ ∩ a_β(A))`. -/
theorem refinement_endFiltration_one_relIndex {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ)
    {L₁ L₂ : LatticeChain 𝒪[F] F V} (hrefine : ∀ i, ∃ j, L₂.lattice j = L₁.lattice i)
    (β : A) (p : A →ₗ[F] A) (hp : ∀ x, adjointMap F β (p x) = 0)
    (hfix : ∀ x, adjointMap F β x = 0 → p x = x)
    (hP : ∀ x ∈ L₁.endFiltration 1, p x ∈ L₁.endFiltration 1)
    (hfin : (L₁.endFiltration 1).toAddSubgroup.relIndex (L₂.endFiltration 1).toAddSubgroup ≠ 0) :
    (L₁.endFiltration 1).toAddSubgroup.relIndex (L₂.endFiltration 1).toAddSubgroup =
      (L₂.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β)).toAddSubgroup.relIndex
          (L₁.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β)).toAddSubgroup *
        (centralizerLattice L₁ β 1).toAddSubgroup.relIndex
          (centralizerLattice L₂ β 1).toAddSubgroup := by
  have := L₁.finiteDimensional
  obtain ⟨horder, hP₁₂⟩ := LatticeChain.refinement_order_endFiltration_bounds hrefine
  have hO : L₂.endFiltration 0 ≤ L₁.endFiltration 0 := fun x hx => horder hx
  have hdual (L : LatticeChain 𝒪[F] F V) (n m : ℤ) (h : 1 - n = m) :
      traceLatticeDual (L.endFiltration n) = L.endFiltration m := by
    rw [traceLatticeDual_endFiltration, h]
  have h1 := relIndex_traceLatticeDual hψ (L₁.fg_endFiltration 1) hfin
  rw [hdual L₂ 1 0 (by norm_num), hdual L₁ 1 0 (by norm_num)] at h1
  have hXO : L₂.endFiltration 0 ⊔ (L₁.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β)) ≤
      L₁.endFiltration 0 := sup_le hO inf_le_left
  have h2 := submodule_relIndex_mul_relIndex
    (le_sup_left : L₂.endFiltration 0 ≤
      L₂.endFiltration 0 ⊔ (L₁.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β))) hXO
  have hfinX : (L₂.endFiltration 0 ⊔
      (L₁.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β))).toAddSubgroup.relIndex
        (L₁.endFiltration 0).toAddSubgroup ≠ 0 := by
    have h := hfin
    rw [← h1, ← h2] at h
    exact right_ne_zero_of_mul h
  have h3 := relIndex_traceLatticeDual hψ ((L₁.fg_endFiltration 0).of_le hXO) hfinX
  have e1 : L₂.endFiltration 1 ⊓ (L₁.endFiltration 1 ⊔ LinearMap.ker (adjointMap 𝒪[F] β)) =
      L₁.endFiltration 1 ⊔ centralizerLattice L₂ β 1 := by
    rw [inf_comm, sup_inf_assoc_of_le _ hP₁₂, inf_comm (LinearMap.ker _)]
    rfl
  have e2 : L₁.endFiltration 1 ⊓ centralizerLattice L₂ β 1 = centralizerLattice L₁ β 1 := by
    change L₁.endFiltration 1 ⊓ (L₂.endFiltration 1 ⊓ _) = L₁.endFiltration 1 ⊓ _
    rw [← inf_assoc, inf_eq_left.mpr hP₁₂]
  rw [hdual L₁ 0 1 (by norm_num), traceLatticeDual_sup, hdual L₂ 0 1 (by norm_num),
    traceLatticeDual_order_inf_range L₁ β p hp hfix hP, e1, submodule_relIndex_sup_left,
    ← submodule_inf_relIndex_right (L₁.endFiltration 1) (centralizerLattice L₂ β 1), e2] at h3
  have e3 : L₂.endFiltration 0 ⊓ (L₁.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β)) =
      L₂.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] β) := by
    rw [← inf_assoc, inf_eq_left.mpr hO]
  rw [← h1, ← h2, h3, submodule_relIndex_sup_left,
    ← submodule_inf_relIndex_right (L₂.endFiltration 0), e3]

private theorem nested_index_arith {P₁ z₂ r w₁ c a s e b : ℕ} (h1 : P₁ * (z₂ * r * w₁) = c * a)
    (h2 : P₁ * (r * s) * (z₂ * (w₁ * s)) = e * b) : b * e * w₁ ^ 2 = a * c * (w₁ * s) ^ 2 :=
  calc b * e * w₁ ^ 2 = (e * b) * w₁ ^ 2 := by ring
    _ = (P₁ * (r * s) * (z₂ * (w₁ * s))) * w₁ ^ 2 := by rw [h2]
    _ = (P₁ * (z₂ * r * w₁)) * (w₁ * s) ^ 2 := by ring
    _ = a * c * (w₁ * s) ^ 2 := by rw [h1]; ring

/-- **The level-one lattices of nested simple strata.** Let `[𝔄₁, n₁, 0, β]` and `[𝔄₂, n₂, 0, β]`
be simple strata, the chain of `𝔄₂` refining that of `𝔄₁`, and let `D ⊆ 𝔥¹(β, 𝔄₁) ∩ 𝔥¹(β, 𝔄₂)`
be a lattice with `a_β(D) ⊆ 𝔄₂` and `(𝔓₂ : D)` finite. With `𝔔ᵢ = 𝔓ᵢ ∩ B`,
`(𝔥¹₂ : D) · (𝔍¹₂ : D) · (𝔔₁ : D ∩ 𝔔₁)² = (𝔥¹₁ : D) · (𝔍¹₁ : D) · (𝔔₂ : D ∩ 𝔔₂)²`. -/
theorem nested_simpleLayer_relIndex {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ)
    (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b) (h0₁ : S₁.r = 0) (h0₂ : S₂.r = 0)
    (hs₁ : S₁.IsSimple) (hs₂ : S₂.IsSimple)
    (hrefine : ∀ i, ∃ j, S₂.chain.lattice j = S₁.chain.lattice i)
    (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice) {D : Submodule 𝒪[F] A}
    (hD₁ : D ≤ simpleHLayer S₁.chain S₁.n S₁.b q₁.tail 1)
    (hD₂ : D ≤ simpleHLayer S₂.chain S₂.n S₂.b q₂.tail 1)
    (hDa : D.map (adjointMap 𝒪[F] S₁.b) ≤ S₂.chain.endFiltration 0)
    (hD : D.toAddSubgroup.relIndex (S₂.chain.endFiltration 1).toAddSubgroup ≠ 0) :
    D.toAddSubgroup.relIndex (simpleHLayer S₂.chain S₂.n S₂.b q₂.tail 1).toAddSubgroup *
        D.toAddSubgroup.relIndex (simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1).toAddSubgroup *
        D.toAddSubgroup.relIndex (centralizerLattice S₁.chain S₁.b 1).toAddSubgroup ^ 2 =
      D.toAddSubgroup.relIndex (simpleHLayer S₁.chain S₁.n S₁.b q₁.tail 1).toAddSubgroup *
        D.toAddSubgroup.relIndex (simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1).toAddSubgroup *
        D.toAddSubgroup.relIndex (centralizerLattice S₂.chain S₁.b 1).toAddSubgroup ^ 2 := by
  have := S₁.chain.finiteDimensional
  have ha : adjointMap 𝒪[F] S₂.b = adjointMap 𝒪[F] S₁.b := by rw [hb]
  have hQ₂ : centralizerLattice S₂.chain S₂.b 1 = centralizerLattice S₂.chain S₁.b 1 := by rw [hb]
  obtain ⟨horder, hP₁₂⟩ := LatticeChain.refinement_order_endFiltration_bounds hrefine
  have hO : S₂.chain.endFiltration 0 ≤ S₁.chain.endFiltration 0 := fun x hx => horder hx
  have hDP₁ : D ≤ S₁.chain.endFiltration 1 := hD₁.trans inf_le_right
  have hfin := submodule_relIndex_ne_zero_of_le hDP₁ hP₁₂ hD
  have STR₁ := simpleLayer_relIndex_mul hψ S₁ h0₁ hs₁ q₁ hD₁ (hDa.trans hO) hfin.1
  have STR₂ := simpleLayer_relIndex_mul hψ S₂ h0₂ hs₂ q₂ hD₂ (by rw [ha]; exact hDa) hD
  rw [ha, hQ₂] at STR₂
  obtain ⟨hf, hnorm⟩ := hs₁.1.1
  obtain ⟨p, hp, hfix, hP, -⟩ := exists_common_centralizer_projection S₁.chain S₁.b hf hnorm 1
    (centralizerUnitGroup S₁.b).one_mem
  have ORD := refinement_endFiltration_one_relIndex hψ hrefine S₁.b p hp hfix hP hfin.2
  have hz := submodule_relIndex_mul_relIndex
    (le_inf hDa LinearMap.map_le_range :
      D.map (adjointMap 𝒪[F] S₁.b) ≤
        S₂.chain.endFiltration 0 ⊓ LinearMap.range (adjointMap 𝒪[F] S₁.b))
    (inf_le_inf_right (LinearMap.range (adjointMap 𝒪[F] S₁.b)) hO)
  have hQ₁₂ : centralizerLattice S₁.chain S₁.b 1 ≤ centralizerLattice S₂.chain S₁.b 1 :=
    inf_le_inf_right _ hP₁₂
  have e : D ⊓ centralizerLattice S₂.chain S₁.b 1 =
      D ⊓ centralizerLattice S₁.chain S₁.b 1 ⊓ centralizerLattice S₂.chain S₁.b 1 := by
    apply le_antisymm
    · intro x hx
      exact ⟨⟨hx.1, hDP₁ hx.1, hx.2.2⟩, hx.2⟩
    · exact inf_le_inf_right _ inf_le_left
  have hw : D.toAddSubgroup.relIndex (centralizerLattice S₂.chain S₁.b 1).toAddSubgroup =
      D.toAddSubgroup.relIndex (centralizerLattice S₁.chain S₁.b 1).toAddSubgroup *
        (centralizerLattice S₁.chain S₁.b 1).toAddSubgroup.relIndex
          (centralizerLattice S₂.chain S₁.b 1).toAddSubgroup := by
    rw [← submodule_inf_relIndex_right D, e, submodule_inf_relIndex_right,
      ← submodule_relIndex_inf_mul_relIndex, inf_eq_left.mpr hQ₁₂]
  have hPD : D.toAddSubgroup.relIndex (S₂.chain.endFiltration 1).toAddSubgroup =
      D.toAddSubgroup.relIndex (S₁.chain.endFiltration 1).toAddSubgroup *
        (S₁.chain.endFiltration 1).toAddSubgroup.relIndex (S₂.chain.endFiltration 1).toAddSubgroup :=
    (submodule_relIndex_mul_relIndex hDP₁ hP₁₂).symm
  rw [← hz] at STR₁
  rw [hPD, ORD, hw] at STR₂
  rw [hw]
  exact nested_index_arith STR₁ STR₂

end TraceDuality

section Degree

variable {F : Type uF} [Field F] [ValuativeRel F] {V : Type uV} [AddCommGroup V] [Module F V]

/-- **Unit-group indices as lattice indices.** For `N ≥ 1` and a subgroup `K` of `G` whose members
are the units `g` with `g - 1 ∈ X`, where `X ⊆ 𝔓` is a lattice, `(K : K ∩ U^N(𝔄)) = (X : X ∩ 𝔓^N)`. -/
theorem LatticeChain.unitFiltration_relIndex_eq (L : LatticeChain 𝒪[F] F V) {N : ℕ} (hN : 1 ≤ N)
    {K : Subgroup (Module.End F V)ˣ} {X : Submodule 𝒪[F] (Module.End F V)}
    (hK : ∀ g : (Module.End F V)ˣ, g ∈ K ↔ (g : Module.End F V) - 1 ∈ X)
    (hX : X ≤ L.endFiltration 1) :
    (L.unitFiltration N).relIndex K =
      (L.endFiltration N).toAddSubgroup.relIndex X.toAddSubgroup := by
  refine relIndex_eq_of_sub_one_mem (X := X.toAddSubgroup) (D := (L.endFiltration N).toAddSubgroup)
    hK (fun g => L.mem_unitFiltration_of_sub_one_iff hN) ?_ ?_
  · intro g hg d hd
    have h : (g : Module.End F V) * d = d + ((g : Module.End F V) - 1) * d := by
      rw [sub_mul, one_mul, add_sub_cancel]
    rw [h]
    refine add_mem hd (L.endFiltration_antitone ?_ (L.mul_mem_endFiltration ((hK g).mp hg |> hX) hd))
    omega
  · intro x hx
    obtain ⟨g, -, hg⟩ := L.exists_mem_unitFiltration (n := 1) le_rfl (hX hx)
    exact ⟨g, by rw [hg, add_sub_cancel_left]⟩

private theorem degree_arith {a b c e d₁ d₂ x y P s w₁ w₂ : ℕ} (E1 : a * d₁ ^ 2 = c)
    (E2 : b * d₂ ^ 2 = e) (E3 : e * y = P) (E4 : c * s * x = P) (EW : w₁ * s = w₂)
    (LAT : b * e * w₁ ^ 2 = a * c * w₂ ^ 2) (ha : a ≠ 0) (hc : c ≠ 0) (hw : w₂ ≠ 0) :
    d₁ * x = d₂ * y := by
  have h1 : (d₁ * x) ^ 2 * (a * c * w₂ ^ 2) = (P * w₁) ^ 2 := by
    rw [← EW, ← E4, ← E1]
    ring
  have h2 : (d₂ * y) ^ 2 * (a * c * w₂ ^ 2) = (P * w₁) ^ 2 := by
    rw [← LAT, ← E3, ← E2]
    ring
  have hpos : 0 < a * c * w₂ ^ 2 :=
    Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero ha hc) (pow_ne_zero 2 hw))
  exact Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm))

end Degree

/-- **BK93 (5.1.17), for nested orders.** Proof of `NestedHeisenbergDegreeStatement`. -/
theorem nestedHeisenbergDegree : NestedHeisenbergDegreeStatement.{uF, uV, uW₁, uW₂} := by
  intro F _ _ _ _ V _ _ ψF hψ S₁ S₂ hb h0₁ h0₂ hs₁ hs₂ hrefine q₁ q₂ θ₁ hθ₁ θ₂ hθ₂
    W₁ _ _ η₁ hη₁ W₂ _ _ η₂ hη₂
  have := S₂.chain.finiteDimensional
  obtain ⟨-, hdim₁, -⟩ := (heisenbergRepresentation_of.{uF, uV, uW₁, uW₁, uW₁}
    simpleCharacterPairing simpleCharacterIntertwining simpleStratumGroupProperties
    F V ψF hψ S₁ h0₁ hs₁ q₁ θ₁ hθ₁).2.2 W₁ η₁ hη₁
  obtain ⟨-, hdim₂, -⟩ := (heisenbergRepresentation_of.{uF, uV, uW₂, uW₂, uW₂}
    simpleCharacterPairing simpleCharacterIntertwining simpleStratumGroupProperties
    F V ψF hψ S₂ h0₂ hs₂ q₂ θ₂ hθ₂).2.2 W₂ η₂ hη₂
  -- the groups and lattices
  set L₁ := S₁.chain with hL₁
  set L₂ := S₂.chain with hL₂
  set β := S₁.b with hβdef
  set H₁ := simpleHGroup L₁ S₁.n S₁.b q₁.tail 1 with hH₁def
  set J₁ := simpleJGroup L₁ S₁.n S₁.b q₁.tail 1 with hJ₁def
  set H₂ := simpleHGroup L₂ S₂.n S₂.b q₂.tail 1 with hH₂def
  set J₂ := simpleJGroup L₂ S₂.n S₂.b q₂.tail 1 with hJ₂def
  set UB := relativeUnitFiltration L₂ β 1 with hUBdef
  set K := UB ⊔ J₁ with hKdef
  set U₁ := L₂.unitFiltration 1 with hU₁def
  -- a deep congruence subgroup inside both `H¹`
  obtain ⟨k₁, hk₁, hU₁H⟩ := exists_unitFiltration_le_simpleHGroup_one hψ L₁ S₁.n S₁.b q₁.tail hθ₁
  obtain ⟨k₂, hk₂, hU₂H⟩ := exists_unitFiltration_le_simpleHGroup_one hψ L₂ S₂.n S₂.b q₂.tail hθ₂
  set N := L₂.period * k₁ + k₂ + S₂.n.toNat with hNdef
  have hN : 1 ≤ N := by omega
  set UN := L₂.unitFiltration N with hUNdef
  set D := L₂.endFiltration N with hDdef
  have hUNH₁ : UN ≤ H₁ := by
    refine (L₂.unitFiltration_antitone (by omega : L₂.period * k₁ ≤ N)).trans
      ((LatticeChain.unitFiltration_period_mul_le_of_refinement hrefine hk₁).trans
        ((L₁.unitFiltration_antitone ?_).trans hU₁H))
    exact Nat.le_mul_of_pos_left k₁ L₁.period_pos
  have hUNH₂ : UN ≤ H₂ := (L₂.unitFiltration_antitone (by omega : k₂ ≤ N)).trans hU₂H
  have hH₁J₁ : H₁ ≤ J₁ := simpleHGroup_le_simpleJGroup _ _ _ _ 1
  have hH₂J₂ : H₂ ≤ J₂ := simpleHGroup_le_simpleJGroup _ _ _ _ 1
  have hUNJ₁ : UN ≤ J₁ := hUNH₁.trans hH₁J₁
  have hUNJ₂ : UN ≤ J₂ := hUNH₂.trans hH₂J₂
  have hJ₁U : J₁ ≤ U₁ := (simpleJGroup_le_unitFiltration _ _ _ _ 1).trans
    (LatticeChain.refinement_unitFiltration_bounds hrefine).2
  have hJ₂U : J₂ ≤ U₁ := simpleJGroup_le_unitFiltration _ _ _ _ 1
  have hUBU : UB ≤ U₁ := inf_le_right
  have hKU : K ≤ U₁ := sup_le hUBU hJ₁U
  -- lattice descriptions
  obtain ⟨-, hP₁₂⟩ := LatticeChain.refinement_order_endFiltration_bounds hrefine
  have hHL₁ : simpleHLayer L₁ S₁.n S₁.b q₁.tail 1 ≤ L₂.endFiltration 1 := inf_le_right.trans hP₁₂
  have hJL₁ : simpleJLayer L₁ S₁.n S₁.b q₁.tail 1 ≤ L₂.endFiltration 1 := inf_le_right.trans hP₁₂
  have hHL₂ : simpleHLayer L₂ S₂.n S₂.b q₂.tail 1 ≤ L₂.endFiltration 1 := inf_le_right
  have hJL₂ : simpleJLayer L₂ S₂.n S₂.b q₂.tail 1 ≤ L₂.endFiltration 1 := inf_le_right
  have hQL₁ : centralizerLattice L₁ β 1 ≤ L₂.endFiltration 1 := inf_le_left.trans hP₁₂
  have hQL₂ : centralizerLattice L₂ β 1 ≤ L₂.endFiltration 1 := inf_le_left
  have hcent : ∀ g : (Module.End F V)ˣ, g ∈ centralizerUnitGroup β ↔
      (g : Module.End F V) - 1 ∈ LinearMap.ker (adjointMap 𝒪[F] β) := by
    intro g
    rw [LinearMap.mem_ker]
    change β * (g : Module.End F V) = (g : Module.End F V) * β ↔
      β * ((g : Module.End F V) - 1) - ((g : Module.End F V) - 1) * β = 0
    rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right, sub_eq_zero]
  have mUB : ∀ g : (Module.End F V)ˣ, g ∈ UB ↔
      (g : Module.End F V) - 1 ∈ centralizerLattice L₂ β 1 := by
    intro g
    change g ∈ centralizerUnitGroup β ∧ g ∈ L₂.unitFiltration 1 ↔
      _ ∈ L₂.endFiltration 1 ⊓ LinearMap.ker (adjointMap 𝒪[F] β)
    rw [Submodule.mem_inf, hcent, L₂.mem_unitFiltration_of_sub_one_iff le_rfl]
    exact and_comm
  have mJB : ∀ g : (Module.End F V)ˣ, g ∈ J₁ ⊓ UB ↔
      (g : Module.End F V) - 1 ∈ centralizerLattice L₁ β 1 := by
    intro g
    rw [Subgroup.mem_inf, simpleJGroup_mem_iff_of_pos S₁ h0₁ hs₁ q₁ le_rfl, mUB]
    constructor
    · rintro ⟨hJ, -, hk⟩
      exact ⟨(inf_le_right : simpleJLayer L₁ S₁.n S₁.b q₁.tail 1 ≤ _) hJ, hk⟩
    · intro h
      exact ⟨(centralizer_le_simpleLayers L₁ S₁.n S₁.b q₁.tail).2 h, hP₁₂ h.1, h.2⟩
  -- group indices as lattice indices
  have gH₁ := L₂.unitFiltration_relIndex_eq hN
    (fun g => simpleHGroup_mem_iff_of_pos S₁ h0₁ hs₁ q₁ le_rfl (g := g)) hHL₁
  have gJ₁ := L₂.unitFiltration_relIndex_eq hN
    (fun g => simpleJGroup_mem_iff_of_pos S₁ h0₁ hs₁ q₁ le_rfl (g := g)) hJL₁
  have gH₂ := L₂.unitFiltration_relIndex_eq hN
    (fun g => simpleHGroup_mem_iff_of_pos S₂ h0₂ hs₂ q₂ le_rfl (g := g)) hHL₂
  have gJ₂ := L₂.unitFiltration_relIndex_eq hN
    (fun g => simpleJGroup_mem_iff_of_pos S₂ h0₂ hs₂ q₂ le_rfl (g := g)) hJL₂
  have gU : UN.relIndex U₁ = D.toAddSubgroup.relIndex (L₂.endFiltration 1).toAddSubgroup :=
    L₂.unitFiltration_relIndex_eq hN (X := L₂.endFiltration 1)
      (fun g => L₂.mem_unitFiltration_of_sub_one_iff le_rfl (g := g)) le_rfl
  have gUB := L₂.unitFiltration_relIndex_eq hN mUB hQL₂
  have gJB := L₂.unitFiltration_relIndex_eq hN mJB hQL₁
  -- finiteness
  have hDfin : D.toAddSubgroup.relIndex (L₂.endFiltration 1).toAddSubgroup ≠ 0 := by
    rw [← gU]
    obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have := L₂.unitFiltration_finiteIndex_in_one k
    change ((L₂.unitFiltration N).subgroupOf (L₂.unitFiltration 1)).index ≠ 0
    rw [hk]
    exact Subgroup.FiniteIndex.index_ne_zero
  -- the additive identity
  have hD₁ : D ≤ simpleHLayer L₁ S₁.n S₁.b q₁.tail 1 := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := L₂.exists_mem_unitFiltration hN hx
    have h := (simpleHGroup_mem_iff_of_pos S₁ h0₁ hs₁ q₁ le_rfl).mp (hUNH₁ hg)
    rwa [hgx, add_sub_cancel_left] at h
  have hD₂ : D ≤ simpleHLayer L₂ S₂.n S₂.b q₂.tail 1 := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := L₂.exists_mem_unitFiltration hN hx
    have h := (simpleHGroup_mem_iff_of_pos S₂ h0₂ hs₂ q₂ le_rfl).mp (hUNH₂ hg)
    rwa [hgx, add_sub_cancel_left] at h
  have hβ : β ∈ L₂.endFiltration (-S₂.n) := by
    have h : S₂.b ∈ S₂.chain.endFiltration (-S₂.n) :=
      PureApproximation.mem_endFiltration_of_le_valuation S₂.chain
        (by exact_mod_cast S₂.valuation_ge)
    rw [hb] at h
    exact h
  have hDa : D.map (adjointMap 𝒪[F] β) ≤ L₂.endFiltration 0 := by
    rintro _ ⟨x, hx, rfl⟩
    show β * x - x * β ∈ L₂.endFiltration 0
    have hle : (0 : ℤ) ≤ -S₂.n + (N : ℤ) := by omega
    have hle' : (0 : ℤ) ≤ (N : ℤ) + -S₂.n := by omega
    exact sub_mem (L₂.endFiltration_antitone hle (L₂.mul_mem_endFiltration hβ hx))
      (L₂.endFiltration_antitone hle' (L₂.mul_mem_endFiltration hx hβ))
  have LAT := nested_simpleLayer_relIndex hψ S₁ S₂ hb h0₁ h0₂ hs₁ hs₂ hrefine q₁ q₂ hD₁ hD₂ hDa
    hDfin
  -- group relations
  have E1 : D.toAddSubgroup.relIndex (simpleHLayer L₁ S₁.n S₁.b q₁.tail 1).toAddSubgroup *
      Module.finrank ℂ W₁ ^ 2 =
      D.toAddSubgroup.relIndex (simpleJLayer L₁ S₁.n S₁.b q₁.tail 1).toAddSubgroup := by
    rw [← gH₁, ← gJ₁, hdim₁]
    exact Subgroup.relIndex_mul_relIndex _ _ _ hUNH₁ hH₁J₁
  have E2 : D.toAddSubgroup.relIndex (simpleHLayer L₂ S₂.n S₂.b q₂.tail 1).toAddSubgroup *
      Module.finrank ℂ W₂ ^ 2 =
      D.toAddSubgroup.relIndex (simpleJLayer L₂ S₂.n S₂.b q₂.tail 1).toAddSubgroup := by
    rw [← gH₂, ← gJ₂, hdim₂]
    exact Subgroup.relIndex_mul_relIndex _ _ _ hUNH₂ hH₂J₂
  have E3 : D.toAddSubgroup.relIndex (simpleJLayer L₂ S₂.n S₂.b q₂.tail 1).toAddSubgroup *
      J₂.relIndex U₁ = D.toAddSubgroup.relIndex (L₂.endFiltration 1).toAddSubgroup := by
    rw [← gJ₂, ← gU]
    exact Subgroup.relIndex_mul_relIndex _ _ _ hUNJ₂ hJ₂U
  have E4 : D.toAddSubgroup.relIndex (simpleJLayer L₁ S₁.n S₁.b q₁.tail 1).toAddSubgroup *
      J₁.relIndex K * K.relIndex U₁ =
      D.toAddSubgroup.relIndex (L₂.endFiltration 1).toAddSubgroup := by
    rw [← gJ₁, ← gU, Subgroup.relIndex_mul_relIndex _ _ _ hUNJ₁ le_sup_right]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (hUNJ₁.trans le_sup_right) hKU
  have Es : J₁.relIndex K = J₁.relIndex UB := by
    have h := index_subgroupOf_eq_of_forall_mul (Γ := K) (P := J₁) (U := UB) (Q := J₁ ⊓ UB)
      le_sup_left inf_le_left (fun x hx hu => ⟨hx, hu⟩) (by
        intro γ hγ
        have hγ0 : γ ∈ relativeUnitFiltration L₂ S₁.b 0 ⊔ J₁ :=
          sup_le_sup_right (inf_le_inf_left _ (L₂.unitFiltration_antitone (by norm_num))) _ hγ
        exact exists_mul_of_mem_sup_simpleJGroup S₁ h0₁ hs₁ q₁ hrefine hγ0 (hKU hγ))
    change (J₁.subgroupOf K).index = J₁.relIndex UB
    rw [h, ← Subgroup.inf_relIndex_right J₁ UB]
    rfl
  have EW : D.toAddSubgroup.relIndex (centralizerLattice L₁ β 1).toAddSubgroup * J₁.relIndex K =
      D.toAddSubgroup.relIndex (centralizerLattice L₂ β 1).toAddSubgroup := by
    rw [← gJB, ← gUB, Es, Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.mpr hUNJ₁]
  exact degree_arith E1 E2 E3 E4 EW LAT
    (submodule_relIndex_ne_zero_of_le_right hHL₁ hDfin)
    (submodule_relIndex_ne_zero_of_le_right hJL₁ hDfin)
    (submodule_relIndex_ne_zero_of_le_right hQL₂ hDfin)

end Langlands.BushnellKutzko
