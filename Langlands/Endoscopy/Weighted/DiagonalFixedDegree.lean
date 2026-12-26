import Langlands.Endoscopy.Weighted.DiagonalTwist

/-! # A fixed splitting degree for diagonal twists -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open PrimeDescent ValuativeRel LocalGalois.Separable

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ)

namespace PrimeDescent.UnramifiedStage
local notation "Ω" => SeparableClosure F

/-- A prescribed stage covers the quotient as soon as its degree is a
multiple of the group order. -/
theorem covers_of_card_dvd (Q : UnramifiedStage F) (hd : Nat.card Γ ∣ Module.finrank F Q.K) :
    Q.Covers π := by
  obtain ⟨R, hR, _⟩ := exists_covering π 1 Nat.one_pos
  let C : UnramifiedStage F := ⟨Q.K ⊔ R.K, (finiteUnramifiedMaximality F _).mp
    (sup_le Q.le_inertia R.le_inertia)⟩
  have hC : C.Covers π := le_trans hR (show R.K ≤ Q.K ⊔ R.K from le_sup_right)
  let r : Gal(Ω/F) →* Gal(Q.K/F) := AlgEquiv.restrictNormalHom Q.K
  let g := r C.frobeniusLift
  have h (σ : Gal(Ω/F)) : ∃ j : ℕ, π.proj σ = π.proj C.frobeniusLift ^ j ∧ r σ = g ^ j := by
    obtain ⟨j, he, hj⟩ := hC.powers σ
    refine ⟨j, he, ?_⟩
    change r σ = r C.frobeniusLift ^ j
    rw [← map_pow]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    simp only [r, AlgEquiv.restrictNormalHom_apply]
    exact hj ⟨x.val, (show Q.K ≤ C.K from le_sup_left) x.prop⟩
  have ho : orderOf g = Module.finrank F Q.K := by
    rw [← IsGalois.card_aut_eq_finrank]
    apply orderOf_eq_card_of_forall_mem_powers
    intro τ
    obtain ⟨j, _, hj⟩ := h (τ.liftNormal Ω)
    exact ⟨j, hj.symm.trans (AlgEquiv.restrict_liftNormal _ _)⟩
  unfold Covers
  rw [← InfiniteGalois.fixedField_fixingSubgroup Q.K]
  apply IntermediateField.fixedField_le
  intro σ hσ
  obtain ⟨j, he, hj⟩ := h σ
  have hg : g ^ j = 1 := hj.symm.trans ((AlgEquiv.restrictNormal_eq_one_iff Q.K σ).mpr
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ))
  have hdj : Module.finrank F Q.K ∣ j := ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hg
  rw [MonoidHom.mem_ker, he]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans (hd.trans hdj))

end PrimeDescent.UnramifiedStage

namespace DiagonalTwist

/-- Degree for which the chart, auxiliary marked orbit and local expansion
can all be chosen independently of the residue cardinality. -/
def splittingDegree (n : ℕ) : ℕ := n.totient * n * 3

variable {n : ℕ} [NeZero n]

theorem splittingDegree_large (n : ℕ) [NeZero n] : 2 < splittingDegree n := by
  exact Nat.le_of_dvd (show 0 < n.totient * n * 3 from NeZero.pos _) (dvd_mul_left 3 _)

omit [Finite Γ] in
private theorem map_generator {G : Type*} [Group G] (x : G) (y : Γ)
    (hx : ∀ z, ∃ j : ℕ, x ^ j = z) (hy : orderOf y ∣ orderOf x) :
    ∃ d : G →* Γ, d x = y := by
  choose a ha using hx
  have he (z : G) (j : ℕ) (hj : x ^ j = z) : y ^ a z = y ^ j := by
    apply pow_eq_pow_of_modEq _ (orderOf_dvd_iff_pow_eq_one.mp hy)
    rw [← pow_eq_pow_iff_modEq, ha, hj]
  exact ⟨{ toFun := fun z => y ^ a z
           map_one' := (he 1 0 (pow_zero x)).trans (pow_zero y)
           map_mul' := fun z w => by rw [← pow_add]; apply he; rw [pow_add, ha, ha] },
      (he x 1 (pow_one x)).trans (pow_one y)⟩

/-- Recover the extension degree from the orders of the two finite fields. -/
theorem finrank_eq_of_card_pow {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Finite K] {c : ℕ} (hcard : Nat.card K = Nat.card k ^ c) : Module.finrank k K = c := by
  have hq : 1 < Nat.card k := by
    have : 0 < Nat.card k - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
    omega
  exact Nat.pow_right_injective hq
    ((Module.natCard_eq_pow_finrank (K := k) (V := K)).symm.trans hcard)

private theorem twist_of_degree {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Finite K] [Algebra k (SeparableClosure F)] (E : UnramifiedSeries π k K)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : ¬ p ∣ n) (hd : Nat.card Γ ∣ n)
    (hcard : Nat.card K = Nat.card k ^ splittingDegree n) : Nonempty (DiagonalTwist π k K n) := by
  have hm := finrank_eq_of_card_pow hcard
  have hc : (Nat.card k).Coprime n := by
    let := ZMod.algebra k p
    rw [← FiniteField.pow_finrank_eq_natCard p k]
    exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd hp).symm
  have hn : n ∣ Module.finrank k K := by
    rw [hm, splittingDegree]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hu : n ∣ Nat.card K - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := K), hm, splittingDegree, mul_assoc,
      pow_mul]
    have he := (Nat.ModEq.pow_totient hc).pow (n * 3)
    rw [one_pow] at he
    exact he.symm.dvd'
  obtain ⟨P⟩ := DiagonalPencil.nonempty k K (NeZero.pos n) hn hu
  have hg (x : rootsOfUnity n K) : ∃ j : ℕ, P.multiplier true ^ j = x := by
    obtain ⟨j, _, hj⟩ := P.primitive.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n x.val).mp x.property)
    exact ⟨j, Subtype.ext (Units.ext (by rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]; exact hj))⟩
  have ho : orderOf (P.multiplier true) = n :=
    (orderOf_eq_card_of_forall_mem_powers hg).trans P.primitive.card_rootsOfUnity
  obtain ⟨d, he⟩ := map_generator _ (π.proj E.fr) hg (ho.symm ▸ (orderOf_dvd_natCard _).trans hd)
  exact ⟨P, E, d, he, hm.symm ▸ splittingDegree_large n⟩

/-- Choose the splitting field with the stated degree, uniformly in the local field. -/
theorem exists_fixedDegree (p : ℕ) [Fact p.Prime] [CharP F p] (hp : ¬ p ∣ n)
    (hd : Nat.card Γ ∣ n) :
    ∃ (Q : UnramifiedStage F) (_ : Algebra 𝓀[F] F) (_ : Algebra 𝓀[F] (SeparableClosure F))
      (_ : IsScalarTower 𝓀[F] F (SeparableClosure F)) (_ : Algebra 𝓀[F] 𝓀[Q.K]),
      Module.finrank F Q.K = splittingDegree n ∧ Nonempty (DiagonalTwist π 𝓀[F] 𝓀[Q.K] n) := by
  have hpos := Nat.zero_lt_of_lt (splittingDegree_large n)
  let Q := UnramifiedStage.ofDegree F _ hpos
  have he : Module.finrank F Q.K = splittingDegree n := UnramifiedStage.finrank_ofDegree F _ hpos
  have hQ : Q.Covers π := Q.covers_of_card_dvd π (by
    rw [he, splittingDegree]; exact hd.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  obtain ⟨_, _, _, _, ⟨E⟩⟩ := hQ.exists_series p
  have : CharP 𝓀[F] p := (algebraMap 𝓀[F] F).charP (algebraMap 𝓀[F] F).injective p
  have hcard := Q.residue
  rw [he] at hcard
  exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, he,
    twist_of_degree π E p hp hd hcard⟩

end DiagonalTwist
end Langlands.Endoscopy.Weighted
