import Langlands.BaseChange.Unitary.PrincipalSeriesChamber
import Langlands.BaseChange.Unitary.UnramifiedRootDescent
import Langlands.BaseChange.Unitary.PrincipalSeriesDescent
import Langlands.BaseChange.Unitary.PrincipalSeriesElementaryReflections

/-! # The extremal absolute parameter and descent by single inversions -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries

universe u

namespace PrincipalSeries.RootData

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} {R : RootData T} {τ : T.Lattice} {χ : B.UnramifiedCharacter}

/-- Every nonidentity Weyl element has a left descent at a root whose reflection
inverts just that root. -/
def HasReflectionDescent (R : RootData T) : Prop :=
  ∀ w : B.W, w ≠ 1 → ∃ i, R.inversions (R.reflection i) = {i} ∧ i ∈ R.inversions w⁻¹

/-- On a regular positive cocharacter, a character with nonnegative pairings at the
single-inversion reflections is maximal on the Weyl orbit. Equality forces invariance
of its entire absolute parameter. -/
theorem HasReflectionDescent.mu_le (h : R.HasReflectionDescent) (hp : R.IsRegularPositive τ)
    (hc : ∀ i, R.inversions (R.reflection i) = {i} → 0 ≤ T.mu χ (R.coroot i)) (w : B.W) :
    T.mu χ (R.actLattice w τ) ≤ T.mu χ τ ∧
      (T.mu χ (R.actLattice w τ) = T.mu χ τ → ∀ t, T.mu χ (R.actLattice w t) = T.mu χ t) := by
  induction w using WellFounded.induction (measure (fun w : B.W => (R.inversions w).card)).wf with
  | h w ih =>
    by_cases hw : w = 1
    · simp [hw]
    obtain ⟨i, hs, hi⟩ := h w hw
    obtain ⟨l, hl⟩ := R.exists_inverse_inversion hi
    have hlw := (R.mem_inversions w l).mpr ⟨i, hl⟩
    let v := R.reflection i * w
    have ht : R.inversions v = (R.inversions w).erase l := R.inversions_mul_simple hp hs hl
    have hlt : (R.inversions v).card < (R.inversions w).card := by
      rw [ht]; exact Finset.card_erase_lt_of_mem hlw
    obtain ⟨hle, heq⟩ := ih v hlt
    have hm (t : T.Lattice) : T.mu χ (R.actLattice v t) = T.mu χ (R.actLattice w t) -
        R.root i (R.actLattice w t) * T.mu χ (R.coroot i) := by
      rw [show v = R.reflection i * w from rfl, R.actLattice_mul]
      exact R.mu_reflection χ i _
    have hn := (R.inversion_sign hp _ _).1.mp hi
    rw [inv_inv] at hn
    have hn' : (R.root i (R.actLattice w τ) : ℝ) < 0 := by exact_mod_cast hn
    have hstep : T.mu χ (R.actLattice w τ) ≤ T.mu χ (R.actLattice v τ) := by
      rw [hm]
      linarith [mul_nonpos_of_nonpos_of_nonneg hn'.le (hc i hs)]
    refine ⟨hstep.trans hle, fun he t => ?_⟩
    have hv := hle.antisymm (he ▸ hstep)
    have hz : T.mu χ (R.coroot i) = 0 := by
      apply (mul_eq_zero.mp (show (R.root i (R.actLattice w τ) : ℝ) * T.mu χ (R.coroot i) = 0 by
        linarith [hm τ])).resolve_left hn'.ne
    have het := heq hv t
    rwa [hm, hz, mul_zero, sub_zero] at het

theorem HasReflectionDescent.antidominant_iff (h : R.HasReflectionDescent)
    (hp : R.IsRegularPositive τ) (χ : B.UnramifiedCharacter) :
    R.IsAntidominant χ ↔ ∀ w, T.mu χ (R.actLattice w τ) ≤ T.mu χ τ := by
  constructor
  · intro hχ w
    refine (h.mu_le hp (χ := χ) ?_ w).1
    intro i hi
    obtain ⟨j, hj, hj'⟩ := R.simple_of_inversions_nonempty hp (R.reflection i) (by simp [hi])
    rw [hi, Finset.mem_singleton] at hj'
    exact hχ i (hj' ▸ hj)
  intro hm i _
  have he := hm (R.reflection i)
  change T.mu χ ((R.action (R.reflection i) (Multiplicative.ofAdd τ)).toAdd) ≤ _ at he
  rw [R.mu_reflection] at he
  by_contra! hneg
  have hlt : (R.root i τ : ℝ) * T.mu χ (R.coroot i) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hp i) hneg
  linarith

/-- Two antidominant characters in one Weyl orbit have the same absolute value. -/
theorem HasReflectionDescent.absoluteStabilizer_of_antidominant (h : R.HasReflectionDescent)
    (hp : R.IsRegularPositive τ) (hχ : R.IsAntidominant χ) {ψ : B.UnramifiedCharacter}
    (hψ : R.IsAntidominant ψ) {w : B.W} (hw : χ.weylCharacter w = ψ.toMonoidHom) :
    w ∈ χ.absoluteStabilizer := by
  have he (t : T.Lattice) : T.mu ψ t = T.mu χ (R.actLattice w⁻¹ t) := by
    unfold TorusCoordinates.mu
    rw [← hw]
    change Real.log ‖(χ.toMonoidHom (Langlands.Group.RelativeWeyl.torusAction B.borel.M
      w⁻¹ (T.atUniformizer t)) : ℂ)‖ / Real.log (T.q : ℝ) = _
    rw [← T.mu_toAdd_valuation, R.valuation_equivariant,
      TorusCoordinates.atUniformizer, T.valuation_uniformizer]
    rfl
  have hs (i) (hi : R.inversions (R.reflection i) = {i}) : 0 ≤ T.mu χ (R.coroot i) := by
    obtain ⟨j, hj, hj'⟩ := R.simple_of_inversions_nonempty hp (R.reflection i) (by simp [hi])
    rw [hi, Finset.mem_singleton] at hj'
    exact hχ i (hj' ▸ hj)
  obtain ⟨hle, hsame⟩ := h.mu_le hp hs w⁻¹
  have hge := (h.antidominant_iff hp ψ).mp hψ w
  rw [he, he, actLattice_inv] at hge
  intro t
  let x := (T.valuation t).toAdd
  have hv : T.valuation t = T.valuation (T.atUniformizer x) := by
    rw [TorusCoordinates.atUniformizer, T.valuation_uniformizer, ofAdd_toAdd]
  rw [hw, T.toMonoidHom_eq_of_valuation_eq ψ hv, T.toMonoidHom_eq_of_valuation_eq χ hv,
    T.norm_atUniformizer, T.norm_atUniformizer, he, hsame (hle.antisymm hge)]

/-- Descent suffices for an antidominant embedding even when only some simple reflections
are known to have a single inversion. -/
theorem HasReflectionDescent.hasAntidominantEmbedding [IsTopologicalGroup G] [LocallyCompactSpace G]
    (h : R.HasReflectionDescent) (hp : R.IsRegularPositive τ) {V : SmoothRep.{0,u,u} ℂ G}
    (hirr : V.IsIrreducible) (hv : Nontrivial (fixedVectors V.representation B.level.subgroup))
    (hi : V.IsSubrepresentation (B.principalSeries χ))
    {S : Finset B.W} (hw : B.HasWeylWeights χ V S)
    (hcomm : ∀ a b : B.borel.M, a * b = b * a)
    (hdim : ∀ ψ, Module.finrank ℂ (fixedVectors (B.principalSeries ψ).representation
      B.level.subgroup) = 1)
    (hc : B.SphericalCFunctionStatement R) : BorelData.HasAntidominantEmbedding R V := by
  classical
  let A := {η : B.UnramifiedCharacter | V.IsSubrepresentation (B.principalSeries η)}
  have hfin : A.Finite := by
    refine Set.Finite.of_injOn (f := BorelData.UnramifiedCharacter.toMonoidHom) ?_ ?_
      (S.finite_toSet.image χ.weylCharacter)
    · intro η hη
      exact (BorelData.isSubrepresentation_iff_exists_label hirr hw hcomm η).mp hη
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      congr 1
  obtain ⟨η, hη, hmax⟩ := Set.exists_max_image A (fun η => T.mu η τ) hfin ⟨χ, hi⟩
  refine ⟨η, (h.antidominant_iff hp η).mpr fun w => (h.mu_le hp ?_ w).1, hη⟩
  intro i hs
  by_contra! hneg
  obtain ⟨n, hn⟩ := hc.1 (R.reflection i)
  have hcone : R.InConvergenceCone η n.classOf := by
    intro j hj
    rw [hn, hs, Finset.mem_singleton] at hj
    subst j
    rw [RootData.z, T.norm_atUniformizer]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast T.one_lt_q) hneg
  have ht := BorelData.isSubrepresentation_translate hirr hv (hdim η) hη hc n hcone
  have hm := hmax (n.translate η) ht
  rw [BorelData.mu_translate_reflection η n i hn] at hm
  have hlt : (R.root i τ : ℝ) * T.mu η (R.coroot i) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hp i) hneg
  linarith

end PrincipalSeries.RootData

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The elementary matrix descent furnishes single-inversion reflections for the
actual Weyl action on the valuation lattice. -/
theorem hasReflectionDescent (h2 : IsUnit (2 : S)) {T : TorusCoordinates C.principalSeriesBorel}
    {R : RootData T} (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none) :
    R.HasReflectionDescent := by
  let _ := LinearOrder.lift' (Finite.exists_equiv_fin C.unitary.W).choose_spec.some
    (Finite.exists_equiv_fin C.unitary.W).choose_spec.some.injective
  let M := C.fullMatrixChart h2
  intro w hw
  obtain ⟨e, he, hp, hd⟩ := M.exists_left_descent (P := none) (fun _ Q hQ => by cases hQ) hw
  obtain ⟨j, hj⟩ := (M.exists_root_iff_of_positive R hR hp.1).mpr hp.2
  have hσ := C.isMirrorFamily_entryReflectionFamily e he.lt.ne hp.2
  let s := (C.permRepresentative hσ).classOf
  have hs : M.model.weylPerm s = C.entryReflectionFamily e := C.weylPerm_permRepresentative h2 hσ
  refine ⟨j, ?_, (M.mem_inversions_iff hR hj _).mpr hd⟩
  have heq : R.action (R.reflection j) = R.action s := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    change (R.action (R.reflection j) (Multiplicative.ofAdd x.toAdd)).toAdd = _
    rw [R.reflection_action, M.coroot_eq_entryCoroot R he.lt.ne hp.2 hj hs, hj,
      M.action_eq_latticeAction R]
    exact (M.latticeAction_entryReflectionFamily T he.lt.ne hp.2 hs x.toAdd).symm
  have hinv := M.inversions_elementary hR he hj hs
  rw [← hinv]
  ext k
  rw [R.mem_inversions, R.mem_inversions]
  unfold RootData.actLattice
  rw [map_inv R.action, map_inv R.action, heq]

end SimilitudeModel

end Langlands.BaseChange.Unitary
