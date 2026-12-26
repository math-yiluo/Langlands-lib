import Langlands.Endoscopy.GenericIntertwining.ConjugateRealization
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison
import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # Normalized values of conjugate realizations of the same-Levi integrals

Let `x : Lift D E` be a Weyl lift with representative `x̃` in an open subgroup `K`. A family
`J_s` of same-Levi operators for representations `π_s` of `D.M` is carried to the family
`x.conjFamily J` for `x π_s`, `L(x̃) ∘ (J_s)_{Q'|Q} ∘ L(x̃)⁻¹` on the transported pairs and `0`
elsewhere. If `J` is meromorphic and realizes the same-Levi integrals, these properties
pass to its conjugate under the transport hypotheses on parabolics and quotient measures.
For unramified twists `π_s = π ⊗ q^{-⟨s, H(·)⟩}`, the theorem
`SameLeviFamily.conjugates_normalizedValue_of_realizesOn` compares this conjugate with
a second meromorphic family `J'` realizing the transported integrals on a finite set of
parabolics. Under the theorem's smoothness, compact picture and cofinality hypotheses,
matching normalizing factors give normalized values of `J'` compatible with those of `J`.

The section on parabolic decompositions provides the conjugates `x̃ Q x̃⁻¹` and `x̃⁻¹ Q₁ x̃`
(`Lift.push`, `Lift.pull`) and the invariance of the sets `parabolicsWithLevi std M` under
conjugation (`Lift.Transports.mem_parabolicsWithLevi_iff`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {D E : Parabolic G}

section Push

omit [LocallyCompactSpace G]

omit [NonarchimedeanGroup G] in
/-- `y ∈ E.M` if and only if `x̃⁻¹ y x̃ ∈ D.M`. -/
theorem Lift.mem_target_iff (x : Lift D E) (y : G) : y ∈ E.M ↔ x.rep⁻¹ * y * x.rep ∈ D.M := by
  rw [x.carries (x.rep⁻¹ * y * x.rep)]
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

/-- The conjugate `x̃ Q x̃⁻¹` of a parabolic decomposition with Levi factor `D.M`, a parabolic
decomposition with Levi factor `E.M`. -/
def Lift.push (x : Lift D E) (Q : LeviParabolic D.M) : LeviParabolic E.M where
  P := conjugateSubgroup x.rep Q.P
  N := conjugateSubgroup x.rep Q.N
  split := Q.split.conjugateWithLevi x.rep x.mem_target_iff
  closed := isClosed_conjugateSubgroup x.rep Q.closed

/-- `x̃` carries `Q` onto `x̃ Q x̃⁻¹`. -/
theorem Lift.transports_push (x : Lift D E) (Q : LeviParabolic D.M) :
    x.Transports Q (x.push Q) where
  parabolic g := by
    change _ ↔ _ ∈ conjugateSubgroup x.rep Q.P
    rw [mem_conjugateSubgroup]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  radical g := by
    change _ ↔ _ ∈ conjugateSubgroup x.rep Q.N
    rw [mem_conjugateSubgroup]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- The conjugate `x̃⁻¹ Q₁ x̃` of a parabolic decomposition with Levi factor `E.M`, a parabolic
decomposition with Levi factor `D.M`. -/
def Lift.pull (x : Lift D E) (Q₁ : LeviParabolic E.M) : LeviParabolic D.M where
  P := conjugateSubgroup x.rep⁻¹ Q₁.P
  N := conjugateSubgroup x.rep⁻¹ Q₁.N
  split := Q₁.split.conjugateWithLevi x.rep⁻¹ x.levi_iff
  closed := isClosed_conjugateSubgroup x.rep⁻¹ Q₁.closed

/-- `x̃` carries `x̃⁻¹ Q₁ x̃` onto `Q₁`. -/
theorem Lift.transports_pull (x : Lift D E) (Q₁ : LeviParabolic E.M) :
    x.Transports (x.pull Q₁) Q₁ where
  parabolic g := by
    change g ∈ conjugateSubgroup x.rep⁻¹ Q₁.P ↔ _
    rw [mem_conjugateSubgroup, inv_inv]
  radical g := by
    change g ∈ conjugateSubgroup x.rep⁻¹ Q₁.N ↔ _
    rw [mem_conjugateSubgroup, inv_inv]

omit [NonarchimedeanGroup G] [TopologicalSpace G] in
/-- If `g L g⁻¹ = N` and `N'` is the conjugate `a N a⁻¹`, then `(a g) L (a g)⁻¹ = N'`. -/
theorem conjugateSubgroup_mul_eq {a g : G} {L N N' : Subgroup G}
    (hL : conjugateSubgroup g L = N) (hN : ∀ y, y ∈ N' ↔ a⁻¹ * y * a ∈ N) :
    conjugateSubgroup (a * g) L = N' := by
  ext y
  rw [mem_conjugateSubgroup, hN, ← hL, mem_conjugateSubgroup]
  have e : (a * g)⁻¹ * y * (a * g) = g⁻¹ * (a⁻¹ * y * a) * g := by group
  rw [e]

omit [NonarchimedeanGroup G] in
/-- Conjugation by a Weyl lift preserves the sets `P(M)` of parabolic decompositions conjugate to
standard ones. -/
theorem Lift.Transports.mem_parabolicsWithLevi_iff {ι : Type*} (std : ι → Parabolic G)
    {x : Lift D E} {Q : LeviParabolic D.M} {Q₁ : LeviParabolic E.M} (h : x.Transports Q Q₁) :
    Q ∈ parabolicsWithLevi std D.M ↔ Q₁ ∈ parabolicsWithLevi std E.M := by
  constructor
  · rintro ⟨i, g, hM, hP, hN⟩
    refine ⟨i, x.rep * g, conjugateSubgroup_mul_eq hM x.mem_target_iff,
      conjugateSubgroup_mul_eq hP fun y => ?_, conjugateSubgroup_mul_eq hN fun y => ?_⟩
    · rw [h.parabolic]
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    · rw [h.radical]
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · rintro ⟨i, g, hM, hP, hN⟩
    refine ⟨i, x.rep⁻¹ * g, conjugateSubgroup_mul_eq hM x.levi_iff,
      conjugateSubgroup_mul_eq hP fun y => ?_, conjugateSubgroup_mul_eq hN fun y => ?_⟩
    · rw [inv_inv]
      exact h.parabolic y
    · rw [inv_inv]
      exact h.radical y

end Push

section Family

variable {Λ : Type w}

/-- Left translation `L(x̃) f (g) = f (x̃⁻¹ g)` as an equivalence `I_Q(π) ≃ I_{Q₁}(x π)`. -/
def Lift.Transports.leftEquiv {x : Lift D E} {Q : LeviParabolic D.M} {Q₁ : LeviParabolic E.M}
    (h : x.Transports Q Q₁) (π : Representation ℂ D.M V) :
    (Q.toParabolic.ind π).Equiv (Q₁.toParabolic.ind (x.act π)) :=
  h.conjugator.left π

open Classical in
/-- The conjugate of a family of same-Levi operators by a Weyl lift `x`: on a pair `Q₁, Q₁'`
of parabolic decompositions with Levi factor `E.M` transported from `Q, Q'`, the operator
`L(x̃) ∘ (J_s)_{Q'|Q} ∘ L(x̃)⁻¹` for `x π_s`; `0` on the other pairs. -/
def Lift.conjFamily (x : Lift D E) {π : Λ → Representation ℂ D.M V}
    (J : ∀ s, SameLeviFamily D.M (π s)) (s : Λ) (Q₁ Q₁' : LeviParabolic E.M) :
    (Q₁.toParabolic.ind (x.act (π s))).IntertwiningMap (Q₁'.toParabolic.ind (x.act (π s))) :=
  if hc : (∃ Q, x.Transports Q Q₁) ∧ (∃ Q', x.Transports Q' Q₁') then
    (hc.2.choose_spec.leftEquiv (π s)).toIntertwiningMap.comp
      ((J s hc.1.choose hc.2.choose).comp
        (hc.1.choose_spec.leftEquiv (π s)).symm.toIntertwiningMap)
  else 0

/-- On transported pairs, `x.conjFamily J` is `L(x̃) ∘ J ∘ L(x̃)⁻¹`. -/
theorem Lift.conjFamily_apply (x : Lift D E) {π : Λ → Representation ℂ D.M V}
    (J : ∀ s, SameLeviFamily D.M (π s)) (s : Λ) {Q Q' : LeviParabolic D.M}
    {Q₁ Q₁' : LeviParabolic E.M} (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁')
    (v : Q₁.toParabolic.sections (x.act (π s))) :
    x.conjFamily J s Q₁ Q₁' v =
      h'.leftEquiv (π s) (J s Q Q' ((h.leftEquiv (π s)).symm v)) := by
  have hc : (∃ Q, x.Transports Q Q₁) ∧ (∃ Q', x.Transports Q' Q₁') := ⟨⟨Q, h⟩, ⟨Q', h'⟩⟩
  have aux : ∀ (A B : LeviParabolic D.M) (hA : x.Transports A Q₁) (hB : x.Transports B Q₁'),
      hB.conjugator.left (π s) (J s A B ((hA.conjugator.left (π s)).symm v)) =
        h'.leftEquiv (π s) (J s Q Q' ((h.leftEquiv (π s)).symm v)) := by
    intro A B hA hB
    obtain rfl := hA.inj h
    obtain rfl := hB.inj h'
    rfl
  rw [Lift.conjFamily]
  split
  · rename_i hc'
    rw [Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply,
      Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.coe_toIntertwiningMap]
    exact aux _ _ hc'.1.choose_spec hc'.2.choose_spec
  · exact absurd hc ‹_›

/-- `L(x̃) ∘ (J_s)_{Q'|Q} = (x.conjFamily J)_{Q₁'|Q₁} ∘ L(x̃)` whenever `x̃` carries `Q, Q'`
onto `Q₁, Q₁'`. -/
theorem Lift.left_comp_eq_conjFamily_comp (x : Lift D E) {π : Λ → Representation ℂ D.M V}
    (J : ∀ s, SameLeviFamily D.M (π s)) (s : Λ) {Q Q' : LeviParabolic D.M}
    {Q₁ Q₁' : LeviParabolic E.M} (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁') :
    (h'.left (π s) 1).comp (J s Q Q') = (x.conjFamily J s Q₁ Q₁').comp (h.left (π s) 1) := by
  have hl : ∀ {A : LeviParabolic D.M} {A₁ : LeviParabolic E.M} (hA : x.Transports A A₁),
      hA.left (π s) 1 = (hA.leftEquiv (π s)).toIntertwiningMap := fun _ => one_smul ℂ _
  rw [hl h, hl h']
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  simp only [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap]
  rw [x.conjFamily_apply J s h h', Representation.Equiv.symm_apply_apply]

variable [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]

set_option synthInstance.maxHeartbeats 80000 in
/-- The conjugate of a family meromorphic on `S` in the compact picture of `K` is meromorphic
on `S'`, if `x̃ ∈ K` and every element of `S'` is transported from one of `S`. -/
theorem SameLeviFamily.MeromorphicOn.conj {x : Lift D E} {K : Subgroup G} (hx : x.rep ∈ K)
    {S : Set (LeviParabolic D.M)} {S' : Set (LeviParabolic E.M)}
    (hpre : ∀ Q₁ ∈ S', ∃ Q ∈ S, x.Transports Q Q₁) {π : Λ → Representation ℂ D.M V}
    {J : ∀ s, SameLeviFamily D.M (π s)} (hJ : SameLeviFamily.MeromorphicOn K S π J) :
    SameLeviFamily.MeromorphicOn K S' (fun s => x.act (π s)) (x.conjFamily J) := by
  intro Q₁ hQ₁ Q₁' hQ₁'
  obtain ⟨Q, hQS, h⟩ := hpre Q₁ hQ₁
  obtain ⟨Q', hQ'S, h'⟩ := hpre Q₁' hQ₁'
  obtain ⟨Dn, hD, hD0, hJD⟩ := hJ Q hQS Q' hQ'S
  refine ⟨Dn, hD, hD0, fun f₁ hf₁ => ?_⟩
  obtain ⟨n, a, b, ha, hb, hev⟩ :=
    hJD (fun s => (h.leftEquiv (π s)).symm (f₁ s)) (h.flat_left_symm hx hf₁)
  refine ⟨n, a, fun i s => h'.leftEquiv (π s) (b i s), ha,
    fun i => h'.flat_left hx (hb i), fun s hs => ?_⟩
  have e := congrArg (h'.leftEquiv (π s)) (hev s hs)
  rw [map_smul, map_sum] at e
  rw [x.conjFamily_apply J s h h']
  simpa only [map_smul] using e

omit [NormedSpace ℂ Λ] in
/-- The conjugate of a family that realizes the same-Levi integrals for `μ` on `S` realizes
them for `μ₁` on `S'`, if `x` carries `S` onto `S'` and conjugation by `x̃` carries each
`μ Q Q'` to `μ₁ Q₁ Q₁'`. -/
theorem SameLeviFamily.RealizesOn.conj {x : Lift D E}
    {S : Set (LeviParabolic D.M)} {S' : Set (LeviParabolic E.M)}
    (hpre : ∀ Q₁ ∈ S', ∃ Q ∈ S, x.Transports Q Q₁) {π : Λ → Representation ℂ D.M V}
    [mD : ∀ Q Q' : LeviParabolic D.M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    [bD : ∀ Q Q' : LeviParabolic D.M, BorelSpace (WeylQuotient Q.N Q'.N 1)]
    [mE : ∀ Q Q' : LeviParabolic E.M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    [bE : ∀ Q Q' : LeviParabolic E.M, BorelSpace (WeylQuotient Q.N Q'.N 1)]
    {μ : ∀ Q Q' : LeviParabolic D.M, Measure (WeylQuotient Q.N Q'.N 1)}
    {μ₁ : ∀ Q Q' : LeviParabolic E.M, Measure (WeylQuotient Q.N Q'.N 1)}
    (hμ : ∀ Q ∈ S, ∀ Q' ∈ S, ∀ (Q₁ Q₁' : LeviParabolic E.M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' →
      ∀ (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient Q₁.N Q₁'.N 1 → ℝ≥0∞),
        (∀ (y : Q'.N) (y' : Q₁'.N), (y' : G) = x.rep * y * x.rep⁻¹ →
          Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) →
        ∫⁻ z, Φ z ∂(μ Q Q') = ∫⁻ z, Φ' z ∂(μ₁ Q₁ Q₁'))
    {J : ∀ s, SameLeviFamily D.M (π s)} (hJ : SameLeviFamily.RealizesOn S π μ J) :
    SameLeviFamily.RealizesOn S' (fun s => x.act (π s)) μ₁ (x.conjFamily J) := by
  intro Q₁ hQ₁ Q₁' hQ₁'
  obtain ⟨Q, hQS, h⟩ := hpre Q₁ hQ₁
  obtain ⟨Q', hQ'S, h'⟩ := hpre Q₁' hQ₁'
  obtain ⟨C, hC, hCne, hR⟩ := hJ Q hQS Q' hQ'S
  exact ⟨C, hC, hCne, fun s hs => LeviParabolic.Realizes.conj h h'
    (hμ Q hQS Q' hQ'S Q₁ Q₁' h h') (hR s hs) (x.left_comp_eq_conjFamily_comp J s h h')⟩

end Family

section Comparison

variable {n : ℕ}

/-- **Normalized values of conjugate realizations.** Let `x : Lift D E` with `x̃` in an open
subgroup `K`, carrying `S` onto a finite set `S'`, with `G = Q.P K` and `H` trivial on the
Levi components of `Q.P ∩ K` for `Q ∈ S`, `x π` smooth and compact open subgroups cofinal in
`E.M`, and let conjugation by `x̃` carry the measures `μ` on `S` to the measures `μ₁` on `S'`.
If `J_s` (for `π_s`) and `J'_s` (for `x π_s`) are meromorphic in the compact picture of `K`
and realize the same-Levi integrals for `μ` on `S` and for `μ₁` on `S'`, and the normalizing
factors satisfy `r_s(Q, Q') = r'_s(Q₁, Q₁')` on transported pairs, then the normalized values
at every `s₀` are compatible with conjugation by `x`. -/
theorem SameLeviFamily.conjugates_normalizedValue_of_realizesOn {x : Lift D E} {K : Subgroup G}
    {S : Set (LeviParabolic D.M)} {S' : Set (LeviParabolic E.M)} (hS' : S'.Finite)
    {π : Representation ℂ D.M V} {H : D.M →* _root_.Multiplicative (Fin n → ℤ)} {q : ℝ}
    (hx : x.rep ∈ K) (hKo : IsOpen (K : Set G))
    (hG : ∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hH : ∀ Q ∈ S, ∀ p : Q.P, (p : G) ∈ K → H (Q.toParabolic.split.projection p) = 1)
    (hπ : IsSmooth (x.act π))
    (hcofinal : ∀ L : OpenSubgroup E.M, ∃ L' : OpenSubgroup E.M,
      IsCompact (L' : Set E.M) ∧ L' ≤ L)
    (hS : ∀ (Q : LeviParabolic D.M) (Q₁ : LeviParabolic E.M), x.Transports Q Q₁ →
      (Q ∈ S ↔ Q₁ ∈ S'))
    (hto : ∀ Q ∈ S, ∃ Q₁ : LeviParabolic E.M, x.Transports Q Q₁)
    (hfrom : ∀ Q₁ ∈ S', ∃ Q : LeviParabolic D.M, x.Transports Q Q₁)
    [mD : ∀ Q Q' : LeviParabolic D.M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    [bD : ∀ Q Q' : LeviParabolic D.M, BorelSpace (WeylQuotient Q.N Q'.N 1)]
    [mE : ∀ Q Q' : LeviParabolic E.M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    [bE : ∀ Q Q' : LeviParabolic E.M, BorelSpace (WeylQuotient Q.N Q'.N 1)]
    {μ : ∀ Q Q' : LeviParabolic D.M, Measure (WeylQuotient Q.N Q'.N 1)}
    {μ₁ : ∀ Q Q' : LeviParabolic E.M, Measure (WeylQuotient Q.N Q'.N 1)}
    (hμ : ∀ Q ∈ S, ∀ Q' ∈ S, ∀ (Q₁ Q₁' : LeviParabolic E.M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' →
      ∀ (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient Q₁.N Q₁'.N 1 → ℝ≥0∞),
        (∀ (y : Q'.N) (y' : Q₁'.N), (y' : G) = x.rep * y * x.rep⁻¹ →
          Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) →
        ∫⁻ z, Φ z ∂(μ Q Q') = ∫⁻ z, Φ' z ∂(μ₁ Q₁ Q₁'))
    {J : ∀ s, SameLeviFamily D.M (unramifiedTwist π H q s)}
    {J' : ∀ s, SameLeviFamily E.M (x.act (unramifiedTwist π H q s))}
    (hm : SameLeviFamily.MeromorphicOn K S (unramifiedTwist π H q) J)
    (hr : SameLeviFamily.RealizesOn S (unramifiedTwist π H q) μ J)
    (hm' : SameLeviFamily.MeromorphicOn K S' (fun s => x.act (unramifiedTwist π H q s)) J')
    (hr' : SameLeviFamily.RealizesOn S' (fun s => x.act (unramifiedTwist π H q s)) μ₁ J')
    (r : (Fin n → ℂ) → LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (r' : (Fin n → ℂ) → LeviParabolic E.M → LeviParabolic E.M → ℂ)
    (hrr : ∀ s, ∀ Q ∈ S, ∀ Q' ∈ S, ∀ (Q₁ Q₁' : LeviParabolic E.M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' → r s Q Q' = r' s Q₁ Q₁')
    (s₀ : Fin n → ℂ) :
    SameLeviFamily.Conjugates x
      (SameLeviFamily.normalizedValue K S (unramifiedTwist π H q) J r s₀)
      (SameLeviFamily.normalizedValue K S' (fun s => x.act (unramifiedTwist π H q s)) J'
        r' s₀) := by
  have hpre : ∀ Q₁ ∈ S', ∃ Q ∈ S, x.Transports Q Q₁ := fun Q₁ hQ₁ => by
    obtain ⟨Q, h⟩ := hfrom Q₁ hQ₁
    exact ⟨Q, (hS Q Q₁ h).mpr hQ₁, h⟩
  have hG' : ∀ Q₁ ∈ S', ∀ g : G, ∃ p ∈ Q₁.P, ∃ k ∈ K, g = p * k := by
    intro Q₁ hQ₁ g
    obtain ⟨Q, hQS, h⟩ := hpre Q₁ hQ₁
    obtain ⟨p, hp, k, hk, hpk⟩ := hG Q hQS (x.rep⁻¹ * g * x.rep)
    refine ⟨x.rep * p * x.rep⁻¹, (h.parabolic p).mp hp, x.rep * k * x.rep⁻¹,
      K.mul_mem (K.mul_mem hx hk) (K.inv_mem hx), ?_⟩
    calc g = x.rep * (x.rep⁻¹ * g * x.rep) * x.rep⁻¹ := by group
      _ = _ := by rw [hpk]; group
  have hH' : ∀ Q₁ ∈ S', ∀ p : Q₁.P, (p : G) ∈ K →
      (H.comp x.levi.symm.toMonoidHom) (Q₁.toParabolic.split.projection p) = 1 := by
    intro Q₁ hQ₁ p hp
    obtain ⟨Q, hQS, h⟩ := hpre Q₁ hQ₁
    have hp₀ : x.rep⁻¹ * (p : G) * x.rep ∈ Q.P := by
      rw [h.parabolic]
      simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using p.2
    have key := projection_transport Q₁.split Q.split (Continuous.innerConjugationEquiv x.rep)
      h.parabolic x.carries h.radical ⟨_, hp₀⟩
    have hpp : subgroupEquiv (Continuous.innerConjugationEquiv x.rep) h.parabolic ⟨_, hp₀⟩ =
        p := by
      apply Subtype.ext
      change x.rep * (x.rep⁻¹ * (p : G) * x.rep) * x.rep⁻¹ = p
      group
    rw [hpp] at key
    rw [MonoidHom.comp_apply, ← key]
    change H (x.levi.symm (x.levi _)) = 1
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact hH Q hQS _ (K.mul_mem (K.mul_mem (K.inv_mem hx) hp) hx)
  have hflat : ∀ Q ∈ S, Q.HasFlatExtensions K (unramifiedTwist π H q) :=
    fun Q hQ => unramifiedFlat Q K π H q hKo (hG Q hQ) (hH Q hQ)
  have hconj := normalizedValueConjugation x K S S' (unramifiedTwist π H q) J (x.conjFamily J)
    r r' s₀ hx hG hflat hS hto hfrom
    (fun s _ _ _ _ _ _ h h' => x.left_comp_eq_conjFamily_comp J s h h') hrr
  have heq : SameLeviFamily.normalizedValue K S' (fun s => x.act (unramifiedTwist π H q s))
      (x.conjFamily J) r' s₀ =
      SameLeviFamily.normalizedValue K S' (fun s => x.act (unramifiedTwist π H q s)) J' r' s₀ :=
    SameLeviFamily.normalizedValue_eq_of_realizesOn (π := x.act π)
      (H := H.comp x.levi.symm.toMonoidHom) (q := q) hS' hKo hG' hH' hπ hcofinal μ₁
      (hm.conj hx hpre) (hr.conj hpre hμ) hm' hr' r' s₀
  rw [← heq]
  exact hconj

end Comparison

end Langlands.Endoscopy.GenericIntertwining
