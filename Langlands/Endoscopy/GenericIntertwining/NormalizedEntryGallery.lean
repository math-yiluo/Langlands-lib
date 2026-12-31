import Langlands.Endoscopy.GenericIntertwining.RegularNormalizedEntry
import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

/-! # Holomorphic normalized entries along a gallery -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M K : Subgroup G}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
  {π : Λ → Representation ℂ M V} {P Q R : LeviParabolic M} {s₀ : Λ}

/-- Composition preserves finite holomorphic expansions on flat families. -/
theorem LeviParabolic.HolomorphicEntryAt.comp
    {A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    {B : ∀ s, (Q.toParabolic.ind (π s)).IntertwiningMap (R.toParabolic.ind (π s))}
    (hB : Q.HolomorphicEntryAt R K π B s₀) (hA : P.HolomorphicEntryAt Q K π A s₀) :
    P.HolomorphicEntryAt R K π (fun s => (B s).comp (A s)) s₀ := by
  intro f hf
  obtain ⟨n, a, g, ha, hg, eA⟩ := hA f hf
  choose m b v hb hv eB using fun i => hB (g i) (hg i)
  let I := Σ i : Fin n, Fin (m i)
  let u : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let c (j : I) (s : Λ) := a j.1 s * b j.1 j.2 s
  let w (j : I) := v j.1 j.2
  refine ⟨_, fun i => c (u i), fun i => w (u i),
    fun _ => (ha _).mul (hb _ _), fun _ => hv _ _, ?_⟩
  filter_upwards [eA, eventually_all.mpr eB] with s hs ht
  change B s (A s (f s)) = ∑ i, c (u i) s • w (u i) s
  rw [u.sum_comp (fun j => c j s • w j s), Fintype.sum_sigma, hs, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ht i, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

namespace SameLeviFamily

variable {J : ∀ s, SameLeviFamily M (π s)} {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
  {S : Set (LeviParabolic M)} {d : LeviParabolic M → LeviParabolic M → ℕ}

/-- One normalized entry has a holomorphic representative agreeing with the
quotient on an open set dense in a neighborhood of the parameter. -/
def HasNormalizedEntryAt (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (J : ∀ s, SameLeviFamily M (π s)) (r : Λ → LeviParabolic M → LeviParabolic M → ℂ)
    (P Q : LeviParabolic M) (s₀ : Λ) : Prop :=
  ∃ T : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s)),
    P.HolomorphicEntryAt Q K π T s₀ ∧
    ∃ O : Set Λ, IsOpen O ∧ closure O ∈ 𝓝 s₀ ∧ ∀ s ∈ O, T s = (r s P Q)⁻¹ • J s P Q

theorem IsNormalizedValue.entry {A : SameLeviFamily M (π s₀)}
    (h : IsNormalizedValue K S π J r s₀ A) (hP : P ∈ S) (hQ : Q ∈ S) :
    HasNormalizedEntryAt K π J r P Q s₀ := by
  obtain ⟨T, ht, -, U, hU, O, ho, -, hc, he⟩ := h
  exact ⟨fun s => T s P Q, ht P hP Q hQ, O, ho, mem_of_superset hU hc,
    fun s hs => he s hs P hP Q hQ⟩

theorem RegularQuotientAt.entry (h : RegularQuotientAt K π J r P Q s₀) :
    HasNormalizedEntryAt K π J r P Q s₀ :=
  ⟨_, h.1.smul (h.2.1.inv h.2.2), Set.univ, isOpen_univ, by simp, fun _ _ => rfl⟩

omit [NormedSpace ℂ Λ] in
private theorem closure_inter_mem {A B : Set Λ} (ha : IsOpen A)
    (hA : closure A ∈ 𝓝 s₀) (hB : closure B ∈ 𝓝 s₀) : closure (A ∩ B) ∈ 𝓝 s₀ := by
  filter_upwards [eventually_eventually_nhds.mpr hA, eventually_eventually_nhds.mpr hB]
    with s hs ht
  exact mem_closure_inter_of_subset_closure hs ht ha Set.Subset.rfl Set.Subset.rfl

/-- The scalar product identity suffices even at zeros, since inversion in
`ℂ` is multiplicative everywhere. -/
theorem HasNormalizedEntryAt.comp (hB : HasNormalizedEntryAt K π J r Q R s₀)
    (hA : HasNormalizedEntryAt K π J r P Q s₀)
    (hJ : ∃ U : Set Λ, IsOpen U ∧ closure U ∈ 𝓝 s₀ ∧
      ∀ s ∈ U, ∀ f, J s P R f = J s Q R (J s P Q f))
    (hr : ∀ s, r s P R = r s Q R * r s P Q) :
    HasNormalizedEntryAt K π J r P R s₀ := by
  obtain ⟨A, ha, U, hu, hU, ea⟩ := hA
  obtain ⟨B, hb, W, hw, hW, eb⟩ := hB
  obtain ⟨D, hd, hD, e⟩ := hJ
  refine ⟨_, hb.comp ha, U ∩ W ∩ D, (hu.inter hw).inter hd,
    closure_inter_mem (hu.inter hw) (closure_inter_mem hu hU hW) hD, ?_⟩
  rintro s ⟨⟨hs, ht⟩, hz⟩
  rw [ea s hs, eb s ht, hr]
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  change (r s Q R)⁻¹ • J s Q R ((r s P Q)⁻¹ • J s P Q f) =
    (r s Q R * r s P Q)⁻¹ • J s P R f
  rw [map_smul, e s hz, smul_smul, mul_inv]

theorem HasNormalizedEntryAt.diagonal
    (hJ : ∃ U : Set Λ, IsOpen U ∧ Dense U ∧ ∀ s ∈ U, ∀ f, J s P P f = f)
    (hr : ∀ s, r s P P = 1) :
    HasNormalizedEntryAt K π J r P P s₀ := by
  obtain ⟨U, ho, hd, he⟩ := hJ
  refine ⟨fun s => Representation.IntertwiningMap.id (P.toParabolic.ind (π s)),
    ?_, U, ho, by rw [hd.closure_eq]; exact univ_mem, ?_⟩
  · intro f hf
    refine ⟨1, fun _ _ => 1, fun _ => f, fun _ => analyticAt_const, fun _ => hf,
      Eventually.of_forall fun s => ?_⟩
    simp
  · intro s hs
    rw [hr, inv_one, one_smul]
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun f => (he s hs f).symm)

omit [NormedSpace ℂ Λ] in
private theorem common_open {α : Type*} {D : Set α} (hD : D.Finite) (p : α → Λ → Prop)
    (h : ∀ i ∈ D, ∃ O : Set Λ, IsOpen O ∧ closure O ∈ 𝓝 s₀ ∧ ∀ s ∈ O, p i s) :
    ∃ O : Set Λ, IsOpen O ∧ closure O ∈ 𝓝 s₀ ∧ ∀ s ∈ O, ∀ i ∈ D, p i s := by
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨Set.univ, isOpen_univ, by simp, by simp⟩
  | @insert i D _ _ ih =>
    obtain ⟨O, ho, hc, he⟩ := h i (Set.mem_insert _ _)
    obtain ⟨U, hu, hd, hf⟩ := ih fun j hj => h j (Set.mem_insert_of_mem _ hj)
    refine ⟨O ∩ U, ho.inter hu, closure_inter_mem ho hc hd, ?_⟩
    rintro s ⟨hs, ht⟩ j (rfl | hj)
    · exact he s hs
    · exact hf s ht j hj

/-- On a finite chamber set, simultaneous normalized values exist precisely
when each entry extends. The open sets and representatives may vary by pair. -/
theorem isNormalizedValue_iff_entries (hS : S.Finite) :
    IsNormalizedValue K S π J r s₀ (normalizedValue K S π J r s₀) ↔
    ∀ P ∈ S, ∀ Q ∈ S, HasNormalizedEntryAt K π J r P Q s₀ := by
  classical
  refine ⟨fun h _ hp _ hq => h.entry hp hq, ?_⟩
  intro h
  let T : ∀ s, SameLeviFamily M (π s) := fun s P Q =>
    if hp : P ∈ S then if hq : Q ∈ S then (h P hp Q hq).choose s else 0 else 0
  have e (P) (hp : P ∈ S) (Q) (hq : Q ∈ S) :
      (fun s => T s P Q) = (h P hp Q hq).choose := by
    funext s
    simp only [T, dite_eq_left hp, dite_eq_left hq]
  have ht : HolomorphicAt K S π T s₀ := by
    intro P hp Q hq
    change P.HolomorphicEntryAt Q K π (fun s => T s P Q) s₀
    rw [e P hp Q hq]
    exact (h P hp Q hq).choose_spec.1
  obtain ⟨O, ho, hc, he⟩ := common_open (s₀ := s₀) (hS.prod hS)
    (fun a s => T s a.1 a.2 = (r s a.1 a.2)⁻¹ • J s a.1 a.2) (by
      rintro ⟨P, Q⟩ ⟨hp, hq⟩
      obtain ⟨U, hu, hd, hf⟩ := (h P hp Q hq).choose_spec.2
      exact ⟨U, hu, hd, fun s hs => (congrFun (e P hp Q hq) s).trans (hf s hs)⟩)
  have hex : ∃ A, IsNormalizedValue K S π J r s₀ A :=
    ⟨T s₀, T, ht, fun _ _ _ _ => rfl, closure O, hc, O, ho, subset_closure,
      Set.Subset.rfl, fun s hs P hp Q hq => he s hs (P, Q) ⟨hp, hq⟩⟩
  rw [normalizedValue, dite_eq_left hex]
  obtain ⟨B, hb, hv, hB⟩ := hex.choose_spec
  refine ⟨B, hb, ?_, hB⟩
  intro P hp Q hq
  rw [hv P hp Q hq, extendByZero, ite_eq_left ⟨hp, hq⟩]

/-- Extend across an arbitrary gallery using splitting only at its first wall.
The additive products may hold on different dense open sets for each triple. -/
theorem isNormalizedValue_of_adjacent (hS : S.Finite) (hd : ChamberDistance S d)
    (hdiag : ∀ P ∈ S, HasNormalizedEntryAt K π J r P P s₀)
    (hadj : ∀ P ∈ S, ∀ Q ∈ S, d P Q = 1 → HasNormalizedEntryAt K π J r P Q s₀)
    (hJ : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q = 1 → d P R = d P Q + d Q R →
      ∃ U : Set Λ, IsOpen U ∧ Dense U ∧ ∀ s ∈ U, ∀ f, J s P R f = J s Q R (J s P Q f))
    (hr : ∀ s, ScalarAdditiveOn S d (r s)) :
    IsNormalizedValue K S π J r s₀ (normalizedValue K S π J r s₀) := by
  apply (isNormalizedValue_iff_entries hS).mpr
  intro P hp R hR
  generalize he : d P R = n
  induction n generalizing P with
  | zero =>
    obtain rfl := hd.eq_of_eq_zero P hp R hR he
    exact hdiag P hp
  | succ n ih =>
    obtain ⟨Q, hq, hPQ, hQR⟩ := hd.exists_adjacent P hp R hR n he
    have ha : d P R = d P Q + d Q R := by omega
    obtain ⟨U, ho, hu, e⟩ := hJ P hp Q hq R hR hPQ ha
    exact (ih Q hq hQR).comp (hadj P hp Q hq hPQ)
      ⟨U, ho, by rw [hu.closure_eq]; exact univ_mem, e⟩ (fun s => hr s P hp Q hq R hR ha)

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
