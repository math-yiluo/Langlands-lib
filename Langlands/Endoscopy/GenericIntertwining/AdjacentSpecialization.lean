import Langlands.Endoscopy.GenericIntertwining.GalleryRestriction
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueProof

/-! # Joint normalized existence from adjacent entries -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining

/-- A set is large if it contains an open set dense in a neighborhood of the point. -/
def regularFilter {X : Type*} [TopologicalSpace X] (t : X) : Filter X where
  sets := {A | ∃ O : Set X, IsOpen O ∧ closure O ∈ 𝓝 t ∧ O ⊆ A}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, Set.Subset.rfl⟩
  sets_of_superset := by
    rintro _ _ ⟨O, ho, hu, ha⟩ h
    exact ⟨O, ho, hu, ha.trans h⟩
  inter_sets := by
    rintro _ _ ⟨O, ho, hu, ha⟩ ⟨V, hv, hw, hb⟩
    refine ⟨O ∩ V, ho.inter hv, ?_, Set.inter_subset_inter ha hb⟩
    filter_upwards [eventually_eventually_nhds.mpr hu, eventually_eventually_nhds.mpr hw]
      with x hx hy
    exact mem_closure_inter_of_subset_closure hx hy ho Set.Subset.rfl Set.Subset.rfl

theorem regularFilter.of_dense {X : Type*} [TopologicalSpace X] {t : X} {O : Set X}
    (ho : IsOpen O) (hd : Dense O) : ∀ᶠ x in regularFilter t, x ∈ O :=
  ⟨O, ho, by rw [hd.closure_eq]; exact univ_mem, Set.Subset.rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q R : LeviParabolic M} {S : Set (LeviParabolic M)}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {t : Λ}

namespace LeviParabolic

/-- An actual holomorphic representative of a single entry with generically
prescribed values near the center. -/
def RegularEntry (P Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (t : Λ) (A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))) : Prop :=
  ∃ B : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s)),
    (∀ᶠ s in regularFilter t, B s = A s) ∧
    ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (h : Fin n → ∀ s, Q.toParabolic.sections (π s)),
        (∀ i, AnalyticAt ℂ (a i) t) ∧ (∀ i, Q.Flat K π (h i)) ∧
        ∀ᶠ s in 𝓝 t, B s (f s) = ∑ i, a i s • h i s

namespace RegularEntry
variable {A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    {B : ∀ s, (Q.toParabolic.ind (π s)).IntertwiningMap (R.toParabolic.ind (π s))}

theorem congr {A' : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    (h : P.RegularEntry Q K π t A) (he : ∀ᶠ s in regularFilter t, ∀ f, A s f = A' s f) :
    P.RegularEntry Q K π t A' := by
  obtain ⟨T, hT, ht⟩ := h
  refine ⟨T, ?_, ht⟩
  filter_upwards [hT, he] with s hs he'
  exact hs.trans (Representation.IntertwiningMap.ext (LinearMap.ext he'))

theorem identity (P : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V) (t : Λ) :
    P.RegularEntry P K π t (fun s => Representation.IntertwiningMap.id (P.toParabolic.ind (π s))) := by
  refine ⟨fun s => Representation.IntertwiningMap.id (P.toParabolic.ind (π s)),
    Eventually.of_forall fun _ => rfl, ?_⟩
  intro f hf
  refine ⟨1, fun _ _ => 1, fun _ => f, fun _ => analyticAt_const, fun _ => hf, ?_⟩
  simp

theorem comp (hB : Q.RegularEntry R K π t B) (hA : P.RegularEntry Q K π t A) :
    P.RegularEntry R K π t (fun s => (B s).comp (A s)) := by
  obtain ⟨X, hx, h₁⟩ := hA
  obtain ⟨Y, hy, h₂⟩ := hB
  refine ⟨fun s => (Y s).comp (X s), ?_, ?_⟩
  · filter_upwards [hx, hy] with s hs ht
    rw [hs, ht]
  intro f hf
  obtain ⟨n, a, g, ha, hg, hX⟩ := h₁ f hf
  choose m b v hb hv hY using fun i => h₂ (g i) (hg i)
  let I := Σ i : Fin n, Fin (m i)
  let u : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let c (j : I) (z : Λ) := a j.1 z * b j.1 j.2 z
  let w (j : I) := v j.1 j.2
  refine ⟨_, fun i => c (u i), fun i => w (u i),
    fun i => (ha _).mul (hb _ _), fun i => hv _ _, ?_⟩
  filter_upwards [hX, eventually_all.mpr hY] with s hs ht
  change Y s (X s (f s)) = ∑ i, c (u i) s • w (u i) s
  rw [u.sum_comp (fun j => c j s • w j s), Fintype.sum_sigma, hs, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ht i, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

end RegularEntry
end LeviParabolic

namespace SameLeviFamily
variable {J : ∀ s, SameLeviFamily M (π s)} {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
    {d : LeviParabolic M → LeviParabolic M → ℕ}

/-- Existence on a finite chamber set is equivalent to separate regularity.
A finite intersection gives a common open set for the quotient formulas. -/
theorem exists_iff_regularEntries (hS : S.Finite) :
    (∃ B, IsNormalizedValue K S π J r t B) ↔ ∀ P ∈ S, ∀ Q ∈ S,
      P.RegularEntry Q K π t (fun s => (J s).normalize (r s) P Q) := by
  constructor
  · rintro ⟨_, T, ht, _, U, hu, O, ho, _, hd, he⟩ P hp Q hq
    exact ⟨fun s => T s P Q, ⟨O, ho, mem_of_superset hu hd, fun s hs => he s hs P hp Q hq⟩,
      ht P hp Q hq⟩
  intro h
  choose A ha he using h
  let T (s : Λ) : SameLeviFamily M (π s) := fun P Q =>
    if hp : P ∈ S then if hq : Q ∈ S then A P hp Q hq s else 0 else 0
  have hT : ∀ᶠ s in regularFilter t, ∀ P ∈ S, ∀ Q ∈ S, T s P Q = (r s P Q)⁻¹ • J s P Q := by
    refine (eventually_all_finite hS).mpr fun P hp => (eventually_all_finite hS).mpr fun Q hq => ?_
    simpa only [T, dite_eq_left hp, dite_eq_left hq, normalize] using ha P hp Q hq
  obtain ⟨O, hO, hu, ho⟩ := hT
  refine ⟨T t, T, ?_, fun _ _ _ _ => rfl, closure O, hu, O, hO, subset_closure, Set.Subset.rfl, ho⟩
  intro P hp Q hq f hf
  simpa only [T, dite_eq_left hp, dite_eq_left hq] using he P hp Q hq f hf

/-- A single length-decreasing neighbour suffices at each step. -/
theorem regularEntries_of_adjacent (hd : ChamberDistance S d)
    (h₀ : ∀ P ∈ S, ∀ᶠ s in regularFilter t, ∀ f, J s P P f = f)
    (hm : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q = 1 → d P R = d Q R + 1 →
      ∀ᶠ s in regularFilter t, ∀ f, J s P R f = J s Q R (J s P Q f))
    (hr₀ : ∀ P ∈ S, ∀ s, r s P P = 1)
    (hr : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q = 1 → d P R = d Q R + 1 →
      ∀ s, r s P R = r s Q R * r s P Q)
    (ha : ∀ P ∈ S, ∀ Q ∈ S, d P Q = 1 → P.RegularEntry Q K π t
      (fun s => (J s).normalize (r s) P Q)) :
    ∀ P ∈ S, ∀ R ∈ S, P.RegularEntry R K π t (fun s => (J s).normalize (r s) P R) := by
  intro P hp R hr'
  induction n : d P R generalizing P with
  | zero =>
    obtain rfl := hd.eq_of_eq_zero P hp R hr' n
    apply (LeviParabolic.RegularEntry.identity P K π t).congr
    filter_upwards [h₀ P hp] with s hs
    intro f
    rw [normalize, hr₀ P hp, inv_one, one_smul, hs]
    rfl
  | succ k ih =>
    obtain ⟨Q, hq, h₁, h₂⟩ := hd.exists_adjacent P hp R hr' k n
    have e : d P R = d Q R + 1 := by rw [n, h₂]
    apply ((ih Q hq h₂).comp (ha P hp Q hq h₁)).congr
    filter_upwards [hm P hp Q hq R hr' h₁ e] with s hs
    intro f
    change (r s Q R)⁻¹ • J s Q R ((r s P Q)⁻¹ • J s P Q f) = (r s P R)⁻¹ • J s P R f
    rw [map_smul, smul_smul, hr P hp Q hq R hr' h₁ e, mul_inv, hs]

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
