import Langlands.Stabilization.Ordinary.Local.ApproximationCharacters
import Mathlib.Tactic.Choose

/-! # Descent and extension of the restricted product characters -/

open scoped RestrictedProduct Topology
open Filter

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

section Product

variable {X Y : Type*} [CommGroup X] [CommGroup Y] [TopologicalSpace X]
  [TopologicalSpace Y] [IsTopologicalGroup X]

private theorem descendCharacter (D : Subgroup (X × Y)) (B : Subgroup Y)
    (φ : (X × Y) →ₜ* ℂˣ) (hD : ∀ d ∈ D, φ d = 1) (hB : ∀ y ∈ B, φ (1, y) = 1) :
    let S := (D ⊓ B.comap (MonoidHom.snd X Y)).map (MonoidHom.fst X Y)
    ∃! χ : (X ⧸ S.topologicalClosure) →ₜ* ℂˣ,
      ∀ x, χ (QuotientGroup.mk' S.topologicalClosure x) = φ (x, 1) := by
  intro S
  let f := φ.toMonoidHom.comp (MonoidHom.inl X Y)
  have hc : Continuous f := φ.continuous.comp (continuous_id.prodMk continuous_const)
  have h : S ≤ f.ker := by
    rintro _ ⟨⟨x, y⟩, ⟨hd, hb⟩, rfl⟩
    change φ (x, 1) = 1
    calc
      _ = φ (x, 1) * φ (1, y) := by rw [hB y hb, mul_one]
      _ = φ (x, y) := by rw [← map_mul]; simp
      _ = 1 := hD _ hd
  have h' : S.topologicalClosure ≤ f.ker :=
    S.topologicalClosure_minimal h (isClosed_eq hc continuous_const)
  let χ := QuotientGroup.lift S.topologicalClosure f h'
  have hχ : Continuous χ :=
    (QuotientGroup.isQuotientMap_mk S.topologicalClosure).continuous_iff.mpr hc
  refine ⟨⟨χ, hχ⟩, fun _ => rfl, ?_⟩
  intro ψ hψ
  apply DFunLike.ext
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective S.topologicalClosure a
  exact hψ x

private theorem extendCharacter [IsTopologicalGroup Y] (D : Subgroup (X × Y)) (B : Subgroup Y)
    (ho : IsOpen (B : Set Y)) (hd : ∀ y : Y, ∃ d ∈ D, y / d.2 ∈ B)
    (f : X →* ℂˣ) (hc : Continuous f) (h : ∀ d ∈ D, d.2 ∈ B → f d.1 = 1) :
    ∃! φ : (X × Y) →ₜ* ℂˣ, ((∀ d ∈ D, φ d = 1) ∧ (∀ y ∈ B, φ (1, y) = 1)) ∧
      ∀ x, f x = φ (x, 1) := by
  choose d hD hB using hd
  let F (p : X × Y) := f (p.1 / (d p.2).1)
  have he (p : X × Y) (a : X × Y) (ha : a ∈ D) (hb : p.2 / a.2 ∈ B) :
      F p = f (p.1 / a.1) := by
    have hm : (a / d p.2).2 ∈ B := by
      change a.2 / (d p.2).2 ∈ B
      simpa only [div_div_div_cancel_left] using B.div_mem (hB p.2) hb
    have ht := h _ (D.div_mem ha (hD p.2)) hm
    change f (a.1 / (d p.2).1) = 1 at ht
    rw [map_div, div_eq_one] at ht
    unfold F
    rw [map_div, map_div, ht]
  let ψ : (X × Y) →* ℂˣ := MonoidHom.mk' F (by
    intro p r
    have hm : (p * r).2 / (d p.2 * d r.2).2 ∈ B := by
      rw [Prod.snd_mul, Prod.snd_mul, ← div_mul_div_comm]
      exact B.mul_mem (hB p.2) (hB r.2)
    rw [he _ _ (D.mul_mem (hD p.2) (hD r.2)) hm, Prod.fst_mul, Prod.fst_mul,
      ← div_mul_div_comm, map_mul])
  have hψ (p : X × Y) (hp : p.2 ∈ B) : ψ p = f p.1 := by
    change F p = _
    rw [he p 1 D.one_mem (by simpa using hp)]
    simp
  have hcont : Continuous ψ := by
    apply continuous_of_continuousAt_one
    have hnb : {p : X × Y | p.2 ∈ B} ∈ 𝓝 (1 : X × Y) :=
      (ho.preimage continuous_snd).mem_nhds B.one_mem
    exact (hc.comp continuous_fst).continuousAt.congr
      (eventually_of_mem hnb fun p hp => (hψ p hp).symm)
  refine ⟨⟨ψ, hcont⟩, ⟨⟨?_, ?_⟩, fun x => (hψ (x, 1) B.one_mem).symm⟩, ?_⟩
  · intro a ha
    change F a = 1
    rw [he a a ha (by simp), div_self', map_one]
  · intro y hy
    change ψ (1, y) = 1
    rw [hψ _ hy, map_one]
  · rintro φ ⟨⟨hφ, hφ'⟩, hφx⟩
    apply DFunLike.ext
    intro p
    change φ p = f (p.1 / (d p.2).1)
    rw [hφx]
    have key : (p.1 / (d p.2).1, (1 : Y)) * (1, p.2 / (d p.2).2) * d p.2 = p := by
      ext <;> simp
    calc
      φ p = φ ((p.1 / (d p.2).1, 1) * (1, p.2 / (d p.2).2) * d p.2) :=
        congrArg φ key.symm
      _ = _ := by rw [map_mul, map_mul, hφ _ (hD _), hφ' _ (hB _), mul_one, mul_one]

end Product

private theorem boundedTrivial {X ι : Type*} [CommGroup X] [TopologicalSpace X]
    [DecidableEq ι] {G : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (W : Set ι)
    (φ : (X × (Πʳ i, [G i, K i])) →ₜ* ℂˣ)
    (hk : ∀ y : Πʳ i, [G i, K i], (∀ i, y i ∈ K i) → φ (1, y) = 1)
    (hs : ∀ i ∉ W, ∀ a : G i, φ (1, RestrictedProduct.mulSingle K i a) = 1)
    (y : Πʳ i, [G i, K i]) (hy : ∀ i ∈ W, y i ∈ K i) : φ (1, y) = 1 := by
  have aux (s : Finset ι) (z : Πʳ i, [G i, K i])
      (hz : ∀ i ∈ W, z i ∈ K i) (h : ∀ i ∉ s, z i ∈ K i) : φ (1, z) = 1 := by
    induction s using Finset.induction_on generalizing z with
    | empty => exact hk z fun i => h i (by simp)
    | @insert i s _ ih =>
      by_cases hi : i ∈ W
      · apply ih z hz
        intro j hj
        by_cases e : j = i
        · exact hz j (e.symm ▸ hi)
        · exact h j (by simp [hj, e])
      let t := RestrictedProduct.mulSingle K i (z i)
      have hdiv (j : ι) (e : j ≠ i) : (z / t) j = z j := by
        rw [RestrictedProduct.div_apply, RestrictedProduct.mulSingle_eq_of_ne _ _ e, div_one]
      have hz' : ∀ j ∈ W, (z / t) j ∈ K j := by
        intro j hj
        rw [hdiv j (fun e => hi (e ▸ hj))]
        exact hz j hj
      have h' : ∀ j ∉ s, (z / t) j ∈ K j := by
        intro j hj
        by_cases e : j = i
        · subst j
          rw [RestrictedProduct.div_apply, RestrictedProduct.mulSingle_eq_same, div_self']
          exact (K i).one_mem
        rw [hdiv j e]
        exact h j (by simp [hj, e])
      have e := ih _ hz' h'
      rw [show ((1 : X), z / t) = (1, z) / (1, t) by simp,
        map_div, show φ (1, t) = 1 from hs i hi _, div_one] at e
      exact e
  have fin : {i | y i ∉ K i}.Finite := y.property
  exact aux fin.toFinset y hy fun i hi => by simpa using hi

theorem approximationCharacters : ApproximationCharactersStatement.{u,v,w} := by
  intro X _ _ _ ι _ G _ _ _ K hK Y D W hd B S Q q admissible
  have : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hK⟩
  have mem (y : Y) : y ∈ B ↔ ∀ i ∈ W, y i ∈ K i := by
    unfold B
    rw [Subgroup.mem_iInf]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.property⟩
  have ho : IsOpen (B : Set Y) := by
    rw [show (B : Set Y) = {y : Y | ∀ i ∈ W, y i ∈ K i} from Set.ext mem]
    exact RestrictedProduct.isOpen_forall_imp_mem (p := fun i => i ∈ W) hK
  have hd' (y : Y) : ∃ d ∈ D, y / d.2 ∈ B := by
    obtain ⟨d, h, hy⟩ := hd y
    exact ⟨d, h, (mem _).mpr fun i _ => hy i⟩
  have adm (φ : (X × Y) →ₜ* ℂˣ) :
      admissible φ ↔ (∀ d ∈ D, φ d = 1) ∧ (∀ y ∈ B, φ (1, y) = 1) := by
    constructor
    · rintro ⟨h, hk, hs⟩
      exact ⟨h, fun y hy => boundedTrivial K W φ hk hs y ((mem y).mp hy)⟩
    · rintro ⟨h, hb⟩
      refine ⟨h, fun y hy => hb y ((mem y).mpr fun i _ => hy i), ?_⟩
      intro i hi a
      apply hb
      apply (mem _).mpr
      intro j hj
      have e : j ≠ i := fun e => hi (e ▸ hj)
      rw [RestrictedProduct.mulSingle_eq_of_ne _ _ e]
      exact (K j).one_mem
  constructor
  · intro φ hφ
    obtain ⟨h, hb⟩ := (adm φ).mp hφ
    exact descendCharacter D B φ h hb
  · intro χ
    let f := χ.toMonoidHom.comp q
    have hc : Continuous f := χ.continuous.comp QuotientGroup.continuous_mk
    have h (d : X × Y) (hd : d ∈ D) (hb : d.2 ∈ B) : f d.1 = 1 := by
      have hm : d.1 ∈ S := ⟨d, ⟨hd, hb⟩, rfl⟩
      have he : q d.1 = 1 := (QuotientGroup.eq_one_iff _).mpr (S.le_topologicalClosure hm)
      change χ (q d.1) = 1
      rw [he, map_one]
    obtain ⟨φ, ⟨hφ, he⟩, hu⟩ := extendCharacter D B ho hd' f hc h
    exact ⟨φ, ⟨(adm φ).mpr hφ, he⟩, fun ψ hψ => hu ψ ⟨(adm ψ).mp hψ.1, hψ.2⟩⟩

end Langlands.Stabilization.Ordinary.Local
