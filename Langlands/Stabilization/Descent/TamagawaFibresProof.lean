import Langlands.Stabilization.Descent.TamagawaFibres
import Langlands.Stabilization.Descent.DescentCentralImageProof
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! # Translation of central classes and the abelianized fibre count -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

private theorem central_fibres {C H A : Type*} [CommGroup C] [CommGroup A]
    (N P : Subgroup C) (c : C → H) (e : (C ⧸ N) ↪ H) (he : ∀ z : C, e ↑z = c z)
    (a : H → A) (hmul : ∀ z t, a (c (z * t)) = a (c z) * a (c t))
    (U : Set H) (hU : U ⊆ Set.range c) (hP : ∀ z, z ∈ P ↔ c z ∈ U)
    (T : Subgroup A) (π : U → T) (hπ : ∀ h, (π h).val = a h.val)
    (hs : Function.Surjective π) :
    ∃ L : Subgroup (C ⧸ N), e '' (L : Set _) = U ∧
      ∀ t : T, Nonempty ({h : U // π h = t} ≃ {h : U // π h = 1}) := by
  let L := P.map (QuotientGroup.mk' N)
  have hL : e '' (L : Set _) = U := by
    ext h
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [QuotientGroup.mk'_apply, he]
      exact (hP z).mp hz
    · intro hh
      obtain ⟨z, rfl⟩ := hU hh
      exact ⟨↑z, ⟨z, (hP z).mpr hh, rfl⟩, he z⟩
  refine ⟨L, hL, ?_⟩
  let f : L → U := fun x => ⟨e x.val, hL ▸ Set.mem_image_of_mem e x.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    intro h
    obtain ⟨x, hx, he'⟩ := show h.val ∈ e '' (L : Set _) by rw [hL]; exact h.property
    exact ⟨⟨x, hx⟩, Subtype.ext he'⟩
  let E := Equiv.ofBijective f hf
  have hm (x y : C ⧸ N) : a (e (x * y)) = a (e x) * a (e y) := by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, he, he, he, hmul]
  have hm' (x y : L) : π (E (x * y)) = π (E x) * π (E y) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hπ, hπ, hπ]
    exact hm x.val y.val
  intro t
  obtain ⟨x, hx⟩ := hs t
  let s := E.symm x
  have hst : π (E s) = t := by rw [show E s = x from E.apply_symm_apply x, hx]
  let τ := (E.symm.trans (Equiv.mulLeft s)).trans E
  refine ⟨(τ.subtypeEquiv (p := fun h => π h = 1) (q := fun h => π h = t) ?_).symm⟩
  intro h
  change π h = 1 ↔ π (E (s * E.symm h)) = t
  rw [hm', hst, E.apply_symm_apply, mul_eq_left]

private theorem descent_fibre_count {H T : Type*} [One T] (U : Set H)
    (π : U → T) (hf : ∀ t : T, Nonempty ({h : U // π h = t} ≃ {h : U // π h = 1}))
    (p : H → Prop) (q : T → Prop) (hp : ∀ h : U, p h.val ↔ q (π h)) :
    Nat.card U * Nat.card {t : T // q t} = Nat.card T * Nat.card {h : H // h ∈ U ∧ p h} := by
  let W := {h : U // π h = 1}
  let e : U ≃ T × W := (Equiv.sigmaFiberEquiv π).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun t => (hf t).some)
  let eB : {h : H // h ∈ U ∧ p h} ≃ {t : T // q t} × W :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ U) p).symm.trans
      ((e.subtypeEquiv (q := fun z => q z.1) hp).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  rw [Nat.card_congr e, Nat.card_congr eB, Nat.card_prod, Nat.card_prod,
    mul_assoc, mul_comm (Nat.card W)]

theorem tamagawaFibres : TamagawaFibresStatement := by
  intro Γ Z I _ _ _ _ _ _ j hj hc V _ Δ T J _ _ _ _ _ _ k hk hd H X c d x₀
    res loc A G S D Y R _ _ _ _ a m l r K p out y₀ q b b₀
    hloc hmul hp hl hlift hq hq₀ hr hb U Uab B hU
  obtain ⟨N, hN, e, he, _⟩ := (descentCentralImage Γ Z I j hj hc).2
  have hlocal (i : V) : ∃ M : Subgroup (LocallyConstantH1 (Δ i) (T i)),
      ∀ t, t ∈ M ↔ d i t = d i 1 := by
    obtain ⟨M, hM, _⟩ := (descentCentralImage (Δ i) (T i) (J i) (k i) (hk i) (hd i)).2
    refine ⟨M, fun t => ?_⟩
    have h1 : (d i 1).val = neutral (Δ i) (J i) := (hM 1).mp M.one_mem
    rw [Subtype.ext_iff, h1]
    exact hM t
  choose M hM using hlocal
  have hres (z : LocallyConstantH1 Γ Z) :
      z ∈ ⨅ i, (M i).comap (res i) ↔ loc (c z) = x₀ := by
    rw [Subgroup.mem_iInf, funext_iff]
    exact forall_congr' fun i => by rw [hloc]; exact hM i (res i z)
  let φ : LocallyConstantH1 Γ Z →* A :=
    { toFun := fun z => a (c z)
      map_one' := by
        have h := hmul 1 1
        rw [one_mul] at h
        exact (mul_eq_left.mp h.symm)
      map_mul' := hmul }
  let P := Uab.comap φ ⊓ ⨅ i, (M i).comap (res i)
  have hP (z : LocallyConstantH1 Γ Z) : z ∈ P ↔ c z ∈ U := by
    unfold P
    rw [Subgroup.mem_inf, hres]
    change (((m (a (c z)) = 1 ∧ l (a (c z)) = 1) ∧ r (a (c z)) ∈ K) ∧
      loc (c z) = x₀) ↔ m (a (c z)) = 1 ∧ loc (c z) = x₀ ∧ r (a (c z)) ∈ K
    exact ⟨fun h => ⟨h.1.1.1, h.2, h.1.2⟩, fun h =>
      ⟨⟨⟨h.1, by rw [hl, h.2.1, hp]⟩, h.2.2⟩, h.2.1⟩⟩
  let π : U → Uab := fun h => ⟨a h.val,
    ⟨⟨h.property.1, show l (a h.val) = 1 by rw [hl, h.property.2.1, hp]⟩, h.property.2.2⟩⟩
  have hs : Function.Surjective π := by
    intro t
    obtain ⟨h, ha, hx⟩ := hlift t.val x₀ (Eq.trans t.property.1.2 hp.symm)
    have hh : h ∈ U := by
      change m (a h) = 1 ∧ loc h = x₀ ∧ r (a h) ∈ K
      rw [ha]
      exact ⟨t.property.1.1, hx, t.property.2⟩
    exact ⟨⟨h, hh⟩, Subtype.ext ha⟩
  obtain ⟨L, hL, hf⟩ := central_fibres N P c e he a hmul U hU hP Uab π (fun _ => rfl) hs
  have hB : B = {h | h ∈ U ∧ l (a h) = 1 ∧ r (a h) = 1} := by
    ext h
    constructor
    · rintro ⟨hb', hx, hy⟩
      have ht : r (a h) = 1 := by rw [hr, hy, hq₀]
      have hK : r (a h) ∈ K := ht.symm ▸ K.one_mem
      exact ⟨⟨(hb h hx hK).mp hb', hx, hK⟩, by rw [hl, hx, hp], ht⟩
    · rintro ⟨⟨hm, hx, hK⟩, _, ht⟩
      exact ⟨(hb h hx hK).mpr hm, hx, hq.1 (by rw [← hr, ht, hq₀])⟩
  refine ⟨⟨N, hN, e, he, L, hL⟩, π, fun _ => rfl, hs, hf, hB, ?_⟩
  rw [hB]
  exact descent_fibre_count U π hf (fun h => l (a h) = 1 ∧ r (a h) = 1)
    (fun t => l t.val = 1 ∧ r t.val = 1) (fun _ => Iff.rfl)

end Langlands.Stabilization.Descent
