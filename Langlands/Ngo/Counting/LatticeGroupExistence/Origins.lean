import Langlands.Ngo.Counting.LatticeGroupExistence.Cycles

/-! # Choosing Frobenius-equivariant origins modulo the lattice -/

noncomputable section

universe u

open Function Langlands.GroupTheory

namespace Langlands.Ngo.Counting.LatticeQuotient

/-- A periodic dynamical system admits an equivariant section if every
cycle has a lift fixed by the corresponding power. -/
lemma sectionOfCycles {A B : Type u} (f : A → A) (g : B → B) (t : A → B)
    (ht : Semiconj t f g) (hp : ∀ b, b ∈ periodicPts g)
    (hl : ∀ b n, 0 < n → IsPeriodicPt g n b → ∃ a, t a = b ∧ IsPeriodicPt f n a) :
    ∃ s : B → A, (∀ b, t (s b) = b) ∧ Semiconj s g f := by
  obtain ⟨I,r,hr⟩ := cycles g hp
  let e : (Σ i, Fin (minimalPeriod g (r i))) ≃ B := Equiv.ofBijective _ hr
  choose a ha hf using fun i => hl (r i) _ (minimalPeriod_pos_of_mem_periodicPts (hp _))
    (isPeriodicPt_minimalPeriod g (r i))
  let s (b : B) := f^[(e.symm b).2.val] (a (e.symm b).1)
  have hs (i : I) (n : ℕ) : s (g^[n] (r i)) = f^[n] (a i) := by
    rw [← (hf i).iterate_mod_apply n, ← iterate_mod_minimalPeriod_eq (f := g) (x := r i) (n := n)]
    let z : Σ i, Fin (minimalPeriod g (r i)) :=
      ⟨i, n % minimalPeriod g (r i), Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hp _))⟩
    change s (e z) = _
    unfold s
    rw [Equiv.symm_apply_apply]
  refine ⟨s, ?_, ?_⟩
  · intro b
    obtain ⟨⟨i,n⟩,rfl⟩ := hr.2 b
    dsimp only
    rw [hs, ht.iterate_right n.val (a i), ha]
  · intro b
    obtain ⟨⟨i,n⟩,rfl⟩ := hr.2 b
    dsimp only
    rw [← iterate_succ_apply' g n.val (r i), hs, hs, iterate_succ_apply']

variable {M A : Type u} [CommGroup M] [CommGroup A]
    {N : Type u} [Group N]

/-- The point data needed for the product construction. -/
structure Origins (σ : M ≃* M) (L : Subgroup M) (i : N →* M) where
  P : Type u
  B : Type u
  fin : Finite B
  F : P → P
  H : B → B
  per : ∀ p, p ∈ periodicPts F
  perB : ∀ b, b ∈ periodicPts H
  u : P → M
  v : P → B
  shift : Semiconj u F σ
  shiftB : Semiconj v F H
  decomp : Bijective (fun z : P × N => u z.1 * i z.2)
  surj : Surjective v
  act : ∀ d ∈ L, ∀ p, ∃ p', d * u p = u p' ∧ v p = v p'
  trans : ∀ p p', v p = v p' → ∃ d ∈ L, d * u p = u p'

lemma disjoint_lattice {c : M →* A} {σ : M ≃* M} {L : Subgroup M}
    (hl : IsComponentLattice c σ L) (ht : ∀ x, c x = 1 → IsOfFinOrder x)
    (x : M) (hx : x ∈ L) (hc : c x = 1) : x = 1 := by
  have := hl.1
  obtain ⟨n, hn, h⟩ := (ht x hc).exists_pow_eq_one
  have he : (⟨x,hx⟩ : L) ^ n = 1 := Subtype.ext h
  exact congrArg Subtype.val ((pow_eq_one_iff_left hn.ne').mp he)

lemma existsOrigins (σ : M ≃* M) (L : Subgroup M) (i : N →* M) (c : M →* A)
    (hl : IsComponentLattice c σ L) (ht : ∀ x, c x = 1 → IsOfFinOrder x)
    (hi : Injective i) (hk : ∀ x, c x = 1 ↔ ∃ n, i n = x) (hc : Surjective c)
    (hp : ∀ x, x ∈ periodicPts σ) (ρ : A ≃* A) (hρ : Semiconj c σ ρ)
    (hlang : ∀ n : ℕ, 0 < n → ∀ x, c x = 1 →
      ∃ h, c h = 1 ∧ h / (σ : M → M)^[n] h = x) : Nonempty (Origins σ L i) := by
  let J := L.map c
  have : J.FiniteIndex := hl.2.2
  let B := A ⧸ J
  let b : M →* B := (QuotientGroup.mk' J).comp c
  let q := QuotientGroup.mk' L
  have hb : Surjective b := (QuotientGroup.mk'_surjective J).comp hc
  have hJ : J ≤ J.comap ρ.toMonoidHom := by
    rintro _ ⟨l,hl',rfl⟩
    exact ⟨σ l, hl.2.1 ▸ (show σ l ∈ L.map σ.toMonoidHom from ⟨l,hl',rfl⟩), hρ l⟩
  let H : B →* B := QuotientGroup.map J J ρ.toMonoidHom hJ
  let F := QuotientGroup.congr L L σ hl.2.1
  let t := QuotientGroup.map L J c (show L ≤ J.comap c from fun l h => ⟨l,h,rfl⟩)
  have hq : Semiconj q σ F := fun _ => rfl
  have htb (x : M) : t (q x) = b x := rfl
  have hH : Semiconj b σ H := fun x => congrArg (QuotientGroup.mk' J) (hρ x)
  have hte : Semiconj t F H := by
    intro a
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L a
    exact hH x
  have hper (z : B) : z ∈ periodicPts H := by
    obtain ⟨x,rfl⟩ := hb z
    exact hH.mapsTo_periodicPts (hp x)
  have hb1 (x : M) : b x = 1 ↔ ∃ l ∈ L, c l = c x := QuotientGroup.eq_one_iff (c x)
  have hi1 (n : N) : c (i n) = 1 := (hk _).mpr ⟨n,rfl⟩
  have hb2 (x : M) (hx : c x = 1) : b x = 1 := (hb1 x).mpr ⟨1,L.one_mem, by rw [map_one,hx]⟩
  have lift (z : B) (n : ℕ) (hn : 0 < n) (hz : IsPeriodicPt H n z) :
      ∃ a, t a = z ∧ IsPeriodicPt F n a := by
    obtain ⟨x, rfl⟩ := hb z
    let y := (σ : M → M)^[n] x / x
    have hy : b y = 1 := by
      unfold y
      rw [map_div, hH.iterate_right n x, hz.eq, div_self']
    obtain ⟨l, hL, he⟩ := (hb1 y).mp hy
    obtain ⟨h, hch, hdiv⟩ := hlang n hn (y/l) (by rw [map_div, he, div_self'])
    refine ⟨q (x*h), by rw [htb, map_mul, hb2 h hch, mul_one], ?_⟩
    unfold IsPeriodicPt IsFixedPt
    rw [← hq.iterate_right n]
    apply QuotientGroup.eq_iff_div_mem.mpr
    have hm : (σ : M → M)^[n] (x*h) = (σ : M → M)^[n] x * (σ : M → M)^[n] h := by
      clear hdiv he hy hz hn y
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, map_mul, iterate_succ_apply', iterate_succ_apply']
    rw [hm, show ((σ : M → M)^[n] x * (σ : M → M)^[n] h) / (x*h) =
      y / (h / (σ : M → M)^[n] h) by rw [mul_div_mul_comm, div_eq_mul_inv y, inv_div], hdiv, div_div_cancel]
    exact hL
  obtain ⟨s, hs, hsF⟩ := sectionOfCycles F H t hte hper lift
  let P := {x : M // q x = s (b x)}
  let f (x : P) : P := ⟨σ x.val, by rw [hq x.val, x.property, hH x.val, hsF (b x.val)]⟩
  have hfp : Semiconj (fun p : P => p.val) f σ := fun _ => rfl
  have hperP (p : P) : p ∈ periodicPts f := by
    obtain ⟨n, hn, he⟩ := mem_periodicPts.mp (hp p.val)
    exact mk_mem_periodicPts hn (show IsPeriodicPt f n p from Subtype.ext
      ((hfp.iterate_right n p).trans he.eq))
  have hsurj (z : B) : ∃ p : P, b p.val = z := by
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective L (s z)
    change q x = s z at hx
    have he : b x = z := by rw [← htb, hx, hs]
    exact ⟨⟨x, by rw [he,hx]⟩, he⟩
  have act (d : M) (hd : d ∈ L) (p : P) : ∃ p' : P, d * p.val = p'.val ∧ b p.val = b p'.val := by
    have hdq : q d = 1 := (QuotientGroup.eq_one_iff d).mpr hd
    have hdb : b (d * p.val) = b p.val := by
      rw [map_mul, (hb1 d).mpr ⟨d,hd,rfl⟩, one_mul]
    exact ⟨⟨d * p.val, by rw [hdb, map_mul, hdq, one_mul, p.property]⟩, rfl, hdb.symm⟩
  have hdif (p p' : P) (h : b p.val = b p'.val) : p'.val / p.val ∈ L := by
    apply QuotientGroup.eq_iff_div_mem.mp
    change q p'.val = q p.val
    rw [p.property, p'.property, h]
  refine ⟨⟨P, B, inferInstance, f, H, hperP, hper, Subtype.val, fun p => b p.val,
    hfp, fun p => hH p.val, ⟨?_,?_⟩, hsurj, act,
    fun p p' h => ⟨_, hdif p p' h, div_mul_cancel _ _⟩⟩⟩
  · rintro ⟨p,n⟩ ⟨p',n'⟩ h
    change p.val * i n = p'.val * i n' at h
    have hcc : c p.val = c p'.val := by simpa only [map_mul, hi1, mul_one] using congrArg c h
    have he := hdif p p' (congrArg (QuotientGroup.mk' J) hcc)
    have hpp : p' = p := Subtype.ext (div_eq_one.mp
      (disjoint_lattice hl ht _ he (by rw [map_div,hcc,div_self'])))
    subst p'
    rw [hi (mul_left_cancel h)]
  · intro x
    obtain ⟨p,hp'⟩ := hsurj (b x)
    obtain ⟨d,hd,he⟩ := (hb1 (x / p.val)).mp (by rw [map_div, hp', div_self'])
    obtain ⟨p',hp'd,-⟩ := act d hd p
    obtain ⟨n,hn⟩ := (hk (x / p'.val)).mp (by
      rw [map_div, ← hp'd, map_mul, he, map_div, div_mul_cancel, div_self'])
    exact ⟨(p',n), by dsimp only; rw [hn, mul_div_cancel]⟩

end Langlands.Ngo.Counting.LatticeQuotient
