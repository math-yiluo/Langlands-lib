import Langlands.Endoscopy.Weighted.SurvivingClassLabels

/-! # Proof of the rational labelling of the surviving pairs -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified

open MatchingFibresCount

universe u v w t e l a b c d s

namespace SurvivingClassLabels

/-- Conjugation invariance of `N` in `I`, recovered from the images under an
injective homomorphism. -/
theorem conj_mem_of_map {R : Type a} {H : Type b} [Group R] [Group H] {φ : R →* H}
    (hφ : Function.Injective φ) {I N : Subgroup R} (hle : N ≤ I)
    (h : ((N.map φ).subgroupOf (I.map φ)).Normal) {x g : R} (hx : x ∈ N) (hg : g ∈ I) :
    g * x * g⁻¹ ∈ N := by
  have := h.conj_mem ⟨φ x, Subgroup.mem_map_of_mem φ (hle hx)⟩
    (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_map_of_mem φ hx))
    ⟨φ g, Subgroup.mem_map_of_mem φ hg⟩
  rw [Subgroup.mem_subgroupOf] at this
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
  rw [← map_inv, ← map_mul, ← map_mul, Subgroup.mem_map_iff_mem hφ] at this
  exact this

/-- A conjugation invariant subgroup of `I` has normal image in the image of `I`. -/
theorem normal_map {R : Type a} {H : Type b} [Group R] [Group H] (φ : R →* H)
    {I N : Subgroup R} (h : ∀ x ∈ N, ∀ g ∈ I, g * x * g⁻¹ ∈ N) :
    ((N.map φ).subgroupOf (I.map φ)).Normal := by
  refine ⟨fun x hx y => ?_⟩
  obtain ⟨b, hb, hbx⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hx)
  obtain ⟨a, ha, hay⟩ := Subgroup.mem_map.mp y.2
  rw [Subgroup.mem_subgroupOf]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← hbx, ← hay, ← map_inv, ← map_mul, ← map_mul]
  exact Subgroup.mem_map_of_mem φ (h b hb a ha)

end SurvivingClassLabels

open SurvivingClassLabels in
/-- The surviving pairs, indexed by an enumeration of the surviving twists, form
`SurvivingClasses`, and each attained label has fibre of size `n / m`. -/
theorem survivingClassLabels : SurvivingClassLabelsStatement.{u,v,w,t,e,l,a,b,c,d,s} := by
  intro F _ _ _ _ _ P r R _ G _ X B j f Y Ξ index ϕ ψ I N survives hj hf hrange hD hconj hloc
    hcov hsurv hconn hne hfin n hsize
  refine ⟨⟨(Finite.equivFin _).symm⟩, fun z => ?_⟩
  intro ι
  have hpos : 0 < n := Nat.card_pos
  have hidx : ∀ q : Σ y, ι y, index q.2.val = (z q.1).val := fun q => q.2.property
  -- The geometric family transported to the ambient rational space.
  have hle : ∀ y, N y ≤ I y := fun y =>
    (Subgroup.map_le_map_iff_of_injective hj).mp (hD.le y)
  have hfam : DescentFamily P.R.space P.M (Sigma.fst : (Σ y, ι y) → Fin n)
      (fun q => ψ q.2.val) (fun y => (I (z y).val).map f)
      (fun y => (N (z y).val).map f) := {
    le := fun y => Subgroup.map_mono (hle _)
    le_levi := fun y => hrange ▸ Subgroup.map_le_range f _
    normal := fun y => normal_map f fun x hx g hg =>
      conj_mem_of_map hj (hle _) (hD.normal _) hx hg
    conj := by
      rintro p q ⟨x, hx, hpq⟩
      rw [← hrange] at hx
      obtain ⟨a, rfl⟩ := hx
      have h1 : B.IsConjugate j.range (ϕ p.2.val) (ϕ q.2.val) :=
        ⟨j a, ⟨a, rfl⟩, (hconj _ _ _).mpr hpq⟩
      obtain ⟨hi, x', hx', h2⟩ := hD.conj _ _ h1
      obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hx'
      refine ⟨?_, f b, ?_, (hconj _ _ _).mp h2⟩
      · apply z.injective
        apply Subtype.ext
        rw [← hidx q, ← hidx p]
        exact hi
      · rw [← hidx p]
        exact Subgroup.mem_map_of_mem f hb
    separates := by
      rintro ⟨y, p, hp⟩ ⟨y', q, hq⟩ hyy ⟨x, hx, hpq⟩
      dsimp only at hyy
      subst hyy
      obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hx
      have hb' : j b ∈ (N (index p)).map j := by
        rw [hp]
        exact Subgroup.mem_map_of_mem j hb
      have : p = q := hD.separates p q (hq.trans hp.symm) ⟨j b, hb', (hconj _ _ _).mpr hpq⟩
      subst this
      rfl
    covers := by
      rintro ⟨y, p, hp⟩ x hx
      obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
      have ha' : j a ∈ (I (index p)).map j := by
        rw [hp]
        exact Subgroup.mem_map_of_mem j ha
      obtain ⟨q, hq, x', hx', h⟩ := hD.covers p (j a) ha'
      obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hx'
      rw [← B.conj_mul, ← map_mul] at h
      refine ⟨⟨y, q, hq.trans hp⟩, rfl, f b, ?_, ?_⟩
      · change f b ∈ (N (z y).val).map f
        rw [← hp]
        exact Subgroup.mem_map_of_mem f hb
      · change P.R.space.conj (f b) (P.R.space.conj (f a) (ψ p)) = ψ q
        rw [← P.R.space.conj_mul, ← map_mul]
        exact (hconj _ _ _).mp h
    centralizer_le := by
      rintro ⟨y, p, hp⟩ x ⟨hx, hxM⟩
      rw [← hrange] at hxM
      obtain ⟨a, rfl⟩ := hxM
      have h1 : j a ∈ B.centralizer (ϕ p) ⊓ j.range :=
        Subgroup.mem_inf.mpr ⟨(hconj p p a).mpr hx, ⟨a, rfl⟩⟩
      have h2 : j a ∈ (I (index p)).map j := hD.centralizer_le p h1
      rw [Subgroup.mem_map_iff_mem hj, hp] at h2
      exact Subgroup.mem_map_of_mem f h2 }
  have hsz : ∀ y, ((N (z y).val).map f).relIndex ((I (z y).val).map f) = n := fun y => by
    rw [Subgroup.relIndex_map_map_of_injective _ _ hf]
    exact hsize _ (z y).property
  -- Labels and conjugators from the rational representatives.
  have hlab : ∀ q : Σ y, ι y, ∃ k, ∃ g ∈ P.M,
      P.R.space.conj g ((P.sums r).δ k) = ψ q.2.val :=
    fun q => (P.sums r).reps.covers _ (hloc _)
  choose label g hmem hmove using hlab
  have hmiss : ∀ k, (∀ q, label q ≠ k) →
      ∀ h, P.R.space.conj h ((P.sums r).δ k) ∉ P.R.coset := by
    intro k hk h hc
    obtain ⟨p, x, hx, hxp⟩ := hcov _ ((P.sums r).reps.mem k)
    have hs : survives (index p) := hsurv p (x⁻¹ * h) (by
      rw [← hxp, ← P.R.space.conj_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      exact hc)
    refine hk ⟨z.symm ⟨index p, hs⟩, p, by rw [Equiv.apply_symm_apply]⟩ ?_
    apply (P.sums r).reps.separates
    exact isConjugate_trans _ ⟨g _, hmem _, hmove _⟩ (isConjugate_symm _ ⟨x, hx, hxp⟩)
  let D : SurvivingClasses P r ι := {
    pos := hpos
    I := fun y => (I (z y).val).map f
    N := fun y => (N (z y).val).map f
    ϕ := fun q => ψ q.2.val
    family := hfam
    size := hsz
    label := label
    g := g
    mem := hmem
    move := hmove
    connected := fun q => by
      have hs : survives (index q.2.val) := by
        rw [hidx q]
        exact (z q.1).property
      have := hconn q.2.val hs (label q) (g q) (hmem q) (hmove q)
      rw [hidx q] at this
      exact this
    locus := fun q => hloc _
    misses := hmiss }
  -- The fibre of a label is the `M`-conjugacy fibre of any of its members.
  have hfib : ∀ q₀ : Σ y, ι y, Nat.card {q // label q = label q₀} * D.index q₀ = n := by
    intro q₀
    have e : {q // label q = label q₀} ≃
        {q // P.R.space.IsConjugate P.M (D.ϕ q₀) (D.ϕ q)} :=
      Equiv.subtypeEquivRight fun q => by
        constructor
        · intro hq
          have h1 : P.R.space.IsConjugate P.M ((P.sums r).δ (label q)) (D.ϕ q) :=
            ⟨g q, hmem q, hmove q⟩
          rw [hq] at h1
          exact isConjugate_trans _ (isConjugate_symm _ ⟨g q₀, hmem q₀, hmove q₀⟩) h1
        · intro hq
          exact D.label_eq (isConjugate_trans _ ⟨g q₀, hmem q₀, hmove q₀⟩ hq)
    rw [Nat.card_congr e]
    exact (card_mul_relIndex D.family q₀).trans (D.size _)
  have hfinfib : ∀ k, Finite {q // label q = k} := by
    intro k
    by_cases hk : ∃ q₀, label q₀ = k
    · obtain ⟨q₀, rfl⟩ := hk
      apply Nat.finite_of_card_ne_zero
      intro h0
      have := hfib q₀
      rw [h0, zero_mul] at this
      exact hpos.ne this
    · have : IsEmpty {q // label q = k} := ⟨fun q => hk ⟨q.1, q.2⟩⟩
      infer_instance
  have htot : Finite (Σ y, ι y) :=
    Finite.of_equiv (Σ k, {q // label q = k}) (Equiv.sigmaFiberEquiv label)
  refine ⟨D, fun y => ⟨rfl, rfl⟩, fun q => rfl,
    fun y => Finite.of_injective _ (sigma_mk_injective (i := y)), ?_⟩
  rintro k ⟨q₀, rfl⟩
  intro m
  have h1 : Nat.card {q // D.label q = D.label q₀} * m = n := by
    have := hfib q₀
    rw [D.index_eq] at this
    exact this
  refine ⟨h1, ?_⟩
  have hm0 : m ≠ 0 := (P.sums r).finiteIndex _
  exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hm0) h1.symm).symm

end Langlands.Endoscopy.Weighted.Unramified
