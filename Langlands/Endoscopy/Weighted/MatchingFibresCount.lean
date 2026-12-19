import Langlands.Endoscopy.Weighted.MatchingFibres

/-! # Proof of the fibre count of the descent parametrization

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153: the
members of a descent family that are `M`-conjugate to `ϕ p` correspond to the
double cosets `N \ I / S`, with `S` the centralizer of `ϕ p` in `I`, and since
`N` is normal in `I` their number times `[S : S ∩ N]` is `[I : N]`.
-/

namespace Langlands.Endoscopy.Weighted

universe u v w t

open scoped Pointwise

namespace MatchingFibresCount

variable {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)

theorem conj_one (p : X) : B.conj 1 p = p := by
  rw [TwistedSpace.conj, inv_one, B.one_left, B.right_one]

theorem isConjugate_symm {H : Subgroup G} {p q : X} (h : B.IsConjugate H p q) :
    B.IsConjugate H q p := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x⁻¹, H.inv_mem hx, ?_⟩
  rw [← B.conj_mul, mul_inv_cancel, conj_one]

theorem isConjugate_trans {H : Subgroup G} {p q r : X} (h : B.IsConjugate H p q)
    (h' : B.IsConjugate H q r) : B.IsConjugate H p r := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  exact ⟨x * y, H.mul_mem hx hy, B.conj_mul x y p⟩

theorem isConjugate_mono {H K : Subgroup G} (hHK : H ≤ K) {p q : X}
    (h : B.IsConjugate H p q) : B.IsConjugate K p q := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hHK hx, rfl⟩

variable {B} {M : Subgroup G} {Y : Type w} {Ξ : Type t} {index : Ξ → Y} {ϕ : Ξ → X}
  {I N : Y → Subgroup G}

/-- Two conjugates of `ϕ p` by elements `g, g'` of `I` are conjugate under `N`
exactly when `g' g⁻¹` lies in `S N`, with `S` the centralizer of `ϕ p` in `I`. -/
theorem isConjugate_conj_iff (hD : DescentFamily B M index ϕ I N) (p : Ξ)
    (g g' : I (index p)) :
    B.IsConjugate (N (index p)) (B.conj g (ϕ p)) (B.conj g' (ϕ p)) ↔
      g' * g⁻¹ ∈ (B.centralizer (ϕ p)).subgroupOf (I (index p)) ⊔
        (N (index p)).subgroupOf (I (index p)) := by
  have hN := hD.normal (index p)
  constructor
  · rintro ⟨n, hn, h⟩
    set n' : I (index p) := ⟨n, hD.le _ hn⟩
    have hn' : n' ∈ (N (index p)).subgroupOf (I (index p)) := hn
    have hs : ((g * n' * g'⁻¹)⁻¹ : I (index p)) ∈
        (B.centralizer (ϕ p)).subgroupOf (I (index p)) := by
      refine Subgroup.inv_mem _ ?_
      change B.conj ((g : G) * n * (g' : G)⁻¹) (ϕ p) = ϕ p
      rw [B.conj_mul, B.conj_mul, h, ← B.conj_mul, mul_inv_cancel, conj_one]
    have heq : g' * g⁻¹ = (g * n' * g'⁻¹)⁻¹ * (g * n' * g⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hs)
      (Subgroup.mem_sup_right (hN.conj_mem n' hn' g))
  · intro h
    have h' : g' * g⁻¹ ∈ ((B.centralizer (ϕ p)).subgroupOf (I (index p)) : Set (I (index p))) *
        ((N (index p)).subgroupOf (I (index p)) : Set (I (index p))) := by
      rw [← Subgroup.mul_normal]
      exact h
    obtain ⟨s, hs, n, hn, hsn⟩ := h'
    have hn'' : g⁻¹ * n * g⁻¹⁻¹ ∈ (N (index p)).subgroupOf (I (index p)) :=
      hN.conj_mem n hn g⁻¹
    refine ⟨((g⁻¹ * n * g⁻¹⁻¹ : I (index p)) : G), hn'', ?_⟩
    have hg' : g' = s * (n * g) := by
      have hsn' : s * n = g' * g⁻¹ := hsn
      rw [← mul_assoc, hsn']
      group
    have hs' : B.conj (s : G) (ϕ p) = ϕ p := hs
    rw [← B.conj_mul, hg']
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    rw [B.conj_mul (s : G), hs']
    congr 1
    group

/-- The members `M`-conjugate to `ϕ p` are in bijection with the right cosets of
`S N` in `I`, so their number is the index of `S N`. -/
theorem card_fibre (hD : DescentFamily B M index ϕ I N) (p : Ξ) :
    Nat.card {q // B.IsConjugate M (ϕ p) (ϕ q)} =
      ((B.centralizer (ϕ p)).subgroupOf (I (index p)) ⊔
        (N (index p)).subgroupOf (I (index p))).index := by
  set K := (B.centralizer (ϕ p)).subgroupOf (I (index p)) ⊔
    (N (index p)).subgroupOf (I (index p))
  have hcov : ∀ g : I (index p), ∃ q, index q = index p ∧
      B.IsConjugate (N (index p)) (B.conj g (ϕ p)) (ϕ q) := fun g => hD.covers p g g.2
  choose F hFi hFc using hcov
  have hFM : ∀ g, B.IsConjugate M (ϕ p) (ϕ (F g)) := fun g =>
    isConjugate_trans B ⟨g, hD.le_levi _ g.2, rfl⟩
      (isConjugate_mono B ((hD.le _).trans (hD.le_levi _)) (hFc g))
  have hrel : ∀ g g', F g = F g' ↔ g' * g⁻¹ ∈ K := by
    intro g g'
    rw [← isConjugate_conj_iff hD p g g']
    constructor
    · intro h
      exact isConjugate_trans B (hFc g) (h ▸ isConjugate_symm B (hFc g'))
    · intro h
      have h1 : B.IsConjugate (N (index (F g))) (ϕ (F g)) (ϕ (F g')) := by
        rw [hFi g]
        exact isConjugate_trans B (isConjugate_symm B (hFc g))
          (isConjugate_trans B h (hFc g'))
      exact hD.separates (F g) (F g') ((hFi g').trans (hFi g).symm) h1
  let Φ : Quotient (QuotientGroup.rightRel K) → {q // B.IsConjugate M (ϕ p) (ϕ q)} :=
    Quotient.lift (fun g => ⟨F g, hFM g⟩) fun a b hab =>
      Subtype.ext ((hrel a b).2 (QuotientGroup.rightRel_apply.mp hab))
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr
        ((hrel a b).1 (congrArg Subtype.val hab)))
    · rintro ⟨q, hq⟩
      obtain ⟨hqi, g, hg, hgq⟩ := hD.conj p q hq
      refine ⟨⟦⟨g, hg⟩⟧, Subtype.ext ?_⟩
      change F ⟨g, hg⟩ = q
      have h1 : B.IsConjugate (N (index (F ⟨g, hg⟩))) (ϕ (F ⟨g, hg⟩)) (ϕ q) := by
        rw [hFi, ← hgq]
        exact isConjugate_symm B (hFc ⟨g, hg⟩)
      exact hD.separates _ q (hqi.trans (hFi _).symm) h1
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ),
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel K)]
  rfl

theorem card_mul_relIndex (hD : DescentFamily B M index ϕ I N) (p : Ξ) :
    Nat.card {q // B.IsConjugate M (ϕ p) (ϕ q)} *
        (B.centralizer (ϕ p) ⊓ N (index p)).relIndex (B.centralizer (ϕ p) ⊓ M) =
      (N (index p)).relIndex (I (index p)) := by
  have := hD.normal (index p)
  have hCM : B.centralizer (ϕ p) ⊓ M = B.centralizer (ϕ p) ⊓ I (index p) :=
    le_antisymm (le_inf inf_le_left (hD.centralizer_le p))
      (inf_le_inf_left _ (hD.le_levi _))
  have hCN : B.centralizer (ϕ p) ⊓ N (index p) =
      N (index p) ⊓ (B.centralizer (ϕ p) ⊓ I (index p)) :=
    le_antisymm (le_inf inf_le_right (le_inf inf_le_left (inf_le_right.trans (hD.le _))))
      (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
  have hrel : (N (index p)).relIndex (B.centralizer (ϕ p) ⊓ I (index p)) =
      ((N (index p)).subgroupOf (I (index p))).relIndex
        ((B.centralizer (ϕ p)).subgroupOf (I (index p)) ⊔
          (N (index p)).subgroupOf (I (index p))) := by
    rw [Subgroup.relIndex_sup_right, ← Subgroup.inf_subgroupOf_right (B.centralizer (ϕ p)),
      Subgroup.relIndex_subgroupOf inf_le_right]
  rw [hCM, hCN, Subgroup.inf_relIndex_right, card_fibre hD p, hrel, mul_comm]
  exact Subgroup.relIndex_mul_index le_sup_right

end MatchingFibresCount

open MatchingFibresCount in
/-- The fibre count of W4 §5.4, p. 153. -/
theorem matchingFibreStatement_holds : MatchingFibreStatement.{u, v, w, t} := by
  intro G X _ B M Y Ξ index ϕ I N connected surviving hD hconn hsurv p
  have h := card_mul_relIndex hD p
  rw [← hconn p] at h
  refine ⟨h, fun hs => ?_⟩
  have e : {q // surviving (index q) ∧ B.IsConjugate M (ϕ p) (ϕ q)} ≃
      {q // B.IsConjugate M (ϕ p) (ϕ q)} :=
    Equiv.subtypeEquivRight fun q =>
      ⟨And.right, fun hq => ⟨by rw [(hD.conj p q hq).1]; exact hs, hq⟩⟩
  rw [Nat.card_congr e, h, hsurv _ hs]

end Langlands.Endoscopy.Weighted
