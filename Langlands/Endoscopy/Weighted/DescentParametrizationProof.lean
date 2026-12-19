import Langlands.Endoscopy.Weighted.DescentParametrization

/-! # Proof of the descent parametrization

Proof of `DescentParametrizationStatement` (Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 152): the family
`ϕ(y, Z) = exp(Z) · t(y) η t(y)⁻¹` is a `DescentFamily` that meets every rational
class of the locus. The conjugacy criterion follows the injectivity argument of
the lemma of Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §3.8. -/

namespace Langlands.Endoscopy.Weighted

open TwistedConjugacy

universe u v w r i l

section Helpers

variable {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)

theorem descent_conj_left (g u : G) (p : X) :
    B.conj g (B.left u p) = B.left (g⁻¹ * u * g) (B.conj g p) := by
  unfold TwistedSpace.conj
  rw [← B.commute, ← B.mul_left, ← B.mul_left, mul_inv_cancel_right]

theorem descent_conj_one (p : X) : B.conj 1 p = p := by
  unfold TwistedSpace.conj
  rw [inv_one, B.one_left, B.right_one]

theorem descent_conj_conj_inv (g : G) (p : X) : B.conj g (B.conj g⁻¹ p) = p := by
  rw [← B.conj_mul, inv_mul_cancel, descent_conj_one]

theorem descent_conj_inv_conj (g : G) (p : X) : B.conj g⁻¹ (B.conj g p) = p := by
  rw [← B.conj_mul, mul_inv_cancel, descent_conj_one]

/-- If `y⁻¹ g y` fixes `η`, then `g` fixes `y η y⁻¹`. -/
theorem descent_conj_fix {η : X} {g y : G} (h : B.conj (y⁻¹ * g * y) η = η) :
    B.conj g (B.conj y⁻¹ η) = B.conj y⁻¹ η := by
  rw [← B.conj_mul, show y⁻¹ * g = (y⁻¹ * g * y) * y⁻¹ by group, B.conj_mul, h]

theorem descent_conj_exp {𝔤 : Type l} [MulAction G 𝔤] {exp : 𝔤 → G} {V : Set 𝔤}
    (hexp : ∀ g : G, ∀ Z ∈ V, exp (g • Z) = g * exp Z * g⁻¹) {Z : 𝔤} (hZ : Z ∈ V)
    (g : G) (p : X) :
    B.conj g (B.left (exp Z) p) = B.left (exp (g⁻¹ • Z)) (B.conj g p) := by
  rw [descent_conj_left, hexp g⁻¹ Z hZ, inv_inv]

end Helpers

/-- Membership in `rationalConjugate j A y`: `n ∈ j(R)` and `y⁻¹ n y ∈ A`. -/
theorem mem_rationalConjugate_iff {G : Type u} {R : Type r} [Group G] [Group R]
    {j : R →* G} {A : Subgroup G} {y n : G} :
    n ∈ rationalConjugate j A y ↔ n ∈ j.range ∧ y⁻¹ * n * y ∈ A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    obtain ⟨b, hb, hbx⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hx)
    rw [← hbx]
    simpa [MulAut.conj_apply, mul_assoc] using hb
  · rintro ⟨⟨x, rfl⟩, h⟩
    refine ⟨x, Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨_, h, ?_⟩), rfl⟩
    simp [MulAut.conj_apply, mul_assoc]

/-- Membership in the rational points `j(j⁻¹(A))` of `A`: `n ∈ j(R)` and `n ∈ A`. -/
theorem descent_mem_map_comap_iff {G : Type u} {R : Type r} [Group G] [Group R]
    {j : R →* G} {A : Subgroup G} {n : G} :
    n ∈ (A.comap j).map j ↔ n ∈ j.range ∧ n ∈ A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, h, rfl⟩

theorem descentParametrizationStatement_holds :
    DescentParametrizationStatement.{u, v, w, r, i, l} := by
  intro G X Γ R Y 𝔤 _ _ _ _ _ _ B j M I N η t exp V O S locus hj hNI hIM hnormal hIη ht hγ
    hV hexp hinj hOV horbit hIO hreg hS hcov hsep hlocus ϕ
  have hfix : ∀ {n : G}, n ∈ j.range → ∀ γ : Γ, γ • n = n := by
    intro n hn γ
    rw [hj] at hn
    exact hn γ
  have hηI : ∀ a ∈ I, B.conj a η = η := fun a ha => hIη ha
  have htM : ∀ y, t y ∈ M := fun y => (ht.mem y).1
  have hCV : ∀ {y : G} {Z : 𝔤}, Z ∈ transportedClass Γ O y → Z ∈ V := by
    intro y Z hZ
    have := hV y _ (hOV hZ.2)
    rwa [smul_inv_smul] at this
  have hconjD : ∀ {y g : G} {Z : 𝔤}, Z ∈ V → y⁻¹ * g * y ∈ I →
      B.conj g (descentPoint B exp η y Z) = descentPoint B exp η y (g⁻¹ • Z) := by
    intro y g Z hZ hg
    unfold descentPoint
    rw [descent_conj_exp B hexp hZ, descent_conj_fix B (hηI _ hg)]
  have hbase : ∀ {y : G} {Z : 𝔤}, Z ∈ V →
      B.conj y (descentPoint B exp η y Z) = B.left (exp (y⁻¹ • Z)) η := by
    intro y Z hZ
    unfold descentPoint
    rw [descent_conj_exp B hexp hZ, descent_conj_conj_inv]
  have hIF_M : ∀ y, ∀ g ∈ rationalConjugate j I (t y), g ∈ (M.comap j).map j := by
    intro y g hg
    rw [mem_rationalConjugate_iff] at hg
    rw [descent_mem_map_comap_iff]
    refine ⟨hg.1, ?_⟩
    have h : g = t y * ((t y)⁻¹ * g * t y) * (t y)⁻¹ := by group
    rw [h]
    exact M.mul_mem (M.mul_mem (htM y) (hIM hg.2)) (M.inv_mem (htM y))
  have hNF_IF : ∀ y, rationalConjugate j N (t y) ≤ rationalConjugate j I (t y) := by
    intro y g hg
    rw [mem_rationalConjugate_iff] at hg ⊢
    exact ⟨hg.1, hNI hg.2⟩
  refine ⟨⟨fun y => hNF_IF y, fun y g hg => hIF_M y g hg, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- normality
    intro y
    constructor
    intro n hn g
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    rw [mem_rationalConjugate_iff] at hn ⊢
    have hg := mem_rationalConjugate_iff.mp g.2
    refine ⟨?_, ?_⟩
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact j.range.mul_mem (j.range.mul_mem hg.1 hn.1) (j.range.inv_mem hg.1)
    · have key := hnormal.conj_mem ⟨(t y)⁻¹ * n * t y, hNI hn.2⟩
        (Subgroup.mem_subgroupOf.mpr hn.2) ⟨(t y)⁻¹ * g * t y, hg.2⟩
      rw [Subgroup.mem_subgroupOf] at key
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at key ⊢
      convert key using 1
      group
  · -- conjugacy criterion
    rintro ⟨⟨y₁, Z₁⟩, hZ₁⟩ ⟨⟨y₂, Z₂⟩, hZ₂⟩ ⟨g, hgM, hg⟩
    simp only [ϕ] at hg ⊢
    have hC₁ := hS y₁ hZ₁
    have hC₂ := hS y₂ hZ₂
    rw [descent_mem_map_comap_iff] at hgM
    have h12 : B.conj ((t y₁)⁻¹ * g * t y₂) (B.left (exp ((t y₁)⁻¹ • Z₁)) η) =
        B.left (exp ((t y₂)⁻¹ • Z₂)) η := by
      rw [← hbase (hCV hC₁), ← hbase (hCV hC₂), ← hg, B.conj_mul, B.conj_mul,
        descent_conj_inv_conj]
    obtain ⟨x, hxN, hx⟩ := horbit _ hC₂.2 _ hC₁.2
    have hx' : B.conj x (B.left (exp ((t y₁)⁻¹ • Z₁)) η) =
        B.left (exp ((t y₂)⁻¹ • Z₂)) η := by
      rw [descent_conj_exp B hexp (hOV hC₁.2), hηI x (hNI hxN), ← hx, inv_smul_smul]
    have hc : B.conj ((t y₁)⁻¹ * g * t y₂ * x⁻¹) (B.left (exp ((t y₁)⁻¹ • Z₁)) η) =
        B.left (exp ((t y₁)⁻¹ • Z₁)) η := by
      rw [B.conj_mul, h12, ← hx', descent_conj_inv_conj]
    have hcM : (t y₁)⁻¹ * g * t y₂ * x⁻¹ ∈ M :=
      M.mul_mem (M.mul_mem (M.mul_mem (M.inv_mem (htM y₁)) hgM.2) (htM y₂))
        (M.inv_mem (hIM (hNI hxN)))
    have hcI := hreg _ hC₁.2 (Subgroup.mem_inf.mpr ⟨hc, hcM⟩)
    have hg'I : (t y₁)⁻¹ * g * t y₂ ∈ I := by
      have h : (t y₁)⁻¹ * g * t y₂ = ((t y₁)⁻¹ * g * t y₂ * x⁻¹) * x := by group
      rw [h]
      exact I.mul_mem hcI (hNI hxN)
    have hgfix : g⁻¹ ∈ M ⊓ fixedGroup Γ G := by
      refine Subgroup.mem_inf.mpr ⟨M.inv_mem hgM.2, (fixedGroup Γ G).inv_mem ?_⟩
      rw [← hj]
      exact hgM.1
    have hy : y₁ = y₂ := ht.separates y₁ y₂ g⁻¹ hgfix _ hg'I (by group)
    subst hy
    exact ⟨rfl, g, mem_rationalConjugate_iff.mpr ⟨hgM.1, hg'I⟩, hg⟩
  · -- separation
    rintro ⟨⟨y₁, Z₁⟩, hZ₁⟩ ⟨⟨y₂, Z₂⟩, hZ₂⟩ hy ⟨n, hn, hconj⟩
    simp only at hy
    subst hy
    simp only [ϕ] at hconj
    have hC₁ := hS _ hZ₁
    have hC₂ := hS _ hZ₂
    have hn' := mem_rationalConjugate_iff.mp hn
    rw [hconjD (hCV hC₁) (hNI hn'.2)] at hconj
    unfold descentPoint at hconj
    have hexpEq := (B.left_bijective _).1 hconj
    have hZeq : n⁻¹ • Z₁ = Z₂ := hinj (hV _ _ (hCV hC₁)) (hCV hC₂) hexpEq
    have hZ := hsep _ Z₁ hZ₁ Z₂ hZ₂ n⁻¹ ((rationalConjugate j N (t y₂)).inv_mem hn) hZeq
    subst hZ
    rfl
  · -- covering
    rintro ⟨⟨y, Z⟩, hZ⟩ g hg
    have hC := hS _ hZ
    have hg' := mem_rationalConjugate_iff.mp hg
    have hC'' : g⁻¹ • Z ∈ transportedClass Γ O (t y) := by
      refine ⟨fun γ => ?_, ?_⟩
      · rw [hγ, hC.1 γ, hfix (j.range.inv_mem hg'.1) γ]
      · have h : (t y)⁻¹ • g⁻¹ • Z = ((t y)⁻¹ * g * t y)⁻¹ • (t y)⁻¹ • Z := by
          rw [smul_smul, smul_smul]
          congr 1
          group
        rw [h]
        exact hIO _ (I.inv_mem hg'.2) _ hC.2
    obtain ⟨Z', hZ', n, hn, hnZ⟩ := hcov y _ hC''
    refine ⟨⟨(y, Z'), hZ'⟩, rfl, n, hn, ?_⟩
    simp only [ϕ]
    rw [hconjD (hCV hC) hg'.2,
      hconjD (hV _ _ (hCV hC)) (hNI (mem_rationalConjugate_iff.mp hn).2), ← hnZ,
      inv_smul_smul]
  · -- centralizers lie in `I`
    rintro ⟨⟨y, Z⟩, hZ⟩ g hg
    obtain ⟨hgc, hgM⟩ := Subgroup.mem_inf.mp hg
    have hC := hS _ hZ
    have hgc' : B.conj g (descentPoint B exp η (t y) Z) = descentPoint B exp η (t y) Z := hgc
    rw [descent_mem_map_comap_iff] at hgM
    rw [mem_rationalConjugate_iff]
    refine ⟨hgM.1, hreg _ hC.2 (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)⟩
    · show B.conj ((t y)⁻¹ * g * t y) (B.left (exp ((t y)⁻¹ • Z)) η) =
        B.left (exp ((t y)⁻¹ • Z)) η
      rw [← hbase (hCV hC), B.conj_mul, B.conj_mul, descent_conj_inv_conj, hgc']
    · exact M.mul_mem (M.mul_mem (M.inv_mem (htM y)) hgM.2) (htM y)
  · -- the connected centralizer identity
    rintro ⟨⟨y, Z⟩, hZ⟩
    have hC := hS _ hZ
    ext n
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨?_, hn⟩
      have hn' := mem_rationalConjugate_iff.mp hn
      have hc' : B.conj n (descentPoint B exp η (t y) Z) = descentPoint B exp η (t y) Z := hc
      rw [hconjD (hCV hC) (hNI hn'.2)] at hc'
      unfold descentPoint at hc'
      have h1 : n⁻¹ • Z = Z := hinj (hV _ _ (hCV hC)) (hCV hC) ((B.left_bijective _).1 hc')
      calc n • Z = n • (n⁻¹ • Z) := by rw [h1]
        _ = Z := smul_inv_smul n Z
    · rintro ⟨hs, hn⟩
      refine ⟨?_, hn⟩
      have hn' := mem_rationalConjugate_iff.mp hn
      show B.conj n (descentPoint B exp η (t y) Z) = descentPoint B exp η (t y) Z
      rw [hconjD (hCV hC) (hNI hn'.2), inv_smul_eq_iff.mpr hs.symm]
  · -- members lie in the locus
    rintro ⟨⟨y, Z⟩, hZ⟩
    exact (hlocus _).2 ⟨t y, ht.mem y, Z, hS _ hZ, rfl⟩
  · -- every point of the locus is conjugate to a member
    intro δ hδ
    obtain ⟨y, hy, Z, hZ, rfl⟩ := (hlocus δ).1 hδ
    obtain ⟨k, g, hg, a, ha, hya⟩ := ht.covers y hy
    have hg' := Subgroup.mem_inf.mp hg
    have hgfix : ∀ γ : Γ, γ • g⁻¹ = g⁻¹ := fun γ => ((fixedGroup Γ G).inv_mem hg'.2) γ
    have hC'' : g⁻¹ • Z ∈ transportedClass Γ O (t k) := by
      refine ⟨fun γ => ?_, ?_⟩
      · rw [hγ, hZ.1 γ, hgfix γ]
      · have h : (t k)⁻¹ • g⁻¹ • Z = a • y⁻¹ • Z := by
          rw [smul_smul, smul_smul, hya]
          congr 1
          group
        rw [h]
        exact hIO a ha _ hZ.2
    have hmove : B.conj g (descentPoint B exp η y Z) =
        descentPoint B exp η (t k) (g⁻¹ • Z) := by
      unfold descentPoint
      rw [descent_conj_exp B hexp (hCV hZ), ← B.conj_mul]
      congr 1
      rw [hya, show (g * t k * a)⁻¹ * g = a⁻¹ * (t k)⁻¹ by group, B.conj_mul,
        hηI _ (I.inv_mem ha)]
    obtain ⟨Z', hZ', n, hn, hnZ⟩ := hcov k _ hC''
    refine ⟨⟨(k, Z'), hZ'⟩, g * n, ?_, ?_⟩
    · rw [descent_mem_map_comap_iff]
      have hnI := hIF_M k n (hNF_IF k hn)
      rw [descent_mem_map_comap_iff] at hnI
      have hgR : g ∈ j.range := by
        rw [hj]
        exact hg'.2
      exact ⟨j.range.mul_mem hgR hnI.1, M.mul_mem hg'.1 hnI.2⟩
    · simp only [ϕ]
      rw [B.conj_mul, hmove,
        hconjD (hV _ _ (hCV hZ)) (hNI (mem_rationalConjugate_iff.mp hn).2), ← hnZ,
        inv_smul_smul]

end Langlands.Endoscopy.Weighted
