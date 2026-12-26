import Langlands.Stabilization.Descent.DescentAlignment

/-! # The common upper split component from the two projections -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Local.Weighted

namespace Alignment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G A M R L : Submodule ℝ E}

private theorem decompose (h : G ≤ A) : G ⊔ (A ⊓ Gᗮ) = A := by
  rw [inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h

private theorem slices (ha : G ≤ A) (hr : G ≤ R) :
    (A ⊓ Gᗮ) ⊔ (R ⊓ Gᗮ) = (A ⊔ R) ⊓ Gᗮ := by
  let S := (A ⊓ Gᗮ) ⊔ (R ⊓ Gᗮ)
  have h : S ≤ Gᗮ := sup_le inf_le_right inf_le_right
  have hj : S ⊔ G = A ⊔ R := by
    unfold S
    rw [sup_comm _ G, ← sup_assoc, decompose ha]
    have he := congrArg (A ⊔ ·) (decompose hr)
    rw [← sup_assoc, sup_eq_left.mpr ha] at he
    exact he
  change S = _
  rw [← hj, sup_inf_assoc_of_le G h, Submodule.inf_orthogonal_eq_bot, sup_bot_eq]

/-- For subspaces containing `G`, the complementarity condition of the stable descent
formula says exactly that `A ⊓ R = G` and `A ⊔ R = M`. -/
theorem complementary (ha : G ≤ A) (hr : G ≤ R) (hm : G ≤ M) :
    DescentComplementary G M A R ↔ A ⊓ R = G ∧ A ⊔ R = M := by
  rw [DescentComplementary, disjoint_iff, inf_inf_inf_comm, inf_idem, slices ha hr]
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · rw [← decompose (le_inf ha hr), hi, sup_bot_eq]
    · exact (decompose (ha.trans (le_sup_left : A ≤ A ⊔ R))).symm.trans
        ((congrArg (G ⊔ ·) hs).trans (decompose hm))
  · rintro ⟨hi, hs⟩
    rw [hi, hs, Submodule.inf_orthogonal_eq_bot]
    exact ⟨rfl, rfl⟩

private def pair (M R L : Submodule ℝ E) : E →ₗ[ℝ] (M ⊓ Rᗮ : Submodule ℝ E) × Lᗮ :=
  (M ⊓ Rᗮ : Submodule ℝ E).orthogonalProjectionOnto.toLinearMap.prod
    Lᗮ.orthogonalProjectionOnto.toLinearMap

private theorem first_zero (hr : R ≤ M) {x : E} (hx : x ∈ M) :
    (pair M R L x).1 = 0 ↔ x ∈ R := by
  change (M ⊓ Rᗮ : Submodule ℝ E).orthogonalProjectionOnto x = 0 ↔ _
  have h : x ∈ (Rᗮ ⊓ M)ᗮ ⊓ M ↔ x ∈ R := by
    rw [Submodule.orthogonal_inf_orthogonal_inf_of_le hr]
  rw [Submodule.mem_inf, and_iff_left hx] at h
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, inf_comm]
  exact h

private theorem second_zero (x : E) : (pair M R L x).2 = 0 ↔ x ∈ L := by
  change Lᗮ.orthogonalProjectionOnto x = 0 ↔ _
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

private theorem pair_zero (hr : R ≤ M) {x : E} (hx : x ∈ M) :
    pair M R L x = 0 ↔ x ∈ R ⊓ L := by
  rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, first_zero hr hx, second_zero, Submodule.mem_inf]

private theorem criterion (ha : G ≤ A) (ham : A ≤ M) (hr : R ≤ M) (hg : G ≤ R ⊓ L) :
    Function.Bijective (descentPair G A M R L) ↔
      A ⊓ (R ⊓ L) = G ∧ A ⊔ (R ⊓ L) = M ∧ R ⊔ L = ⊤ := by
  constructor
  · rintro ⟨hinj, hsur⟩
    refine ⟨?_, le_antisymm (sup_le ham (inf_le_left.trans hr)) ?_, top_unique ?_⟩
    · have hz : (A ⊓ (R ⊓ L)) ⊓ Gᗮ = ⊥ := by
        apply bot_unique
        rintro x ⟨⟨hx, hrl⟩, ho⟩
        let y : ↥(A ⊓ Gᗮ : Submodule ℝ E) := ⟨x, hx, ho⟩
        have hy : descentPair G A M R L y = 0 := (pair_zero hr (ham hx)).mpr hrl
        exact congrArg Subtype.val (hinj (hy.trans (map_zero _).symm))
      rw [← decompose (le_inf ha hg), hz, sup_bot_eq]
    · intro x hx
      obtain ⟨y, hy⟩ := hsur (pair M R L x)
      change pair M R L y.val = _ at hy
      have hk := (pair_zero (L := L) hr (M.sub_mem hx (ham y.property.1))).mp
        (by rw [map_sub, hy, sub_self])
      exact Submodule.mem_sup.mpr ⟨y.val, y.property.1, x - y.val, hk, by abel⟩
    · intro x _
      obtain ⟨y, hy⟩ := hsur (0, (pair M R L x).2)
      change pair M R L y.val = _ at hy
      have hyR := (first_zero (L := L) hr (ham y.property.1)).mp (congrArg Prod.fst hy)
      have hz := (second_zero (M := M) (R := R) (L := L) (x - y.val)).mp
        (by rw [map_sub, hy, Prod.snd_sub, sub_self])
      exact Submodule.mem_sup.mpr ⟨y.val, hyR, x - y.val, hz, by abel⟩
  · rintro ⟨hker, hsum, htop⟩
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hrl := (pair_zero (L := L) hr (ham x.property.1)).mp hx
      have hxg : x.val ∈ G := hker ▸ (show x.val ∈ A ⊓ (R ⊓ L) from ⟨x.property.1, hrl⟩)
      exact Subtype.ext (Submodule.disjoint_def.mp G.orthogonal_disjoint _ hxg x.property.2)
    · rintro ⟨b, c⟩
      obtain ⟨r, hr', l, hl', he⟩ := Submodule.mem_sup.mp
        (show c.val - b.val ∈ R ⊔ L by rw [htop]; exact Submodule.mem_top)
      have hx : b.val + r ∈ M := M.add_mem b.property.1 (hr hr')
      obtain ⟨a, ha', z, hz, he'⟩ := Submodule.mem_sup.mp (hsum.symm ▸ hx : b.val + r ∈ A ⊔ (R ⊓ L))
      obtain ⟨g, hg', y, hy, hgy⟩ := Submodule.mem_sup.mp
        (show a ∈ G ⊔ (A ⊓ Gᗮ) by rw [decompose ha]; exact ha')
      have h1 : pair M R L y = pair M R L (b.val + r) := by
        rw [← he', ← hgy, map_add, map_add, (pair_zero hr (ham (ha hg'))).mpr (hg hg'),
          (pair_zero hr (hr hz.1)).mpr hz, zero_add, add_zero]
      refine ⟨⟨y, hy⟩, show pair M R L y = (b, c) from ?_⟩
      rw [h1]
      apply Prod.ext
      · rw [map_add, Prod.fst_add, (first_zero hr (hr hr')).mpr hr', add_zero]
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self b
      · have h2 : b.val + r + l = c.val := by rw [add_assoc, he]; abel
        have h3 := congrArg (fun x => (pair M R L x).2) h2
        simp only [map_add, Prod.snd_add, (second_zero l).mpr hl', add_zero] at h3
        rw [map_add, Prod.snd_add]
        exact h3.trans (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self c)

end Alignment

/-- The two decompositions hold precisely at the intersection, in the isomorphism case. -/
theorem descentAlignment : DescentAlignmentStatement := by
  intro E _ _ _ G A M R L ha ham hr hg
  have h := Alignment.criterion ha ham hr hg
  refine ⟨h, fun Z hz hzl => ?_⟩
  rw [Alignment.complementary ha hz (ha.trans ham),
    Alignment.complementary (hzl.trans inf_le_left) (hzl.trans inf_le_right) le_top, h]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    subst Z
    exact ⟨⟨h₁, h₂, h₄⟩, rfl⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, rfl, h₃⟩

end Langlands.Stabilization.Descent
