import Langlands.Algebra.GradedAugmentation

/-! # An invariant graded complement and the action on its induced module -/

open DirectSum
open scoped TensorProduct

namespace Langlands.Algebra

universe u v w z

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  (𝒜 : ℤ → Submodule F A) [GradedAlgebra 𝒜]

private def below (k : ℤ) : Submodule F A := ⨆ i : ℤ, ⨆ _ : i < k, 𝒜 i

private theorem below_mul (k l : ℤ) : below 𝒜 k * below 𝒜 l ≤ below 𝒜 (k + l - 1) := by
  unfold below
  simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro j hj i hi
  refine Submodule.mul_le.mpr fun a ha b hb => ?_
  exact Submodule.mem_iSup_of_mem (i + j)
    (Submodule.mem_iSup_of_mem (show i + j < k + l - 1 by omega) (SetLike.mul_mem_graded ha hb))

private theorem negative_nilpotent (h₀ : 𝒜 0 = 1) (hb : ∃ d : ℤ, ∀ i < d, 𝒜 i = ⊥) :
    IsNilpotent (below 𝒜 0) := by
  have hpow (n : ℕ) : below 𝒜 0 ^ n ≤ below 𝒜 (1 - n) := by
    induction n with
    | zero =>
      rw [pow_zero, ← h₀]
      exact le_iSup_of_le 0 (le_iSup_of_le (by simp : (0 : ℤ) < 1 - (↑(0 : ℕ) : ℤ)) le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Submodule.smul_mono ih (le_refl (below 𝒜 0))).trans ?_
      convert below_mul 𝒜 (1 - n) 0 using 2
      omega
  obtain ⟨d, hd⟩ := hb
  let n := (1 - d).toNat
  refine ⟨n, le_bot_iff.mp ((hpow n).trans ?_)⟩
  exact iSup_le fun i => iSup_le fun hi => (hd i (by dsimp [n] at hi; omega)).le

/-- Projection onto degree zero is scalar-valued and multiplicative. -/
private theorem scalar_augmentation [Nontrivial A] (h₀ : 𝒜 0 = 1)
    (hpos : ∀ i > 0, 𝒜 i = ⊥) :
    ∃ ε : A →ₐ[F] F, ε.toLinearMap.ker = below 𝒜 0 := by
  let J := below 𝒜 0
  have ht (a : A) : a ∈ below 𝒜 1 := by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact zero_mem _
    | add _ _ ha hb => exact add_mem ha hb
    | @homogeneous i x =>
      by_cases hi : i < 1
      · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi x.property)
      · obtain ⟨x, hx⟩ := x
        change x ∈ below 𝒜 1
        rw [hpos i (by omega), Submodule.mem_bot] at hx
        rw [hx]
        exact zero_mem _
  have hdis (a : A) (ha : a ∈ 𝒜 0) (hj : a ∈ J) : a = 0 := by
    have hvan : J ≤ (GradedAlgebra.proj 𝒜 0).ker := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      intro x hx
      exact decompose_of_mem_ne 𝒜 hx (ne_of_lt hi)
    have hz : (decompose 𝒜 a 0 : A) = 0 := hvan hj
    rwa [decompose_of_mem_same 𝒜 ha] at hz
  have scalar (c : F) : algebraMap F A c ∈ 𝒜 0 := by
    rw [h₀]
    exact Submodule.mem_one.mpr ⟨c, rfl⟩
  have hex (a : A) : ∃ c : F, a - algebraMap F A c ∈ J := by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨e, he⟩ := hy
      exact ⟨c + e, by rw [map_add, add_sub_add_comm]; exact add_mem hc he⟩
    | @homogeneous i x =>
      obtain ⟨x, hx⟩ := x
      change ∃ c : F, x - algebraMap F A c ∈ J
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hx)
      · rw [h₀] at hx
        obtain ⟨c, hc⟩ := Submodule.mem_one.mp hx
        exact ⟨c, by rw [hc, sub_self]; exact zero_mem _⟩
      · rw [hpos i hi, Submodule.mem_bot] at hx
        exact ⟨0, by rw [hx, map_zero, sub_zero]; exact zero_mem _⟩
  choose f hf using hex
  have unique (a : A) (c : F) (hc : a - algebraMap F A c ∈ J) : f a = c := by
    apply (algebraMap F A).injective
    apply sub_eq_zero.mp
    apply hdis _ ((𝒜 0).sub_mem (scalar _) (scalar _))
    simpa only [sub_sub_sub_cancel_left] using J.sub_mem hc (hf a)
  have hone (c : F) : f (algebraMap F A c) = c := unique _ _ (by simp)
  let ε : A →ₐ[F] F :=
    { toFun := f
      map_one' := by simpa using hone 1
      map_zero' := by simpa using hone 0
      map_add' := fun a b => unique _ _ (by rw [map_add, add_sub_add_comm]; exact add_mem (hf a) (hf b))
      map_mul' := fun a b => unique _ _ (by
        have hl : J * below 𝒜 1 ≤ J := by simpa using below_mul 𝒜 0 1
        have hr : below 𝒜 1 * J ≤ J := by simpa using below_mul 𝒜 1 0
        have h := add_mem (hl (Submodule.mul_mem_mul (hf a) (ht b)))
          (hr (Submodule.mul_mem_mul (ht (algebraMap F A (f a))) (hf b)))
        rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h)
      commutes' := fun c => hone c }
  refine ⟨ε, ?_⟩
  ext a
  change f a = 0 ↔ a ∈ J
  exact ⟨fun h => by simpa [h] using hf a, fun h => unique a 0 (by simpa using h)⟩

variable {M : Type w} [AddCommGroup M] [Module F M]
  {G : Type z} [Group G] {ρ : Representation F G M}

private noncomputable def piece (D : ℤ → Submodule F M) [Decomposition D] (i : ℤ) : M →ₗ[F] M :=
  (D i).subtype.comp ((component F ℤ (fun j => D j) i).comp (decomposeLinearEquiv D).toLinearMap)

private theorem piece_same (D : ℤ → Submodule F M) [Decomposition D] {x : M} {i : ℤ}
    (hx : x ∈ D i) : piece D i x = x := decompose_of_mem_same D hx

private theorem piece_ne (D : ℤ → Submodule F M) [Decomposition D] {x : M} {i j : ℤ}
    (hx : x ∈ D i) (h : i ≠ j) : piece D j x = 0 := decompose_of_mem_ne D hx h

private theorem piece_zero (D : ℤ → Submodule F M) [Decomposition D] {x : M}
    (hx : ∀ i, piece D i x = 0) : x = 0 := by
  classical
  rw [← sum_support_decompose D x]
  exact Finset.sum_eq_zero fun i _ => hx i

/-- Split the intersection with one semisimple piece inside that piece. -/
private theorem split_piece (D N : Subrepresentation ρ)
    [Representation.IsSemisimpleRepresentation D.toRepresentation] :
    ∃ V : Submodule F M, V ≤ D.toSubmodule ∧
      (∀ g : G, V ≤ V.comap (ρ g)) ∧ Disjoint V N.toSubmodule ∧
      D.toSubmodule ≤ V ⊔ N.toSubmodule := by
  let P : Subrepresentation D.toRepresentation :=
    ⟨N.toSubmodule.comap D.toSubmodule.subtype,
     fun g _ hx => N.apply_mem_toSubmodule g hx⟩
  obtain ⟨S, hS⟩ := exists_isCompl P
  have hsc : IsCompl S.toSubmodule P.toSubmodule := by
    constructor
    · exact disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hS.symm.inf_eq_bot)
    · exact codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hS.symm.sup_eq_top)
  refine ⟨S.toSubmodule.map D.toSubmodule.subtype, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨D.toRepresentation g x, S.apply_mem_toSubmodule g hx, rfl⟩
  · refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hn
    have hz := Submodule.disjoint_def.mp hsc.disjoint x hx hn
    rw [hz, map_zero]
  · intro x hx
    have hm : (⟨x, hx⟩ : D.toSubmodule) ∈ S.toSubmodule ⊔ P.toSubmodule := by
      rw [hsc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hm
    exact Submodule.mem_sup.mpr ⟨y, ⟨y, hy, rfl⟩, z, hz, congrArg Subtype.val hyz⟩

/-- The sum of the piecewise complements is an invariant homogeneous complement. -/
private theorem split_graded (ℳ : ℤ → Subrepresentation ρ)
    [Decomposition (fun i => (ℳ i).toSubmodule)]
    (hss : ∀ i, Representation.IsSemisimpleRepresentation (ℳ i).toRepresentation)
    (N : Subrepresentation ρ) (hn : N.toSubmodule.IsHomogeneous (fun i => (ℳ i).toSubmodule)) :
    ∃ E : Subrepresentation ρ, E.toSubmodule.IsHomogeneous (fun i => (ℳ i).toSubmodule) ∧
      IsCompl E.toSubmodule N.toSubmodule := by
  let D := fun i => (ℳ i).toSubmodule
  choose V hV hv hd hc using fun i => @split_piece F _ M _ _ G _ ρ (ℳ i) N (hss i)
  let E : Subrepresentation ρ :=
    ⟨⨆ i, V i, fun g _ hx =>
      (show (⨆ i, V i) ≤ (⨆ i, V i).comap (ρ g) from
        iSup_le fun i => (hv i g).trans (Submodule.comap_mono (le_iSup V i))) hx⟩
  have hp (i : ℤ) : E.toSubmodule ≤ (V i).comap (piece D i) := by
    refine iSup_le fun j x hx => ?_
    change piece D i x ∈ V i
    by_cases hij : j = i
    · subst j
      rwa [piece_same D (hV i hx)]
    · rw [piece_ne D (hV j hx) hij]
      exact zero_mem _
  refine ⟨E, fun i _ hx => Submodule.mem_iSup_of_mem i (hp i hx), ?_⟩
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx hy => piece_zero D fun i => ?_
    exact Submodule.disjoint_def.mp (hd i) _ (hp i hx) (hn i hy)
  · apply codisjoint_iff.mpr
    apply top_unique
    rw [← (Decomposition.isInternal D).submodule_iSup_eq_top]
    exact iSup_le fun i => (hc i).trans (sup_le_sup (le_iSup V i) le_rfl)

variable [Module A M] [IsScalarTower F A M]
  (ℳ : ℤ → Subrepresentation ρ) [Decomposition (fun i => (ℳ i).toSubmodule)]

omit [GradedAlgebra 𝒜] in
/-- Augmentation multiples form a graded subspace. -/
private theorem multiples_homogeneous
    (hm : ∀ i k : ℤ, 𝒜 i • (ℳ k).toSubmodule ≤ (ℳ (i + k)).toSubmodule) :
    (below 𝒜 0 • (⊤ : Submodule F M)).IsHomogeneous (fun k => (ℳ k).toSubmodule) := by
  let D := fun i => (ℳ i).toSubmodule
  let N := below 𝒜 0 • (⊤ : Submodule F M)
  intro k
  suffices N ≤ N.comap (piece D k) from fun _ hx => this hx
  change below 𝒜 0 • (⊤ : Submodule F M) ≤ _
  rw [← (Decomposition.isInternal D).submodule_iSup_eq_top]
  unfold below
  simp only [Submodule.iSup_smul, Submodule.smul_iSup, iSup_le_iff]
  intro j i hi x hx
  change piece D k x ∈ N
  by_cases h : i + j = k
  · subst k
    rw [piece_same D (hm i j hx)]
    have hle : 𝒜 i ≤ below 𝒜 0 := le_iSup_of_le i (le_iSup (fun _ : i < 0 => 𝒜 i) hi)
    exact Submodule.smul_mono hle le_top hx
  · rw [piece_ne D (hm i j hx) h]
    exact zero_mem _

omit [GradedAlgebra 𝒜] in
private theorem multiples_invariant (σ : G →* (A ≃ₐ[F] A))
    (ha : ∀ (g : G) (i : ℤ) (a : A), a ∈ 𝒜 i → σ g a ∈ 𝒜 i)
    (hρ : ∀ (g : G) (a : A) (x : M), ρ g (a • x) = σ g a • ρ g x) (g : G) :
    below 𝒜 0 • (⊤ : Submodule F M) ≤ (below 𝒜 0 • (⊤ : Submodule F M)).comap (ρ g) := by
  have hJ : below 𝒜 0 ≤ (below 𝒜 0).comap (σ g).toLinearMap := by
    refine iSup_le fun i => iSup_le fun hi a hx => ?_
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (ha g i a hx))
  refine Submodule.smul_le.mpr fun a ha x _ => ?_
  rw [Submodule.mem_comap, hρ]
  exact Submodule.smul_mem_smul (hJ ha) Submodule.mem_top

/-- The image of each tensor degree is exactly the corresponding part of the image. -/
private theorem graded_image
    (hm : ∀ i k : ℤ, 𝒜 i • (ℳ k).toSubmodule ≤ (ℳ (i + k)).toSubmodule)
    (E : Submodule F M) (hE : E.IsHomogeneous (fun k => (ℳ k).toSubmodule))
    (μ : (A ⊗[F] E) →ₗ[A] M) (hμ : ∀ a x, μ (a ⊗ₜ[F] x) = a • (x : M)) (k : ℤ) :
    (Submodule.span F {t | ∃ (i j : ℤ) (a : A) (x : E),
        i + j = k ∧ a ∈ 𝒜 i ∧ (x : M) ∈ (ℳ j).toSubmodule ∧ t = a ⊗ₜ[F] x}).map
      (μ.restrictScalars F) = (ℳ k).toSubmodule ⊓ (μ.restrictScalars F).range := by
  classical
  let D := fun i => (ℳ i).toSubmodule
  let T := Submodule.span F {t | ∃ (i j : ℤ) (a : A) (x : E),
        i + j = k ∧ a ∈ 𝒜 i ∧ (x : M) ∈ D j ∧ t = a ⊗ₜ[F] x}
  let P := T.map (μ.restrictScalars F)
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, a, x, rfl, ha, hx, rfl⟩
    refine ⟨?_, ⟨a ⊗ₜ[F] x, rfl⟩⟩
    change μ (a ⊗ₜ[F] x) ∈ D (i+j)
    rw [hμ]
    exact hm i j (Submodule.smul_mem_smul ha hx)
  have hp (t : A ⊗[F] E) : piece D k (μ t) ∈ P := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact P.add_mem hx hy
    | tmul a x =>
      rw [hμ]
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rw [zero_smul, map_zero]; exact P.zero_mem
      | add a b ha hb => rw [add_smul, map_add]; exact P.add_mem ha hb
      | @homogeneous i a =>
        rw [← sum_support_decompose D (x : M), Finset.smul_sum, map_sum]
        refine P.sum_mem fun j _ => ?_
        let y : E := ⟨decompose D (x : M) j, hE j x.property⟩
        have hy : (y : M) ∈ D j := (decompose D (x : M) j).property
        have haz : (a : A) • (y : M) ∈ D (i+j) := hm i j (Submodule.smul_mem_smul a.property hy)
        change piece D k ((a : A) • (y : M)) ∈ P
        by_cases hij : i + j = k
        · rw [← hij, piece_same D haz]
          exact ⟨(a : A) ⊗ₜ[F] y, Submodule.subset_span ⟨i, j, a, y, hij, a.property, hy, rfl⟩,
            hμ a y⟩
        · rw [piece_ne D haz hij]
          exact P.zero_mem
  rintro _ ⟨hy, t, rfl⟩
  change μ t ∈ P
  exact piece_same D hy ▸ hp t

/-- Construct invariant generators and describe multiplication on the graded tensor product. -/
theorem gradedAugmentation : GradedAugmentationStatement.{u, v, w, z} := by
  intro F _ A _ _ _ 𝒜 _ M _ _ _ _ G _ σ ρ ℳ _ h₀ hpos hb hm ha hρ hss
  obtain ⟨ε, hε⟩ := scalar_augmentation 𝒜 h₀ hpos
  let N : Subrepresentation ρ :=
    ⟨below 𝒜 0 • (⊤ : Submodule F M), fun g _ hx => multiples_invariant 𝒜 σ ha hρ g hx⟩
  obtain ⟨E, he, hc⟩ := split_graded ℳ hss N (multiples_homogeneous 𝒜 ℳ hm)
  refine ⟨ε, E, hε, hε.symm ▸ negative_nilpotent 𝒜 h₀ hb, he, ?_, ?_⟩
  · rw [hε]
    exact hc
  intro μ hμ
  refine ⟨?_, graded_image 𝒜 ℳ hm E.toSubmodule he μ hμ⟩
  intro g t
  induction t using TensorProduct.inductionOn with
  | tmul a x => rw [TensorProduct.map_tmul, hμ, hμ, hρ]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Langlands.Algebra
