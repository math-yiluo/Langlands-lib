import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.WeylPerm
import Langlands.GroupScheme.SplitExistence.TitsFinal
import Langlands.GroupScheme.SplitExistence.RootSubgroupRepresentation
import Langlands.GroupScheme.SplitExistence.SchemeGroup
import Langlands.GroupScheme.Torus.FundamentalWeightPermutation
import Langlands.Group.TitsSystemBruhat
import Langlands.Group.TitsSystemExchange

/-!
# Weyl matrices of a Chevalley group: words, Bruhat cells and braid relations

For integral Chevalley data on a finite reduced root datum and a field `K`, this module
works in the matrix group `GL_n(K)` of the data. It evaluates words in the simple Weyl
matrices `n_i`, computes their conjugation action on root matrices, and restates the Bruhat
decomposition and the disjointness of the Bruhat cells of the Tits system of the Chevalley
group. It deduces that an element of `N` conjugating every simple root group into `U⁺` lies in
the torus.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (D : ChevalleyData P b) (K : Type u) [Field K]

/-- The product of the simple Weyl matrices along a word. -/
def nword (l : List b.support) : GL (Fin D.n) K := (l.map (fun i => D.wn (K := K) i)).prod

@[simp] theorem nword_nil : nword D K [] = 1 := rfl

@[simp] theorem nword_cons (i : b.support) (l : List b.support) :
    nword D K (i :: l) = D.wn i * nword D K l := by
  simp [nword]

@[simp] theorem nword_append (l l' : List b.support) :
    nword D K (l ++ l') = nword D K l * nword D K l' := by
  simp [nword]

theorem nword_mem (l : List b.support) : nword D K l ∈ D.weylSub K := by
  induction l with
  | nil => exact (D.weylSub K).one_mem
  | cons i l ih => rw [nword_cons]; exact (D.weylSub K).mul_mem (ChevalleyData.wn_mem_weylSub i) ih

/-- Conjugation by the Weyl matrix of a word permutes the root matrices along the word, up
to a sign. -/
theorem nword_conj_x (l : List b.support) (j : J) : ∃ c : K, (c = 1 ∨ c = -1) ∧ ∀ s : K,
    nword D K l * D.x j s * (nword D K l)⁻¹ = D.x (wordPerm b l j) (c * s) := by
  induction l generalizing j with
  | nil => exact ⟨1, Or.inl rfl, fun s => by simp⟩
  | cons i l ih =>
    obtain ⟨c, hc, h⟩ := ih j
    obtain ⟨ε, hε, h'⟩ := D.wn_conj_x (K := K) i (wordPerm b l j)
    refine ⟨(ε : K) * c, ?_, fun s => ?_⟩
    · rcases hε with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
    · rw [nword_cons, wordPerm_cons, mul_inv_rev,
        show D.wn i * nword D K l * D.x j s * ((nword D K l)⁻¹ * (D.wn i)⁻¹) =
          D.wn i * (nword D K l * D.x j s * (nword D K l)⁻¹) * (D.wn i)⁻¹ by group, h, h',
        mul_assoc]
      rfl

/-! ### Bruhat cells -/

section Cells

variable [Finite J] [P.IsReduced]

open IsConcreteTits

local instance : (T' (D.borelSub K) (D.weylSub K)).Normal :=
  (D.isConcreteTits (K := K)).normal_T'

/-- An element of `N` as an element of the subgroup `N'` of `B ⊔ N`. -/
def toN' {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) : N' (D.borelSub K) (D.weylSub K) :=
  ⟨⟨n, Subgroup.mem_sup_right hn⟩, hn⟩

theorem mem_cell_toN' {n g : GL (Fin D.n) K} (hn : n ∈ D.weylSub K)
    (hg : ∃ b₁ ∈ D.borelSub K, ∃ b₂ ∈ D.borelSub K, g = b₁ * n * b₂) :
    ∃ hgΓ : g ∈ Γ (D.borelSub K) (D.weylSub K),
      (⟨g, hgΓ⟩ : Γ (D.borelSub K) (D.weylSub K)) ∈
        TitsSystem.cell (B' (D.borelSub K) (D.weylSub K)) π (π (toN' D K hn)) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hg
  have h1 : b₁ ∈ Γ (D.borelSub K) (D.weylSub K) := Subgroup.mem_sup_left hb₁
  have h2 : b₂ ∈ Γ (D.borelSub K) (D.weylSub K) := Subgroup.mem_sup_left hb₂
  have hnΓ : n ∈ Γ (D.borelSub K) (D.weylSub K) := Subgroup.mem_sup_right hn
  refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 hnΓ) h2, toN' D K hn, rfl,
    ⟨b₁, h1⟩, hb₁, ⟨b₂, h2⟩, hb₂, rfl⟩

/-- **Disjointness of Bruhat cells.** If `g ∈ B n B ∩ B m B` with `n, m ∈ N`, then
`n⁻¹ m ∈ T`. -/
theorem inv_mul_mem_torusSub_of_cells {n m g : GL (Fin D.n) K} (hn : n ∈ D.weylSub K)
    (hm : m ∈ D.weylSub K)
    (h₁ : ∃ b₁ ∈ D.borelSub K, ∃ b₂ ∈ D.borelSub K, g = b₁ * n * b₂)
    (h₂ : ∃ b₁ ∈ D.borelSub K, ∃ b₂ ∈ D.borelSub K, g = b₁ * m * b₂) :
    n⁻¹ * m ∈ D.torusSub K := by
  have hT := (D.isConcreteTits (K := K)).isTitsSystem
  obtain ⟨hgΓ, hc₁⟩ := mem_cell_toN' D K hn h₁
  obtain ⟨hgΓ', hc₂⟩ := mem_cell_toN' D K hm h₂
  have heq := hT.eq_of_mem_cell hc₁ hc₂
  have h1 : π ((toN' D K hn)⁻¹ * toN' D K hm) = 1 := by
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  rw [π_eq_one_iff] at h1
  rw [← D.borelSub_inf_weylSub]
  exact ⟨h1, (D.weylSub K).mul_mem ((D.weylSub K).inv_mem hn) hm⟩

/-- **Bruhat decomposition.** Every element of the Chevalley group lies in some `B n B`. -/
theorem exists_mem_cell {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) :
    ∃ n ∈ D.weylSub K, ∃ b₁ ∈ D.borelSub K, ∃ b₂ ∈ D.borelSub K, g = b₁ * n * b₂ := by
  have hT := (D.isConcreteTits (K := K)).isTitsSystem
  have hgΓ : g ∈ Γ (D.borelSub K) (D.weylSub K) := D.chevSub_le_sup hg
  obtain ⟨w, hw⟩ := hT.exists_mem_cell (⟨g, hgΓ⟩ : Γ (D.borelSub K) (D.weylSub K))
  obtain ⟨n, -, b₁, hb₁, b₂, hb₂, he⟩ := hw
  refine ⟨((n : Γ (D.borelSub K) (D.weylSub K)) : GL (Fin D.n) K), n.2, b₁, hb₁, b₂, hb₂, ?_⟩
  exact congrArg Subtype.val he

/-- Let `i` be a simple root and `m ∈ N` with `m⁻¹ x_i(s) m ∈ U⁺` for every `s`. Then
`C(s_i) C(w) ⊆ C(s_i w)` for the class `w` of `m`. -/
theorem mul_mem_cell_of_conj {m : GL (Fin D.n) K} (hm : m ∈ D.weylSub K) (i : b.support)
    (h : ∀ s : K, m⁻¹ * D.x i s * m ∈ D.posSub K)
    {x y : Γ (D.borelSub K) (D.weylSub K)}
    (hx : x ∈ TitsSystem.cell (B' (D.borelSub K) (D.weylSub K)) π
      (π ((D.isConcreteTits (K := K)).sN i)))
    (hy : y ∈ TitsSystem.cell (B' (D.borelSub K) (D.weylSub K)) π (π (toN' D K hm))) :
    x * y ∈ TitsSystem.cell (B' (D.borelSub K) (D.weylSub K)) π
      (π ((D.isConcreteTits (K := K)).sN i) * π (toN' D K hm)) := by
  have hTits := D.isConcreteTits (K := K)
  obtain ⟨n', hn', b₁, hb₁, b₂, hb₂, rfl⟩ := hx
  obtain ⟨m', hm', b₃, hb₃, b₄, hb₄, rfl⟩ := hy
  -- representatives
  have ht₁ : (D.wn i)⁻¹ * ((n' : Γ (D.borelSub K) (D.weylSub K)) : GL (Fin D.n) K) ∈
      D.torusSub K := by
    rw [← D.borelSub_inf_weylSub]
    exact ⟨(hTits.π_eq_π_sN_iff i n').1 hn',
      (D.weylSub K).mul_mem ((D.weylSub K).inv_mem (ChevalleyData.wn_mem_weylSub i)) n'.2⟩
  have ht₂ : m⁻¹ * ((m' : Γ (D.borelSub K) (D.weylSub K)) : GL (Fin D.n) K) ∈ D.torusSub K := by
    have h1 : π ((toN' D K hm)⁻¹ * m') = 1 := by rw [map_mul, map_inv, hm', inv_mul_cancel]
    rw [π_eq_one_iff] at h1
    rw [← D.borelSub_inf_weylSub]
    exact ⟨h1, (D.weylSub K).mul_mem ((D.weylSub K).inv_mem hm) m'.2⟩
  set t₁ := (D.wn i)⁻¹ * ((n' : Γ (D.borelSub K) (D.weylSub K)) : GL (Fin D.n) K)
  set t₂ := m⁻¹ * ((m' : Γ (D.borelSub K) (D.weylSub K)) : GL (Fin D.n) K)
  have hb₁' : ((b₁ : Γ _ _) : GL (Fin D.n) K) ∈ D.borelSub K := hb₁
  have hb₂' : ((b₂ : Γ _ _) : GL (Fin D.n) K) ∈ D.borelSub K := hb₂
  have hb₃' : ((b₃ : Γ _ _) : GL (Fin D.n) K) ∈ D.borelSub K := hb₃
  have hb₄' : ((b₄ : Γ _ _) : GL (Fin D.n) K) ∈ D.borelSub K := hb₄
  have hbB : t₁ * ((b₂ : Γ _ _) : GL (Fin D.n) K) * ((b₃ : Γ _ _) : GL (Fin D.n) K) ∈
      D.borelSub K :=
    (D.borelSub K).mul_mem ((D.borelSub K).mul_mem (D.torusSub_le_borelSub ht₁) hb₂') hb₃'
  have hiPos : b.IsPos (i : J) := RootPairing.Base.isPos_of_mem_support i.2
  obtain ⟨u', hu', t, ht, a, hdec⟩ := D.exists_borel_decomp hiPos hbB
  -- `n_i u' t n_i⁻¹ ∈ B`
  have hβ : D.wn i * (u' * t) * (D.wn i)⁻¹ ∈ D.borelSub K := by
    have h1 : D.wn i * u' * (D.wn i)⁻¹ ∈ D.borelSub K :=
      D.posSub_le_borelSub (D.posMinusSub_le_posSub i (D.wn_conj_mem_posMinusSub i hu'))
    have h2 : D.wn i * t * (D.wn i)⁻¹ ∈ D.borelSub K :=
      D.torusSub_le_borelSub (D.conj_mem_torusSub_of_mem_weylSub
        (ChevalleyData.wn_mem_weylSub i) ht)
    have : D.wn i * (u' * t) * (D.wn i)⁻¹ =
        (D.wn i * u' * (D.wn i)⁻¹) * (D.wn i * t * (D.wn i)⁻¹) := by group
    rw [this]; exact (D.borelSub K).mul_mem h1 h2
  have hγ : m⁻¹ * D.x i a * m * (t₂ * ((b₄ : Γ _ _) : GL (Fin D.n) K)) ∈ D.borelSub K :=
    (D.borelSub K).mul_mem (D.posSub_le_borelSub (h a))
      ((D.borelSub K).mul_mem (D.torusSub_le_borelSub ht₂) hb₄')
  have hnm : D.wn i * m ∈ D.weylSub K :=
    (D.weylSub K).mul_mem (ChevalleyData.wn_mem_weylSub i) hm
  obtain ⟨hgΓ, hcell⟩ := mem_cell_toN' D K hnm
    (g := (((b₁ * n' * b₂ * (b₃ * m' * b₄) : Γ (D.borelSub K) (D.weylSub K))) :
      GL (Fin D.n) K))
    ⟨((b₁ : Γ _ _) : GL (Fin D.n) K) * (D.wn i * (u' * t) * (D.wn i)⁻¹),
      (D.borelSub K).mul_mem hb₁' hβ,
      m⁻¹ * D.x i a * m * (t₂ * ((b₄ : Γ _ _) : GL (Fin D.n) K)), hγ, by
        have hn'eq : ((n' : Γ (D.borelSub K) (D.weylSub K)) : GL (Fin D.n) K) = D.wn i * t₁ := by
          rw [mul_inv_cancel_left]
        have hm'eq : ((m' : Γ (D.borelSub K) (D.weylSub K)) : GL (Fin D.n) K) = m * t₂ := by
          rw [mul_inv_cancel_left]
        simp only [Subgroup.coe_mul, hn'eq, hm'eq]
        have hdec' : t₁ * ((b₂ : Γ _ _) : GL (Fin D.n) K) * ((b₃ : Γ _ _) : GL (Fin D.n) K) =
            u' * t * D.x i a := hdec
        calc _ = ((b₁ : Γ _ _) : GL (Fin D.n) K) * D.wn i *
              (t₁ * ((b₂ : Γ _ _) : GL (Fin D.n) K) * ((b₃ : Γ _ _) : GL (Fin D.n) K)) * m *
              t₂ * ((b₄ : Γ _ _) : GL (Fin D.n) K) := by group
          _ = ((b₁ : Γ _ _) : GL (Fin D.n) K) * D.wn i * (u' * t * D.x i a) * m * t₂ *
              ((b₄ : Γ _ _) : GL (Fin D.n) K) := by rw [hdec']
          _ = _ := by group⟩
  have heq : (⟨_, hgΓ⟩ : Γ (D.borelSub K) (D.weylSub K)) = b₁ * n' * b₂ * (b₃ * m' * b₄) :=
    Subtype.ext rfl
  rw [← heq, ← map_mul]
  convert hcell using 2
  exact congrArg π (Subtype.ext (Subtype.ext rfl))

/-- An element `m ∈ N` with `m⁻¹ x_i(s) m ∈ U⁺` for every simple root `i` and every `s` lies
in `T`. -/
theorem mem_torusSub_of_forall_conj {m : GL (Fin D.n) K} (hm : m ∈ D.weylSub K)
    (h : ∀ (i : b.support) (s : K), m⁻¹ * D.x i s * m ∈ D.posSub K) : m ∈ D.torusSub K := by
  have hT := (D.isConcreteTits (K := K)).isTitsSystem
  by_contra hmT
  have hw1 : π (toN' D K hm) ≠ 1 := by
    intro h1
    rw [π_eq_one_iff] at h1
    exact hmT (by rw [← D.borelSub_inf_weylSub]; exact ⟨h1, hm⟩)
  have hS : ∀ s ∈ (D.isConcreteTits (K := K)).S, s * s = 1 := hT.mul_self
  have hgen : Subgroup.closure (D.isConcreteTits (K := K)).S = ⊤ := hT.closure_eq
  obtain ⟨s, hsS, hlen⟩ :=
    Langlands.Group.TitsSystem.exists_length_mul_left (S := (D.isConcreteTits (K := K)).S)
      hS hgen hw1
  obtain ⟨i, rfl⟩ := hsS
  obtain ⟨x, hx, y, hy, hxy⟩ := hT.exists_mul_mem_cell_self_of_length_lt
    (v := π (toN' D K hm)) ⟨i, rfl⟩ (by omega)
  have h2 := mul_mem_cell_of_conj D K hm i (h i) hx hy
  have h3 := hT.eq_of_mem_cell hxy h2
  apply hT.ne_one _ ⟨i, rfl⟩
  have := congrArg (· * (π (toN' D K hm))⁻¹) h3
  simpa using this.symm

end Cells

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
