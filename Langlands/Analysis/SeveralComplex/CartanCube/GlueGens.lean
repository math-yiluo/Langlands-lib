import Langlands.Analysis.SeveralComplex.CartanCube.EngineDefs
import Langlands.Analysis.SeveralComplex.CartanCube.StdHol

/-! # Gluing generators across a cut

`hasGens_union`: let `X'`, `X''` be subsets of a complex normed space with the additive Cousin
property and the splitting property, and let `F` be a sheaf of modules over the holomorphic
functions. If `F` has finitely many generators near `X'` and near `X''`, and `HasSyz F (X' ∩ X'')`
holds, then `F` has finitely many generators near `X' ∪ X''`.

The proof is Cartan's. After padding with zero sections, the generators are families `s'`, `s''`
indexed by one finite type, and near `X' ∩ X''` they are related by `s'' = s' A` and
`s' = s'' B`. The splitting property gives `B''` near `X''` and invertible `E'` near `X'`, `E''`
near `X''` with `1 + A (B'' - B) = E' E''`, and the Cousin property splits `E'⁻¹ A = Y' - Y''`.
With the block matrices
`C' = [[E', E' Y'], [0, 1]]` and `C'' = [[E'', -Y''], [0, 1]]`, the product
`C' C'' = [[1 + A (B'' - B), A], [0, 1]]` carries `σ' = (s', 0)` to `σ'' = (s'' B'', s'')`. Hence the
families `σ' C'` near `X'` and `σ'' C''⁻¹` near `X''` agree near `X' ∩ X''`, both generate (as the
invertible matrices `C'`, `C''` can be undone), and they glue to generators near `X' ∪ X''`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace Matrix

section Aux

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X}

@[simp] lemma map_resAlg_map_resAlg {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) {m n : Type*}
    (M : Matrix m n (𝒪.sec U)) :
    (M.map (𝒪.resAlg h₁)).map (𝒪.resAlg h₂) = M.map (𝒪.resAlg (h₂.trans h₁)) := rfl

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B)

@[simp] lemma algHom_map_mul {m n o : Type*} [Fintype n] (M : Matrix m n A) (N : Matrix n o A) :
    (M * N).map f = M.map f * N.map f :=
  Matrix.map_mul (f := (f : A →+* B))

@[simp] lemma algHom_map_one {n : Type*} [DecidableEq n] : (1 : Matrix n n A).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

@[simp] lemma algHom_map_zero {m n : Type*} : (0 : Matrix m n A).map f = 0 :=
  Matrix.map_zero f (map_zero f)

@[simp] lemma algHom_map_add {m n : Type*} (M N : Matrix m n A) :
    (M + N).map f = M.map f + N.map f :=
  Matrix.map_add f (map_add f) M N

@[simp] lemma algHom_map_sub {m n : Type*} (M N : Matrix m n A) :
    (M - N).map f = M.map f - N.map f :=
  Matrix.map_sub f (map_sub f) M N

@[simp] lemma algHom_map_neg {m n : Type*} (M : Matrix m n A) : (-M).map f = -M.map f :=
  Matrix.map_neg f (map_neg f) M

lemma CSheaf.resT_sumElim (F : CSheaf 𝒪) {U V : Opens X} (h : V ≤ U) {ι κ : Type}
    (a : ι → F.M U) (b : κ → F.M U) :
    F.resT h (Sum.elim a b) = Sum.elim (F.resT h a) (F.resT h b) := by
  funext k
  cases k <;> rfl

lemma CSheaf.resT_zero (F : CSheaf 𝒪) {U V : Opens X} (h : V ≤ U) {ι : Type} :
    F.resT h (0 : ι → F.M U) = 0 := by
  funext i
  simp

/-- If a subfamily of a family generates, the family generates. -/
lemma Generates.of_comp {F : CSheaf 𝒪} {U : Opens X} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {ν : ι → F.M U} (e : κ → ι) (h : Generates F (ν ∘ e)) : Generates F ν :=
  h.of_comb (fun j k => if j = e k then 1 else 0) (by
    funext k
    simp [CSheaf.tupMul, ite_smul])

end Aux

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The gluing step for generating families with the same finite index type. -/
theorem glue_gens_core {X' X'' : Set E} (hC : CousinPair X' X'') (hSp : SplitPair X' X'')
    {F : CSheaf (stdHol E)} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U₁ U₂ W : Opens E} (hX'U₁ : X' ⊆ U₁) (hX''U₂ : X'' ⊆ U₂) (hSW : X' ∩ X'' ⊆ W)
    (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂)
    {s' : ι → F.M U₁} {s'' : ι → F.M U₂} (hs' : Generates F s') (hs'' : Generates F s'')
    (A B : Matrix ι ι ((stdHol E).sec W))
    (hA : F.resT hW₂ s'' = F.tupMul (F.resT hW₁ s') A)
    (hB : F.resT hW₁ s' = F.tupMul (F.resT hW₂ s'') B) :
    ∃ U : Opens E, X' ∪ X'' ⊆ U ∧ ∃ τ : ι ⊕ ι → F.M U, Generates F τ := by
  obtain ⟨U'₁, U''₁, hU₁, hX'₁, hX''₁, B', E'', E''i, E', E'i, hE'1, hE'2, hE''1, hE''2,
    hsplit⟩ := hSp.sections W hSW A B
  obtain ⟨U'₂, U''₂, hU₂, hX'₂, hX''₂, Y', Y'', hcous⟩ :=
    hC.matrices (U'₁ ⊓ U''₁) (fun z hz => ⟨hX'₁ hz.1, hX''₁ hz.2⟩)
      (E'i.map ((stdHol E).resAlg inf_le_left) * A.map ((stdHol E).resAlg hU₁))
  -- the two open sets
  let V' : Opens E := U₁ ⊓ U'₁ ⊓ U'₂
  let V'' : Opens E := U₂ ⊓ U''₁ ⊓ U''₂
  have hV'1 : V' ≤ U₁ := inf_le_left.trans inf_le_left
  have hV'E : V' ≤ U'₁ := inf_le_left.trans inf_le_right
  have hV'Y : V' ≤ U'₂ := inf_le_right
  have hV''2 : V'' ≤ U₂ := inf_le_left.trans inf_le_left
  have hV''E : V'' ≤ U''₁ := inf_le_left.trans inf_le_right
  have hV''Y : V'' ≤ U''₂ := inf_le_right
  -- the block matrices over `V'`
  let C' : Matrix (ι ⊕ ι) (ι ⊕ ι) ((stdHol E).sec V') :=
    fromBlocks (E'.map ((stdHol E).resAlg hV'E)) (E'.map ((stdHol E).resAlg hV'E) * Y'.map ((stdHol E).resAlg hV'Y)) 0 1
  let C'i : Matrix (ι ⊕ ι) (ι ⊕ ι) ((stdHol E).sec V') :=
    fromBlocks (E'i.map ((stdHol E).resAlg hV'E)) (-Y'.map ((stdHol E).resAlg hV'Y)) 0 1
  have hrE'1 : E'.map ((stdHol E).resAlg hV'E) * E'i.map ((stdHol E).resAlg hV'E) = 1 := by
    rw [← algHom_map_mul, hE'1, algHom_map_one]
  have hrE'2 : E'i.map ((stdHol E).resAlg hV'E) * E'.map ((stdHol E).resAlg hV'E) = 1 := by
    rw [← algHom_map_mul, hE'2, algHom_map_one]
  have hC'C'i : C' * C'i = 1 := by
    simp only [C', C'i, fromBlocks_multiply, hrE'1, Matrix.mul_neg, neg_zero, Matrix.mul_zero,
      Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel, fromBlocks_one]
  have hC'iC' : C'i * C' = 1 := by
    simp only [C', C'i, fromBlocks_multiply, hrE'2, ← Matrix.mul_assoc, Matrix.one_mul,
      Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, add_neg_cancel,
      fromBlocks_one]
  -- the block matrices over `V''`
  let C'' : Matrix (ι ⊕ ι) (ι ⊕ ι) ((stdHol E).sec V'') :=
    fromBlocks (E''.map ((stdHol E).resAlg hV''E)) (-Y''.map ((stdHol E).resAlg hV''Y)) 0 1
  let C''i : Matrix (ι ⊕ ι) (ι ⊕ ι) ((stdHol E).sec V'') :=
    fromBlocks (E''i.map ((stdHol E).resAlg hV''E))
      (E''i.map ((stdHol E).resAlg hV''E) * Y''.map ((stdHol E).resAlg hV''Y)) 0 1
  have hrE''1 : E''.map ((stdHol E).resAlg hV''E) * E''i.map ((stdHol E).resAlg hV''E) = 1 := by
    rw [← algHom_map_mul, hE''1, algHom_map_one]
  have hrE''2 : E''i.map ((stdHol E).resAlg hV''E) * E''.map ((stdHol E).resAlg hV''E) = 1 := by
    rw [← algHom_map_mul, hE''2, algHom_map_one]
  have hC''C''i : C'' * C''i = 1 := by
    simp only [C'', C''i, fromBlocks_multiply, ← Matrix.mul_assoc, hrE''1, Matrix.one_mul,
      Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, add_neg_cancel,
      fromBlocks_one]
  have hC''iC'' : C''i * C'' = 1 := by
    simp only [C'', C''i, fromBlocks_multiply, hrE''2, Matrix.mul_neg, neg_zero, Matrix.mul_zero,
      Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel, fromBlocks_one]
  -- the families
  let σ' : ι ⊕ ι → F.M V' := Sum.elim (F.resT hV'1 s') 0
  let σ'' : ι ⊕ ι → F.M V'' :=
    Sum.elim (F.tupMul (F.resT hV''2 s'') (B'.map ((stdHol E).resAlg hV''E))) (F.resT hV''2 s'')
  have hσ' : Generates F σ' := Generates.of_comp Sum.inl (hs'.resT hV'1)
  have hσ'' : Generates F σ'' := Generates.of_comp Sum.inr (hs''.resT hV''2)
  have hτ' : Generates F (F.tupMul σ' C') :=
    hσ'.of_comb C'i (by rw [CSheaf.tupMul_mul, hC'C'i, CSheaf.tupMul_one])
  have hτ'' : Generates F (F.tupMul σ'' C''i) :=
    hσ''.of_comb C'' (by rw [CSheaf.tupMul_mul, hC''iC'', CSheaf.tupMul_one])
  -- agreement on the overlap
  have hp' : V' ⊓ V'' ≤ V' := inf_le_left
  have hp'' : V' ⊓ V'' ≤ V'' := inf_le_right
  have hVW : V' ⊓ V'' ≤ W := fun z hz => hU₁ ⟨hV'E hz.1, hV''E hz.2⟩
  have hV₂ : V' ⊓ V'' ≤ U'₂ ⊓ U''₂ := fun z hz => ⟨hV'Y hz.1, hV''Y hz.2⟩
  have hV₁ : V' ⊓ V'' ≤ U'₁ ⊓ U''₁ := fun z hz => ⟨hV'E hz.1, hV''E hz.2⟩
  have fsplit := congrArg (fun M => M.map ((stdHol E).resAlg hV₁)) hsplit
  simp only [AlgHom.mapMatrix_apply, algHom_map_add, algHom_map_one, algHom_map_mul,
    algHom_map_sub, map_resAlg_map_resAlg] at fsplit
  have fcous := congrArg (fun M => M.map ((stdHol E).resAlg hV₂)) hcous
  simp only [algHom_map_sub, algHom_map_mul, map_resAlg_map_resAlg] at fcous
  have fE' : E'.map ((stdHol E).resAlg (hp'.trans hV'E)) * E'i.map ((stdHol E).resAlg (hp'.trans hV'E)) = 1 := by
    rw [← algHom_map_mul, hE'1, algHom_map_one]
  have hA' := congrArg (F.resT hVW) hA
  rw [CSheaf.resT_tupMul, CSheaf.resT_resT, CSheaf.resT_resT] at hA'
  have hB' := congrArg (F.resT hVW) hB
  rw [CSheaf.resT_tupMul, CSheaf.resT_resT, CSheaf.resT_resT] at hB'
  have hprod : C'.map ((stdHol E).resAlg hp') * C''.map ((stdHol E).resAlg hp'') =
      fromBlocks (1 + A.map ((stdHol E).resAlg hVW) *
        (B'.map ((stdHol E).resAlg (hp''.trans hV''E)) - B.map ((stdHol E).resAlg hVW)))
        (A.map ((stdHol E).resAlg hVW)) 0 1 := by
    simp only [C', C'', fromBlocks_map, algHom_map_mul, algHom_map_neg, algHom_map_zero,
      algHom_map_one, map_resAlg_map_resAlg, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, neg_zero]
    congr 1
    · exact fsplit.symm
    · rw [neg_add_eq_sub, ← Matrix.mul_sub, ← fcous, ← Matrix.mul_assoc, fE', Matrix.one_mul]
  have hσ''σ' : F.resT hp'' σ'' =
      F.tupMul (F.resT hp' σ') (C'.map ((stdHol E).resAlg hp') * C''.map ((stdHol E).resAlg hp'')) := by
    rw [hprod]
    simp only [σ', σ'', CSheaf.resT_sumElim, CSheaf.resT_zero, CSheaf.resT_resT,
      CSheaf.resT_tupMul, CSheaf.tupMul_sumElim_fromBlocks, CSheaf.tupMul_zero_left, add_zero,
      CSheaf.tupMul_add, CSheaf.tupMul_one, ← CSheaf.tupMul_mul, CSheaf.tupMul_sub,
      map_resAlg_map_resAlg]
    rw [← hA', ← hB']
    congr 1
    abel
  have hagree : F.resT hp' (F.tupMul σ' C') = F.resT hp'' (F.tupMul σ'' C''i) := by
    rw [CSheaf.resT_tupMul, CSheaf.resT_tupMul, hσ''σ', CSheaf.tupMul_mul, Matrix.mul_assoc,
      ← algHom_map_mul, hC''C''i, algHom_map_one, Matrix.mul_one]
  obtain ⟨τ, hτ'eq, hτ''eq⟩ := F.exists_glueT₂ _ _ hagree
  refine ⟨V' ⊔ V'', fun z hz => ?_, τ, Generates.of_sup (hτ'eq ▸ hτ') (hτ''eq ▸ hτ'')⟩
  rcases hz with hz | hz
  · exact Opens.mem_sup.2 (Or.inl ⟨⟨hX'U₁ hz, hX'₁ hz⟩, hX'₂ hz⟩)
  · exact Opens.mem_sup.2 (Or.inr ⟨⟨hX''U₂ hz, hX''₁ hz⟩, hX''₂ hz⟩)

/-- Generators near `X'` and near `X''` glue to generators near `X' ∪ X''`, when `X'`, `X''` have
the Cousin and splitting properties and `HasSyz` holds near `X' ∩ X''`. -/
theorem hasGens_union {X' X'' : Set E} (hC : CousinPair X' X'') (hSp : SplitPair X' X'')
    {F : CSheaf (stdHol E)} (h' : HasGens F X') (h'' : HasGens F X'')
    (hS : HasSyz F (X' ∩ X'')) : HasGens F (X' ∪ X'') := by
  classical
  obtain ⟨U₁, hX'U₁, n', s'₀, hs'₀⟩ := h'
  obtain ⟨U₂, hX''U₂, n'', s''₀, hs''₀⟩ := h''
  let s' : Unit ⊕ (Fin n' ⊕ Fin n'') → F.M U₁ := Sum.elim 0 (Sum.elim s'₀ 0)
  let s'' : Unit ⊕ (Fin n' ⊕ Fin n'') → F.M U₂ := Sum.elim 0 (Sum.elim 0 s''₀)
  have hs' : Generates F s' := Generates.of_comp (fun k => Sum.inr (Sum.inl k)) hs'₀
  have hs'' : Generates F s'' := Generates.of_comp (fun k => Sum.inr (Sum.inr k)) hs''₀
  have hSU : X' ∩ X'' ⊆ (U₁ ⊓ U₂ : Opens E) := fun z hz => ⟨hX'U₁ hz.1, hX''U₂ hz.2⟩
  obtain ⟨WA, hWA, hSWA, A, hA⟩ :=
    hS.tuple hSU (hs'.resT inf_le_left) (F.resT inf_le_right s'')
  obtain ⟨WB, hWB, hSWB, B, hB⟩ :=
    hS.tuple hSU (hs''.resT inf_le_right) (F.resT inf_le_left s')
  have hW₁ : WA ⊓ WB ≤ U₁ := inf_le_left.trans (hWA.trans inf_le_left)
  have hW₂ : WA ⊓ WB ≤ U₂ := inf_le_left.trans (hWA.trans inf_le_right)
  have hA' : F.resT hW₂ s'' =
      F.tupMul (F.resT hW₁ s') (A.map ((stdHol E).resAlg inf_le_left)) := by
    have := congrArg (F.resT (inf_le_left : WA ⊓ WB ≤ WA)) hA
    simpa only [CSheaf.resT_tupMul, CSheaf.resT_resT] using this
  have hB' : F.resT hW₁ s' =
      F.tupMul (F.resT hW₂ s'') (B.map ((stdHol E).resAlg inf_le_right)) := by
    have := congrArg (F.resT (inf_le_right : WA ⊓ WB ≤ WB)) hB
    simpa only [CSheaf.resT_tupMul, CSheaf.resT_resT] using this
  obtain ⟨U, hU, τ, hτ⟩ := glue_gens_core (W := WA ⊓ WB) hC hSp hX'U₁ hX''U₂
    (fun z hz => ⟨hSWA hz, hSWB hz⟩) hW₁ hW₂ hs' hs'' _ _ hA' hB'
  exact ⟨U, hU, _, τ ∘ (Fintype.equivFin _).symm, hτ.comp_equiv _⟩

end Langlands.Analysis.SeveralComplex.CartanCube
