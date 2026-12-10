import Langlands.Analysis.SeveralComplex.CartanCube.GlueGens

/-! # Gluing combinations across a cut

`inSpan_union`: let `X'`, `X''` be subsets of a complex normed space with the additive Cousin
property, `F` a sheaf of modules over the holomorphic functions, `ν` finitely many sections of
`F` over an open set `U` and `s` a section over `U`. If `s` is a combination of `ν` near `X'` and
near `X''`, the relation sheaf of `ν` has generators near `X' ∪ X''` and satisfies `HasSyz` near
`X' ∩ X''`, then `s` is a combination of `ν` near `X' ∪ X''`.

Proof (Cartan): write `s = ∑ a'ᵢ νᵢ` near `X'` and `s = ∑ a''ᵢ νᵢ` near `X''`. Near `X' ∩ X''` the
difference `a' - a''` is a relation, hence a combination `∑ bₗ ρₗ` of the generators `ρ` of the
relation sheaf. The Cousin property splits `b = b' - b''` with `b'` near `X'` and `b''` near
`X''`; the coefficient vectors `a' - ∑ b'ₗ ρₗ` and `a'' - ∑ b''ₗ ρₗ` agree near `X' ∩ X''`, glue,
and still express `s`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace

section Aux

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X}

/-- Correcting the coefficients of a combination by relations does not change it. -/
lemma res_eq_sum_sub_rel (F : CSheaf 𝒪) {U W R V : Opens X} {m L : ℕ} (ν : Fin m → F.M U)
    (s : F.M U) (hWU : W ≤ U) (hVW : V ≤ W) (hVR : V ≤ R) (a : Fin m → 𝒪.sec W)
    (ha : F.res hWU s = ∑ i, a i • F.res hWU (ν i)) (ρ : Fin L → (rel F ν).M R)
    (β : Fin L → 𝒪.sec V) :
    F.res (hVW.trans hWU) s = ∑ i, (𝒪.resAlg hVW (a i) -
      ∑ l, β l * 𝒪.resAlg hVR (relVal F ν R (ρ l) i)) • F.res (hVW.trans hWU) (ν i) := by
  have h1 := congrArg (F.res hVW) ha
  rw [F.res_res, CSheaf.res_sum_smul] at h1
  simp only [F.res_res] at h1
  have hrel : ∀ l, ∑ i, 𝒪.resAlg hVR (relVal F ν R (ρ l) i) • F.res (hVW.trans hWU) (ν i) = 0 :=
    fun l => relVal_mem F ν R (ρ l) V hVR (hVW.trans hWU)
  have h2 : ∑ i, (∑ l, β l * 𝒪.resAlg hVR (relVal F ν R (ρ l) i)) •
      F.res (hVW.trans hWU) (ν i) = 0 := by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hrel, smul_zero, Finset.sum_const_zero]
  rw [h1]
  simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_zero]

end Aux

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Combinations near `X'` and near `X''` glue to a combination near `X' ∪ X''`. -/
theorem inSpan_union {X' X'' : Set E} (hC : CousinPair X' X'') {F : CSheaf (stdHol E)}
    {U : Opens E} {m : ℕ} {ν : Fin m → F.M U} {s : F.M U}
    (h' : InSpan F ν s X') (h'' : InSpan F ν s X'')
    (hG : HasGens (rel F ν) (X' ∪ X'')) (hS : HasSyz (rel F ν) (X' ∩ X'')) :
    InSpan F ν s (X' ∪ X'') := by
  obtain ⟨W', hW', hX'W', a', ha'⟩ := h'
  obtain ⟨W'', hW'', hX''W'', a'', ha''⟩ := h''
  obtain ⟨R, hXR, L, ρ, hρ⟩ := hG
  have hW₀U : W' ⊓ W'' ≤ U := inf_le_left.trans hW'
  -- the difference of the coefficient vectors is a relation near `X' ∩ X''`
  let d : Fin m → (stdHol E).sec (W' ⊓ W'') := fun i =>
    (stdHol E).resAlg inf_le_left (a' i) - (stdHol E).resAlg inf_le_right (a'' i)
  have hd : d ∈ relSub F ν (W' ⊓ W'') := by
    rw [mem_relSub_iff F ν hW₀U]
    have e' := congrArg (F.res (inf_le_left : W' ⊓ W'' ≤ W')) ha'
    have e'' := congrArg (F.res (inf_le_right : W' ⊓ W'' ≤ W'')) ha''
    rw [F.res_res, CSheaf.res_sum_smul] at e' e''
    simp only [F.res_res] at e' e''
    simp only [d, sub_smul, Finset.sum_sub_distrib]
    rw [← e', ← e'', sub_self]
  have hSRW : X' ∩ X'' ⊆ (R ⊓ (W' ⊓ W'') : Opens E) :=
    fun z hz => ⟨hXR (Or.inl hz.1), hX'W' hz.1, hX''W'' hz.2⟩
  obtain ⟨W₁, hW₁, hSW₁, b, hb⟩ := hS.inSpan hSRW (hρ.resT inf_le_left)
    ((rel F ν).res inf_le_right (relMk F ν d hd))
  rw [rel_eq_sum_iff] at hb
  simp only [relVal_res_apply, relVal_relMk, CSheaf.resT_apply,
    HolStructure.resAlg_resAlg] at hb
  -- the Cousin splitting of the coefficients `b`
  obtain ⟨U'₁, U''₁, hU, hX'₁, hX''₁, b', b'', hbb⟩ := hC.sections W₁ hSW₁ b
  let V' : Opens E := W' ⊓ R ⊓ U'₁
  let V'' : Opens E := W'' ⊓ R ⊓ U''₁
  have hV'W : V' ≤ W' := inf_le_left.trans inf_le_left
  have hV'R : V' ≤ R := inf_le_left.trans inf_le_right
  have hV'1 : V' ≤ U'₁ := inf_le_right
  have hV''W : V'' ≤ W'' := inf_le_left.trans inf_le_left
  have hV''R : V'' ≤ R := inf_le_left.trans inf_le_right
  have hV''1 : V'' ≤ U''₁ := inf_le_right
  let c' : (free (stdHol E) m).M V' := fun i => (stdHol E).resAlg hV'W (a' i) -
    ∑ l, (stdHol E).resAlg hV'1 (b' l) * (stdHol E).resAlg hV'R (relVal F ν R (ρ l) i)
  let c'' : (free (stdHol E) m).M V'' := fun i => (stdHol E).resAlg hV''W (a'' i) -
    ∑ l, (stdHol E).resAlg hV''1 (b'' l) * (stdHol E).resAlg hV''R (relVal F ν R (ρ l) i)
  have hagree : (free (stdHol E) m).res (inf_le_left : V' ⊓ V'' ≤ V') c' =
      (free (stdHol E) m).res (inf_le_right : V' ⊓ V'' ≤ V'') c'' := by
    funext j
    have hV₁ : V' ⊓ V'' ≤ U'₁ ⊓ U''₁ := fun z hz => ⟨hV'1 hz.1, hV''1 hz.2⟩
    have hVW₁ : V' ⊓ V'' ≤ W₁ := hV₁.trans hU
    have hbV := congrArg ((stdHol E).resAlg hVW₁) (hb j)
    simp only [map_sum, map_mul, HolStructure.resAlg_resAlg] at hbV
    have hbbV : ∀ l, (stdHol E).resAlg hVW₁ (b l) =
        (stdHol E).resAlg (hV₁.trans inf_le_left) (b' l) -
          (stdHol E).resAlg (hV₁.trans inf_le_right) (b'' l) := by
      intro l
      have := congrArg ((stdHol E).resAlg hV₁) (hbb l)
      simpa only [map_sub, HolStructure.resAlg_resAlg] using this
    show (stdHol E).resAlg (inf_le_left : V' ⊓ V'' ≤ V') (c' j) =
      (stdHol E).resAlg (inf_le_right : V' ⊓ V'' ≤ V'') (c'' j)
    simp only [c', c'', map_sub, map_sum, map_mul, HolStructure.resAlg_resAlg]
    simp only [d, map_sub, HolStructure.resAlg_resAlg] at hbV
    simp only [hbbV, sub_mul, Finset.sum_sub_distrib] at hbV
    linear_combination hbV
  obtain ⟨c, hc', hc''⟩ := (free (stdHol E) m).exists_glue₂ c' c'' hagree
  have hVU : V' ⊔ V'' ≤ U := sup_le (hV'W.trans hW') (hV''W.trans hW'')
  refine ⟨V' ⊔ V'', hVU, ?_, c, ?_⟩
  · rintro z (hz | hz)
    · exact Opens.mem_sup.2 (Or.inl ⟨⟨hX'W' hz, hXR (Or.inl hz)⟩, hX'₁ hz⟩)
    · exact Opens.mem_sup.2 (Or.inr ⟨⟨hX''W'' hz, hXR (Or.inr hz)⟩, hX''₁ hz⟩)
  · refine F.ext_of_local _ _ fun x hx => ?_
    rcases Opens.mem_sup.1 hx with hx | hx
    · refine ⟨V', le_sup_left, hx, ?_⟩
      rw [F.res_res, CSheaf.res_sum_smul]
      simp only [F.res_res]
      rw [res_eq_sum_sub_rel F ν s hW' hV'W hV'R a' ha' ρ
        (fun l => (stdHol E).resAlg hV'1 (b' l))]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (congrFun hc' i).symm
    · refine ⟨V'', le_sup_right, hx, ?_⟩
      rw [F.res_res, CSheaf.res_sum_smul]
      simp only [F.res_res]
      rw [res_eq_sum_sub_rel F ν s hW'' hV''W hV''R a'' ha'' ρ
        (fun l => (stdHol E).resAlg hV''1 (b'' l))]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (congrFun hc'' i).symm

end Langlands.Analysis.SeveralComplex.CartanCube
