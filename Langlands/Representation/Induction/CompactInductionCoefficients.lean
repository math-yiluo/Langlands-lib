import Langlands.Representation.Induction.CarayolSupport
import Langlands.AllField.Group.GL.BlockIwahoriBasis
import Langlands.Group.GL.OneBlockShape

/-!
# Coefficients of admissible compact inductions

Let `H` be an open subgroup of a topological group `G` and `Λ` a representation of `H`. If
`π = c-Ind_H^G Λ` is admissible, then for a compact open subgroup `K` the space `π^K` is finite
dimensional, so its functions are supported in finitely many cosets `H c` (`exists_finite_fixed`).
A smooth functional `ℓ` fixed by `K` satisfies `ℓ = ℓ ∘ e_K` with `e_K` the `K`-average
(`exists_fixed_average`). Hence `ℓ (π g v) ≠ 0` forces `g ∈ K c⁻¹ H c'` with `H c` in the
support of `π^K` and `H c'` in the support of `v` (`exists_eq_of_apply_ne_zero`).

For `G = GL_n(F)` and `H` meeting `{g : |det g| = 1}` in a compact set, every such coefficient
restricted to `{g : |det g| = 1}` therefore has compact support
(`hasCompactSupport_determinantUnit_coefficient`). The Library uses this support computation to
prove the supercuspidality in Bushnell–Kutzko 1993, (6.2.2). Bushnell and Kutzko obtain it from
Carayol 1984, Proposition 1.5, whose cuspidality comes from admissibility and from the
coefficients of the inducing representation extended by zero (Carayol 1984, §1, (1.3)).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Induction

universe uG uV uF

section General

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) {V : Type uV} [AddCommGroup V] [Module ℂ V] (Λ : Representation ℂ H V)

/-- Averaging a compactly induced function over a compact open subgroup `K`. The average is
`K`-fixed, has the same value under every `K`-invariant functional, and is supported in
`supp(f) K`. -/
theorem exists_fixed_average {K : Subgroup G} (hKc : IsCompact (K : Set G)) (ℓ : Module.Dual ℂ (CompactFunctions H Λ))
    (hℓ : ∀ k ∈ K, ∀ u, ℓ (compactInduced H Λ k u) = ℓ u) (f : CompactFunctions H Λ) :
    ∃ f' ∈ fixedVectors (compactInduced H Λ) K, ℓ f' = ℓ f ∧
      ∀ x, eval H Λ f'.1 x ≠ 0 → ∃ k ∈ K, eval H Λ f.1 (x * k) ≠ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let π := compactInduced H Λ
  obtain ⟨O, hO⟩ := compactInduced_smooth H Λ f
  let N : Subgroup K := O.toSubgroup.comap K.subtype
  have hN : IsOpen (N : Set K) := O.isOpen.preimage continuous_subtype_val
  let α := Representation.trivial ℂ K ℂ
  let β := π.comp K.subtype
  let L : ℂ →ₗ[ℂ] CompactFunctions H Λ := LinearMap.toSpanSingleton ℂ _ f
  have hL : ∀ m ∈ N, ∀ w, L (α m w) = β m (L w) := by
    intro m hm w
    change w • f = π m (w • f)
    rw [map_smul]
    exact congrArg (w • ·) (hO ⟨m, hm⟩).symm
  obtain ⟨A, hAX, hAP⟩ := Carayol.exists_average α β N hN L hL
  refine ⟨A 1, ?_, ?_, ?_⟩
  · intro k
    have h := Representation.IntertwiningMap.isIntertwining (ρ := α) (σ := β) A k 1
    change A 1 = β k (A 1) at h
    exact h.symm
  · let γ := Representation.trivial ℂ K ℂ
    let P : Representation.IntertwiningMap β γ :=
      ℓ.intertwiningMap_of_isIntertwiningMap β γ (fun k u => hℓ k k.2 u)
    have h := hAP γ P (fun _ _ => rfl) 1
    change ℓ (A 1) = ℓ ((1 : ℂ) • f) at h
    rwa [one_smul] at h
  · let X : Submodule ℂ (CompactFunctions H Λ) :=
      { carrier := {u | ∀ x, eval H Λ u.1 x ≠ 0 → ∃ k ∈ K, eval H Λ f.1 (x * k) ≠ 0}
        add_mem' := by
          intro a b ha hb x hx
          change eval H Λ a.1 x + eval H Λ b.1 x ≠ 0 at hx
          by_cases hax : eval H Λ a.1 x = 0
          · rw [hax, zero_add] at hx
            exact hb x hx
          · exact ha x hax
        zero_mem' := fun x hx => absurd rfl hx
        smul_mem' := by
          intro c a ha x hx
          change c • eval H Λ a.1 x ≠ 0 at hx
          exact ha x (right_ne_zero_of_smul hx) }
    have hX : ∀ k : K, ∀ u ∈ X, β k u ∈ X := by
      intro k u hu x hx
      obtain ⟨k', hk', hne⟩ := hu (x * k) hx
      exact ⟨k * k', K.mul_mem k.2 hk', by rwa [← mul_assoc]⟩
    have hLX : ∀ w, L w ∈ X := by
      intro w x hx
      change w • eval H Λ f.1 x ≠ 0 at hx
      exact ⟨1, K.one_mem, by rw [mul_one]; exact right_ne_zero_of_smul hx⟩
    exact hAX X hX hLX 1

/-- The fixed vectors of an admissible compact induction under an open subgroup are supported
in finitely many cosets `H x`. -/
theorem exists_finite_fixed (hH : IsOpen (H : Set G)) (hadm : IsAdmissible (compactInduced H Λ))
    (K : OpenSubgroup G) :
    ∃ Q : Set (LeftQuotient H), Q.Finite ∧ ∀ u ∈ fixedVectors (compactInduced H Λ) K.toSubgroup,
      ∀ x, eval H Λ u.1 x ≠ 0 → quotientMap H x ∈ Q := by
  classical
  have hfin := hadm.2 K
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hfin
  refine ⟨⋃ u ∈ (s : Set (CompactFunctions H Λ)), quotientSupport H (eval H Λ u.1),
    s.finite_toSet.biUnion fun u _ => quotientSupport_finite H Λ hH u, ?_⟩
  let M : Submodule ℂ (CompactFunctions H Λ) :=
    { carrier := {u | ∀ x, eval H Λ u.1 x ≠ 0 →
        quotientMap H x ∈ ⋃ u ∈ (s : Set (CompactFunctions H Λ)),
          quotientSupport H (eval H Λ u.1)}
      add_mem' := by
        intro a b ha hb x hx
        change eval H Λ a.1 x + eval H Λ b.1 x ≠ 0 at hx
        by_cases hax : eval H Λ a.1 x = 0
        · rw [hax, zero_add] at hx
          exact hb x hx
        · exact ha x hax
      zero_mem' := fun x hx => absurd rfl hx
      smul_mem' := by
        intro c a ha x hx
        change c • eval H Λ a.1 x ≠ 0 at hx
        exact ha x (right_ne_zero_of_smul hx) }
  have hsM : (s : Set (CompactFunctions H Λ)) ⊆ M :=
    fun u hu x hx => Set.mem_biUnion hu ⟨x, hx, rfl⟩
  intro u hu x hx
  rw [← hs] at hu
  exact (Submodule.span_le.mpr hsM) hu x hx

/-- If a `K`-invariant functional does not vanish on `π g v`, then `g = k⁻¹ x⁻¹ y` with `k ∈ K`,
`H x` in the support of the `K`-fixed vectors and `H y` in the support of `v`. -/
theorem exists_eq_of_apply_ne_zero {K : Subgroup G} (hKc : IsCompact (K : Set G)) {Q : Set (LeftQuotient H)}
    (hQ : ∀ u ∈ fixedVectors (compactInduced H Λ) K, ∀ x, eval H Λ u.1 x ≠ 0 → quotientMap H x ∈ Q)
    (ℓ : Module.Dual ℂ (CompactFunctions H Λ))
    (hℓ : ∀ k ∈ K, ∀ u, ℓ (compactInduced H Λ k u) = ℓ u) (v : CompactFunctions H Λ) {g : G}
    (hg : ℓ (compactInduced H Λ g v) ≠ 0) :
    ∃ x y k, quotientMap H x ∈ Q ∧ quotientMap H y ∈ quotientSupport H (eval H Λ v.1) ∧
      k ∈ K ∧ g = k⁻¹ * x⁻¹ * y := by
  obtain ⟨f', hf', hℓf', hsupp⟩ := exists_fixed_average H Λ hKc ℓ hℓ (compactInduced H Λ g v)
  have hne : f' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hℓf'
    exact hg hℓf'.symm
  obtain ⟨x, hx⟩ : ∃ x, eval H Λ f'.1 x ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    exact hne (compactFunctions_ext H Λ fun x => hcon x)
  obtain ⟨k, hk, hk'⟩ := hsupp x hx
  refine ⟨x, x * k * g, k, hQ f' hf' x hx, ⟨x * k * g, hk', rfl⟩, hk, ?_⟩
  group

end General

section GeneralLinear

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The fibres of `|det|` on `H` are compact when the fibre over `1` is. -/
theorem isCompact_inter_determinantNorm_eq {H : Subgroup (GeneralLinear n F)}
    (hHc : IsCompact ((H : Set (GeneralLinear n F)) ∩
      {g | (LocalFieldData.ofInstances F).determinantNorm n g = 1})) (r : NNRealˣ) :
    IsCompact ((H : Set (GeneralLinear n F)) ∩
      {g | (LocalFieldData.ofInstances F).determinantNorm n g = r}) := by
  set T := LocalFieldData.ofInstances F
  have : IsTopologicalGroup (GeneralLinear n F) := T.generalLinearTopologicalGroup n
  by_cases hne : ((H : Set (GeneralLinear n F)) ∩ {g | T.determinantNorm n g = r}).Nonempty
  · obtain ⟨h₀, hh₀, hr⟩ := hne
    have heq : (H : Set (GeneralLinear n F)) ∩ {g | T.determinantNorm n g = r} =
        (fun g => h₀ * g) '' ((H : Set (GeneralLinear n F)) ∩ {g | T.determinantNorm n g = 1}) := by
      ext g
      constructor
      · rintro ⟨hg, hgr⟩
        refine ⟨h₀⁻¹ * g, ⟨H.mul_mem (H.inv_mem hh₀) hg, ?_⟩, mul_inv_cancel_left h₀ g⟩
        change T.determinantNorm n (h₀⁻¹ * g) = 1
        rw [map_mul, map_inv, hgr, hr, inv_mul_cancel]
      · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
        refine ⟨H.mul_mem hh₀ hy, ?_⟩
        change T.determinantNorm n (h₀ * y) = r
        rw [map_mul, hy1, mul_one, hr]
    rw [heq]
    exact hHc.image (continuous_const.mul continuous_id)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact isCompact_empty

/-- **Compact coefficients of admissible compact inductions.** Let `H` be an open subgroup of
`GL_n(F)` meeting `{g : |det g| = 1}` in a compact set and `Λ` a representation of `H` with
`c-Ind_H^G Λ` admissible. Every coefficient `g ↦ ℓ (π g v)` with `ℓ` smooth in the dual has
compact support on `{g : |det g| = 1}`. -/
theorem hasCompactSupport_determinantUnit_coefficient (hn : 0 < n)
    {H : Subgroup (GeneralLinear n F)} (hH : IsOpen (H : Set (GeneralLinear n F)))
    (hHc : IsCompact ((H : Set (GeneralLinear n F)) ∩
      {g | (LocalFieldData.ofInstances F).determinantNorm n g = 1}))
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (Λ : Representation ℂ H V)
    (hadm : IsAdmissible (compactInduced H Λ)) (v : CompactFunctions H Λ)
    (ℓ : Module.Dual ℂ (CompactFunctions H Λ))
    (hℓ : IsSmoothVector (compactInduced H Λ).dual ℓ) :
    HasCompactSupport (fun g : ((LocalFieldData.ofInstances F).determinantNorm n).ker =>
      ℓ (compactInduced H Λ g.val v)) := by
  classical
  set T := LocalFieldData.ofInstances F
  have : IsTopologicalGroup (GeneralLinear n F) := T.generalLinearTopologicalGroup n
  set G₀ := (T.determinantNorm n).ker
  have hG₀ : IsOpen (G₀ : Set (GeneralLinear n F)) := T.isOpen_ker_determinantNorm n
  obtain ⟨O, hO⟩ := hℓ
  obtain ⟨K, hKc, hKsub, -⟩ :=
    AllField.GeneralLinear.BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization
      (CuspidalSupport.LeviAdmissibility.oneBlock n hn) T
      ((O.isOpen.inter hG₀).mem_nhds ⟨O.one_mem, G₀.one_mem⟩)
  have hKc' : IsCompact (K : Set (GeneralLinear n F)) := hKc
  have hKO : ∀ k ∈ K, k ∈ O := fun k hk => (hKsub hk).1
  have hKG₀ : ∀ k ∈ K, k ∈ G₀ := fun k hk => (hKsub hk).2
  have hℓK : ∀ k ∈ K.toSubgroup, ∀ u, ℓ (compactInduced H Λ k u) = ℓ u := by
    intro k hk u
    have h := hO ⟨k⁻¹, hKO _ (inv_mem hk)⟩
    have h' := congrArg (fun φ : Module.Dual ℂ (CompactFunctions H Λ) => φ u) h
    simpa [Representation.dual_apply, Module.Dual.transpose_apply] using h'
  obtain ⟨Q, hQf, hQ⟩ := exists_finite_fixed H Λ hH hadm K
  have hQv := quotientSupport_finite H Λ hH v
  let Qv := quotientSupport H (eval H Λ v.1)
  let piece : LeftQuotient H → LeftQuotient H → Set (GeneralLinear n F) := fun q q' =>
    (fun p : GeneralLinear n F × GeneralLinear n F => p.1 * q.out⁻¹ * p.2 * q'.out) ''
      ((K : Set (GeneralLinear n F)) ×ˢ ((H : Set (GeneralLinear n F)) ∩
        {h | T.determinantNorm n h = T.determinantNorm n q.out * (T.determinantNorm n q'.out)⁻¹}))
  let Z : Set (GeneralLinear n F) := ⋃ q ∈ Q, ⋃ q' ∈ Qv, piece q q'
  have hZ : IsCompact Z := by
    refine hQf.isCompact_biUnion fun q _ => hQv.isCompact_biUnion fun q' _ => ?_
    refine (hKc'.prod (isCompact_inter_determinantNorm_eq hHc _)).image ?_
    fun_prop
  have hsub : Function.support (fun g : G₀ => ℓ (compactInduced H Λ g.val v)) ⊆
      Subtype.val ⁻¹' Z := by
    intro g hg
    obtain ⟨x, y, k, hx, hy, hk, hgeq⟩ :=
      exists_eq_of_apply_ne_zero H Λ (K := K.toSubgroup) hKc' hQ ℓ hℓK v hg
    have hxQ : quotientMap H x = quotientMap H (quotientMap H x).out :=
      (Quotient.out_eq _).symm
    have hyQ : quotientMap H y = quotientMap H (quotientMap H y).out :=
      (Quotient.out_eq _).symm
    have h₁ : (quotientMap H x).out * x⁻¹ ∈ H :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hxQ)
    have h₂ : (quotientMap H y).out * y⁻¹ ∈ H :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hyQ)
    set c := (quotientMap H x).out
    set c' := (quotientMap H y).out
    set h : GeneralLinear n F := c * x⁻¹ * (c' * y⁻¹)⁻¹ with hdef
    have hh : h ∈ H := H.mul_mem h₁ (H.inv_mem h₂)
    have hgh : (g : GeneralLinear n F) = k⁻¹ * c⁻¹ * h * c' := by
      rw [hgeq, hdef]
      group
    have hdet : T.determinantNorm n h =
        T.determinantNorm n c * (T.determinantNorm n c')⁻¹ := by
      have hg1 : T.determinantNorm n (g : GeneralLinear n F) = 1 := g.2
      have hk1 : T.determinantNorm n k = 1 := hKG₀ k hk
      rw [hgh, map_mul, map_mul, map_mul, map_inv, map_inv, hk1, inv_one, one_mul] at hg1
      exact inv_mul_eq_iff_eq_mul.mp (mul_eq_one_iff_eq_inv.mp hg1)
    exact Set.mem_biUnion hx (Set.mem_biUnion hy ⟨(k⁻¹, h), ⟨inv_mem hk, hh, hdet⟩, hgh.symm⟩)
  have hG₀c : IsClosed (G₀ : Set (GeneralLinear n F)) := Subgroup.isClosed_of_isOpen _ hG₀
  have hcomp : IsCompact (Subtype.val ⁻¹' Z : Set G₀) :=
    hG₀c.isClosedEmbedding_subtypeVal.isCompact_preimage hZ
  exact hcomp.closure_of_subset hsub

end GeneralLinear

end Langlands.Induction
