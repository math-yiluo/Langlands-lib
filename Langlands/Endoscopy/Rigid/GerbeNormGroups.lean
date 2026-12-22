import Langlands.Endoscopy.Rigid.LevelTransition
import Langlands.ClassFieldTheory.Global.IdeleClassNormEmbeddingProduct
import Langlands.GaloisCohomology.Local.Duality.Existence
import Langlands.FieldTheory.RealAlgebraicClosure

/-!
# Norm groups for the finite levels of `u`

For a level `i = (N, n)` of Kaletha's profinite group `u` (`Langlands.Endoscopy.Rigid.Gerbe`),
with `E = K^N`, this file finds a level `j = (N', n) ≥ i` of the same order such that the
transition map `Maps(Γ/N', Kˣ) → Maps(Γ/N, Kˣ)` sends every `Γ`-invariant map to the `n`-th power
of a `Γ`-invariant map (`exists_le_transitionMaps_eq_pow`). Under `Maps(Γ/N, Kˣ)^Γ = Eˣ` the
transition map on invariant maps is the field norm `N_{E'/E}` (`algebraMap_norm_eq_prod_fibre`),
so the condition says `N_{E'/E}(E'^×) ⊆ E^{×n}`. For a nonarchimedean local field `F` of
characteristic `0`, `E'` is the normal closure over `F` of an extension of `E` with norm group
`E^{×n}`, which exists by the existence theorem of local class field theory; for an archimedean
`F`, `K/F` is finite and `E' = K`. This is the step of the proof of `H¹(Γ, u) = 0` (Theorem 3.1
of T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)) that
uses local class field theory.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local IntermediateField

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace LevelMaps

/-- A Galois-invariant map whose value at the identity coset is the `m`-th power of a unit fixed
by `N` is the `m`-th power of a Galois-invariant map. -/
theorem exists_smul_eq_and_eq_pow {i : Level F K} {t : LevelMaps i}
    (ht : ∀ σ : K ≃ₐ[F] K, σ • t = t) (m : ℕ) {c : Kˣ}
    (hc : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), Units.map (ν : K →* K) c = c)
    (h1 : t 1 = c ^ m) : ∃ g : LevelMaps i, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧ t = g ^ m := by
  refine ⟨levelInv i c, smul_levelInv hc, ?_⟩
  funext x
  induction x using QuotientGroup.induction_on with
  | H τ =>
    change t (QuotientGroup.mk τ) = levelInv i c (QuotientGroup.mk τ) ^ m
    rw [apply_mk_eq_of_smul_eq ht, h1, levelInv_apply_mk hc, map_pow]

end LevelMaps

section Norm

variable [IsGalois F K] {i j : Level F K}

/-- The representatives of the fibre of `Γ_{E'/F} → Γ_{E/F}` over the identity lie in
`N = Gal(K/E)`. -/
theorem out_mem_of_mem_fibre (h : i ≤ j) {b : j.Quot} (hb : b ∈ fibre h 1) :
    (b.out : K ≃ₐ[F] K) ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) := by
  rw [mem_fibre] at hb
  rw [← QuotientGroup.eq_one_iff, ← hb]
  conv_rhs => rw [← QuotientGroup.out_eq' b]
  rfl

/-- **The fibre product is the field norm.** Let `E ⊆ M ⊆ K` be intermediate fields with
`Gal(K/E) = N` (the subgroup of `i`), `Gal(K/M) = N'` (the subgroup of `j`) and `M/F` finite.
For `x ∈ M`, the product of the translates `b(x)` over the fibre of `Γ/N' → Γ/N` above the
identity is the norm `N_{M/E}(x)`: the fibre is `N/N'`, which restricts bijectively onto the
`E`-embeddings `M → K`. -/
theorem algebraMap_norm_eq_prod_fibre (h : i ≤ j) {E₀ M : IntermediateField F K}
    [FiniteDimensional F M]
    (hEN : E₀.fixingSubgroup = (i.subgroup : Subgroup (K ≃ₐ[F] K)))
    (hM : (j.subgroup : Subgroup (K ≃ₐ[F] K)) = M.fixingSubgroup)
    (hE : E₀ ≤ M) (x : extendScalars hE) :
    algebraMap E₀ K (Algebra.norm E₀ x) = ∏ b ∈ fibre h 1, (b.out : K ≃ₐ[F] K) (x : K) := by
  classical
  let s : fibre h 1 → K ≃ₐ[E₀] K := fun b =>
    E₀.fixingSubgroupEquiv ⟨b.1.out, (SetLike.ext_iff.1 hEN _).2 (out_mem_of_mem_fibre h b.2)⟩
  have hfin : FiniteDimensional F (extendScalars hE) := inferInstanceAs (FiniteDimensional F M)
  have : FiniteDimensional E₀ (extendScalars hE) :=
    Module.Finite.of_restrictScalars_finite F E₀ (extendScalars hE)
  have hs : Function.Bijective fun b =>
      (s b).toAlgHom.comp (IsScalarTower.toAlgHom E₀ (extendScalars hE) K) := by
    constructor
    · intro b b' hbb'
      have hfix : ∀ y ∈ M, (b.1.out : K ≃ₐ[F] K) y = (b'.1.out : K ≃ₐ[F] K) y := fun y hy =>
        AlgHom.congr_fun hbb' (⟨y, hy⟩ : extendScalars hE)
      have hmem : (b.1.out : K ≃ₐ[F] K)⁻¹ * b'.1.out ∈ M.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro y hy
        rw [AlgEquiv.mul_apply, ← hfix y hy, ← AlgEquiv.mul_apply, inv_mul_cancel]
        rfl
      apply Subtype.ext
      rw [← QuotientGroup.out_eq' b.1, ← QuotientGroup.out_eq' b'.1]
      exact QuotientGroup.eq.2 ((SetLike.ext_iff.1 hM _).2 hmem)
    · intro ψ
      let σ' : K ≃ₐ[E₀] K :=
        AlgEquiv.ofBijective (ψ.liftNormal K) (AlgHom.normal_bijective E₀ K K _)
      let τ : K ≃ₐ[F] K := (E₀.fixingSubgroupEquiv.symm σ').1
      have hτ : τ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) :=
        (SetLike.ext_iff.1 hEN _).1 (E₀.fixingSubgroupEquiv.symm σ').2
      have hb : (QuotientGroup.mk τ : j.Quot) ∈ fibre h 1 := by
        rw [mem_fibre]
        exact (QuotientGroup.eq_one_iff τ).2 hτ
      refine ⟨⟨_, hb⟩, ?_⟩
      ext y
      obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (j.subgroup : Subgroup (K ≃ₐ[F] K)) τ
      have hνy : (ν : K ≃ₐ[F] K) (y : K) = y := by
        have := (SetLike.ext_iff.1 hM _).1 ν.2
        rw [IntermediateField.mem_fixingSubgroup_iff] at this
        exact this y y.2
      change ((QuotientGroup.mk τ : j.Quot).out : K ≃ₐ[F] K) (y : K) = ψ y
      rw [hν, AlgEquiv.mul_apply, hνy]
      exact ψ.liftNormal_commutes K y
  rw [Langlands.ClassFieldTheory.Global.algebraMap_norm_eq_prod_of_bijective E₀
    (extendScalars hE) K s hs x]
  exact Finset.prod_coe_sort (fibre h 1) fun b => (b.out : K ≃ₐ[F] K) (x : K)

/-- **Norm condition from a finite Galois extension.** Let `E ⊆ M ⊆ K` with `Gal(K/E) = N` (the
subgroup of `i`) and `M/F` finite Galois, such that every nonzero `N_{M/E}(x)` is an `n`-th power
in `E` (`n` the order of `i`). For the level `j = (Gal(K/M), n) ≥ i`, the transition map sends
every Galois-invariant map in `Maps(Γ_{M/F}, Kˣ)` to the `n`-th power of a Galois-invariant map
in `Maps(Γ_{E/F}, Kˣ)`. -/
theorem exists_le_transitionMaps_eq_pow_of_norm (i : Level F K) {E₀ M : IntermediateField F K}
    [FiniteDimensional F M] [IsGalois F M]
    (hEN : E₀.fixingSubgroup = (i.subgroup : Subgroup (K ≃ₐ[F] K))) (hE : E₀ ≤ M)
    (hnorm : ∀ x : extendScalars hE, x ≠ 0 →
      ∃ c : E₀, Algebra.norm E₀ x = c ^ (i.order : ℕ)) :
    ∃ (j : Level F K) (h : i ≤ j), j.order = i.order ∧
      ∀ f : LevelMaps j, (∀ σ : K ≃ₐ[F] K, σ • f = f) →
        ∃ g : LevelMaps i, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧
          transitionMaps h f = g ^ (i.order : ℕ) := by
  classical
  let j : Level F K :=
    ⟨{ toSubgroup := M.fixingSubgroup, isOpen' := M.fixingSubgroup_isOpen }, i.order⟩
  have hM : (j.subgroup : Subgroup (K ≃ₐ[F] K)) = M.fixingSubgroup := rfl
  have h : i ≤ j := ⟨by rw [hM, ← hEN]; exact fixingSubgroup_le hE, dvd_rfl⟩
  refine ⟨j, h, rfl, fun f hf => ?_⟩
  have he : ((f 1 : Kˣ) : K) ∈ M := by
    refine (InfiniteGalois.fixedField_fixingSubgroup M).le ((mem_fixedField_iff _ _).2 ?_)
    intro ν hν
    exact congrArg Units.val
      (apply_one_fixed_of_smul_eq hf (hν : ν ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K))))
  let x : extendScalars hE := ⟨f 1, he⟩
  have hx : x ≠ 0 := fun h0 => (f 1).ne_zero (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := hnorm x hx
  have hprod := algebraMap_norm_eq_prod_fibre h hEN hM hE x
  have ht : ∀ σ : K ≃ₐ[F] K, σ • transitionMaps h f = transitionMaps h f := fun σ => by
    rw [← transitionMaps_smul, hf]
  have hfin : FiniteDimensional F (extendScalars hE) := inferInstanceAs (FiniteDimensional F M)
  have : FiniteDimensional E₀ (extendScalars hE) :=
    Module.Finite.of_restrictScalars_finite F E₀ (extendScalars hE)
  have hc0 : (c : K) ≠ 0 := by
    intro h0
    have hc' : c = 0 := Subtype.ext h0
    exact hx (Algebra.norm_eq_zero_iff.1 (by rw [hc, hc', zero_pow i.order.pos.ne']))
  refine LevelMaps.exists_smul_eq_and_eq_pow ht _ (c := Units.mk0 (c : K) hc0) ?_ ?_
  · intro ν hν
    ext
    change ν (c : K) = c
    have := (SetLike.ext_iff.1 hEN ν).2 hν
    rw [IntermediateField.mem_fixingSubgroup_iff] at this
    exact this c c.2
  · ext
    change ((∏ b ∈ fibre h 1, f b ^ ((i.order : ℕ) / (i.order : ℕ)) : Kˣ) : K) = (c : K) ^ (i.order : ℕ)
    rw [Nat.div_self i.order.pos, Units.coe_prod]
    simp only [pow_one]
    have hfb : ∀ b : j.Quot, ((f b : Kˣ) : K) = (b.out : K ≃ₐ[F] K) ((f 1 : Kˣ) : K) := by
      intro b
      conv_lhs => rw [← QuotientGroup.out_eq' b]
      rw [apply_mk_eq_of_smul_eq hf]
      rfl
    rw [Finset.prod_congr rfl fun b _ => hfb b]
    change _ = ((c ^ (i.order : ℕ) : E₀) : K)
    rw [← hc]
    exact hprod.symm

end Norm

section Cases

/-- **Norm condition from a norm group.** Let `E ⊆ K` be finite over `F` with `Gal(K/E) = N` (the
subgroup of `i`), and let `F'/E` be a finite extension inside `K` whose norm group
`N_{F'/E}(F'^×)` is `E^{×n}` (`n` the order of `i`). The normal closure `M` of `F'` over `F` is
finite Galois, and every norm from `M` to `E` is a norm from `F'` (transitivity of norms), hence an
`n`-th power; so `exists_le_transitionMaps_eq_pow_of_norm` applies to `M`. -/
theorem exists_le_transitionMaps_eq_pow_of_fieldNormSubgroup [IsGalois F K] (i : Level F K)
    {E₀ : IntermediateField F K} [FiniteDimensional F E₀]
    (hEN : E₀.fixingSubgroup = (i.subgroup : Subgroup (K ≃ₐ[F] K)))
    (F' : IntermediateField E₀ K) [FiniteDimensional E₀ F']
    (hF'norm : LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup E₀ F' =
      (powMonoidHom (i.order : ℕ) : E₀ˣ →* E₀ˣ).range) :
    ∃ (j : Level F K) (h : i ≤ j), j.order = i.order ∧
      ∀ f : LevelMaps j, (∀ σ : K ≃ₐ[F] K, σ • f = f) →
        ∃ g : LevelMaps i, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧
          transitionMaps h f = g ^ (i.order : ℕ) := by
  classical
  let L : IntermediateField F K := F'.restrictScalars F
  have : IsScalarTower F E₀ F' := ⟨fun a b x => by
    ext
    simp only [IntermediateField.coe_smul]
    exact smul_assoc a b (x : K)⟩
  have hF'fin : Module.Finite F F' := Module.Finite.trans E₀ F'
  have hLfin : FiniteDimensional F L := hF'fin
  let M : IntermediateField F K := normalClosure F L K
  have hLM : L ≤ M := IntermediateField.le_normalClosure L
  have hE : E₀ ≤ M := fun x hx => hLM (F'.algebraMap_mem ⟨x, hx⟩)
  refine exists_le_transitionMaps_eq_pow_of_norm i hEN hE fun x hx => ?_
  have hF'M : F' ≤ extendScalars hE := fun y hy => hLM hy
  let R : IntermediateField E₀ (extendScalars hE) := IntermediateField.restrict hF'M
  have hfin : FiniteDimensional F (extendScalars hE) := inferInstanceAs (FiniteDimensional F M)
  have : FiniteDimensional E₀ (extendScalars hE) :=
    Module.Finite.of_restrictScalars_finite F E₀ (extendScalars hE)
  have : FiniteDimensional R (extendScalars hE) :=
    Module.Finite.of_restrictScalars_finite E₀ R (extendScalars hE)
  have : Module.Free R (extendScalars hE) := Module.Free.of_divisionRing _ _
  have : Module.Free E₀ R := Module.Free.of_divisionRing _ _
  let y : R := Algebra.norm R x
  have hy : y ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  let z : F' := (IntermediateField.restrictAlgEquiv hF'M).symm y
  have hz : z ≠ 0 := fun h0 =>
    hy (by simpa [z] using congrArg (IntermediateField.restrictAlgEquiv hF'M) h0)
  have hmem : LocalFieldTheory.normUnits E₀ F' (Units.mk0 z hz) ∈
      LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup E₀ F' := ⟨_, rfl⟩
  rw [hF'norm] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  have h1 : Algebra.norm E₀ z = Algebra.norm E₀ y := by
    rw [← Algebra.norm_eq_of_algEquiv (IntermediateField.restrictAlgEquiv hF'M) z]
    simp [z]
  have h2 : Algebra.norm E₀ y = Algebra.norm E₀ x := Algebra.norm_norm
  rw [← h2, ← h1]
  have h3 := congrArg Units.val hc
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, LocalFieldTheory.normUnits_apply_coe,
    Units.val_mk0] at h3
  exact h3.symm

/-- **The nonarchimedean case.** By the existence theorem of local class field theory, the
subgroup `E^{×n}` of the fixed field `E` of `N` is the norm group of a finite abelian extension
`F'/E`, to which `exists_le_transitionMaps_eq_pow_of_fieldNormSubgroup` applies. -/
theorem exists_le_transitionMaps_eq_pow_of_nonarchimedean [IsSepClosure F K] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] (i : Level F K) :
    ∃ (j : Level F K) (h : i ≤ j), j.order = i.order ∧
      ∀ f : LevelMaps j, (∀ σ : K ≃ₐ[F] K, σ • f = f) →
        ∃ g : LevelMaps i, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧
          transitionMaps h f = g ^ (i.order : ℕ) := by
  have : IsGalois F K := IsSepClosure.isGalois
  have hn : ((i.order : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 i.order.ne_zero
  obtain ⟨F', hF'fin, -, hF'norm⟩ := Local.exists_fieldNormSubgroup_eq_of_range_pow_le hn
    i.subgroup.toOpenSubgroup _ le_rfl
  have hEN : (fixedField (i.subgroup : Subgroup (K ≃ₐ[F] K))).fixingSubgroup =
      (i.subgroup : Subgroup (K ≃ₐ[F] K)) :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨(i.subgroup : Subgroup (K ≃ₐ[F] K)), i.subgroup.toOpenSubgroup.isClosed⟩
  have hE₀fin : FiniteDimensional F (fixedField (i.subgroup : Subgroup (K ≃ₐ[F] K))) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (by rw [hEN]; exact i.subgroup.isOpen')
  exact exists_le_transitionMaps_eq_pow_of_fieldNormSubgroup i hEN F' hF'norm

/-- An archimedean local field `F` (isomorphic to `ℝ` or `ℂ`) has `K/F` finite: `K` embeds over
`F` into the algebraic closure of `F` (of degree `2` when `F ≅ ℝ`), respectively into `ℂ`
(of degree `1` over `F` when `F ≅ ℂ`). -/
theorem finiteDimensional_of_archimedean [IsSepClosure F K]
    (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) : FiniteDimensional F K := by
  cases hF with
  | inl hR =>
    obtain ⟨e⟩ := hR
    have h2 := Langlands.FieldTheory.finrank_algebraicClosure_of_equiv_real e
    have : FiniteDimensional F (AlgebraicClosure F) :=
      Module.finite_of_finrank_pos (by rw [h2]; norm_num)
    let g : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
    exact FiniteDimensional.of_injective g.toLinearMap g.toRingHom.injective
  | inr hC =>
    obtain ⟨e⟩ := hC
    let : Algebra F ℂ := e.toRingHom.toAlgebra
    have : FiniteDimensional F ℂ :=
      Module.Finite.of_surjective (Algebra.linearMap F ℂ) e.surjective
    let g : K →ₐ[F] ℂ := IsAlgClosed.lift
    exact FiniteDimensional.of_injective g.toLinearMap g.toRingHom.injective

/-- In a separably closed field `K` with `n ≠ 0` in `K`, every element of `K`, viewed in `K` as an
extension of an intermediate field `E`, is an `n`-th power, so its norm to `E` is an `n`-th power
in `E`. -/
theorem exists_norm_eq_pow_of_isSepClosed [IsSepClosed K] {n : ℕ} [NeZero (n : K)]
    {E₀ : IntermediateField F K} (hE : E₀ ≤ ⊤) (x : extendScalars hE) :
    ∃ c : E₀, Algebra.norm E₀ x = c ^ n := by
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq (x : K) n
  let y' : extendScalars hE := ⟨y, (mem_extendScalars hE).2 IntermediateField.mem_top⟩
  have hxy : x = y' ^ n :=
    (algebraMap (extendScalars hE) K).injective (by rw [map_pow]; exact hy.symm)
  exact ⟨Algebra.norm E₀ y', by rw [hxy, map_pow]⟩

/-- **The case `K/F` finite** (in particular the archimedean case). Take `M = K`, i.e. the level
`j = (1, n)`: since `K` is separably closed of characteristic `0`, every `x ∈ Kˣ` is an `n`-th
power `y^n`, so `N_{K/E}(x) = N_{K/E}(y)^n`. -/
theorem exists_le_transitionMaps_eq_pow_of_finiteDimensional [IsSepClosure F K] [CharZero K]
    [FiniteDimensional F K] (i : Level F K) :
    ∃ (j : Level F K) (h : i ≤ j), j.order = i.order ∧
      ∀ f : LevelMaps j, (∀ σ : K ≃ₐ[F] K, σ • f = f) →
        ∃ g : LevelMaps i, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧
          transitionMaps h f = g ^ (i.order : ℕ) := by
  have hEN : (fixedField (i.subgroup : Subgroup (K ≃ₐ[F] K))).fixingSubgroup =
      (i.subgroup : Subgroup (K ≃ₐ[F] K)) :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨(i.subgroup : Subgroup (K ≃ₐ[F] K)), i.subgroup.toOpenSubgroup.isClosed⟩
  have : FiniteDimensional F (⊤ : IntermediateField F K) := inferInstance
  have : IsGalois F (⊤ : IntermediateField F K) := isGalois_iff_isGalois_top.2 inferInstance
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : NeZero ((i.order : ℕ) : K) := ⟨Nat.cast_ne_zero.2 i.order.ne_zero⟩
  exact exists_le_transitionMaps_eq_pow_of_norm i hEN le_top fun x _ =>
    exists_norm_eq_pow_of_isSepClosed le_top x

end Cases

/-- **Norm groups for Kaletha's levels.** For a local field `F` of characteristic `0` with
separable closure `K` and every level `i = (N, n)`, there is a level `j = (N', n) ≥ i` with the
same order such that the transition map `Maps(Γ_{E'/F}, Kˣ) → Maps(Γ_{E/F}, Kˣ)` sends every
Galois-invariant map to the `n`-th power of a Galois-invariant map; equivalently
`N_{E'/E}(E'^×) ⊆ E^{×n}` for the fixed fields `E, E'` of `N, N'`. -/
theorem exists_le_transitionMaps_eq_pow [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (i : Level F K) :
    ∃ (j : Level F K) (h : i ≤ j), j.order = i.order ∧
      ∀ f : LevelMaps j, (∀ σ : K ≃ₐ[F] K, σ • f = f) →
        ∃ g : LevelMaps i, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧
          transitionMaps h f = g ^ (i.order : ℕ) := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let _ := v
    let _ := t
    exact exists_le_transitionMaps_eq_pow_of_nonarchimedean i
  | archimedean hF =>
    have : FiniteDimensional F K := finiteDimensional_of_archimedean hF
    have : CharZero F := by
      cases hF with
      | inl hR =>
        obtain ⟨e⟩ := hR
        exact charZero_of_injective_ringHom e.symm.toRingHom.injective
      | inr hC =>
        obtain ⟨e⟩ := hC
        exact charZero_of_injective_ringHom e.symm.toRingHom.injective
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    exact exists_le_transitionMaps_eq_pow_of_finiteDimensional i

end Langlands.Endoscopy.Rigid
