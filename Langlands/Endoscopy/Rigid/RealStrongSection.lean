import Langlands.Endoscopy.Rigid.LevelArchimedean
import Langlands.Endoscopy.Rigid.ClassMap.Surjective
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# `u(K)` for real `F` and a generating section of a canonical extension
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local ArchimedeanGalois

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Delta

open Classical in
/-- The map `Γ_{E/F} → Kˣ` with value `t` at `1` and `1` elsewhere. -/
def Level.delta (i : Level F K) (t : Kˣ) : LevelMaps i := fun q => if q = 1 then t else 1

theorem Level.delta_mem (i : Level F K) {t : Kˣ} (ht : t ^ (i.order : ℕ) = 1) :
    i.delta t ∈ levelR i := fun q => by
  unfold Level.delta
  split_ifs
  exacts [ht, one_pow _]

theorem Level.transitionMaps_delta [IsGalois F K] {i j : Level F K} (h : i ≤ j) (t : Kˣ) :
    transitionMaps h (j.delta t) = i.delta (t ^ ((j.order : ℕ) / i.order)) := by
  classical
  funext a
  rw [transitionMaps_apply]
  simp only [Level.delta, ite_pow, one_pow]
  rw [Finset.prod_ite_eq']
  by_cases ha : a = 1
  · subst ha
    simp [(mem_fibre h _ _).2 (map_one _)]
  · have hm : (1 : j.Quot) ∉ fibre h a := fun hm =>
      ha (((mem_fibre h _ _).1 hm).symm.trans (map_one _))
    simp [hm, ha]

end Delta

variable [IsSepClosure F K]

namespace RealU

variable (e : F ≃+* ℝ)

/-- For `F ≅ ℝ` the trivial subgroup of `Γ` is open, `Γ` being finite and discrete. -/
def botSubgroup : OpenNormalSubgroup (K ≃ₐ[F] K) :=
  haveI := discreteTopology_of_archimedean (K := K) (Or.inl ⟨e⟩)
  { toSubgroup := ⊥
    isOpen' := isOpen_discrete _
    isNormal' := inferInstance }

/-- The level `(K/F, n)`. -/
def level (n : ℕ+) : Level F K := ⟨botSubgroup e, n⟩

theorem level_subgroup (n : ℕ+) :
    ((level (K := K) e n).subgroup : Subgroup (K ≃ₐ[F] K)) = ⊥ := rfl

theorem level_order (n : ℕ+) : (level (K := K) e n).order = n := rfl

theorem le_level (i : Level F K) {n : ℕ+} (h : (i.order : ℕ) ∣ n) : i ≤ level e n :=
  ⟨by rw [level_subgroup]; exact bot_le, h⟩

theorem mk_eq_mk_iff (n : ℕ+) (τ τ' : K ≃ₐ[F] K) :
    (QuotientGroup.mk τ : (level (K := K) e n).Quot) = QuotientGroup.mk τ' ↔ τ = τ' := by
  rw [QuotientGroup.eq]
  exact Subgroup.mem_bot.trans inv_mul_eq_one

theorem mk_conj_ne_one (n : ℕ+) :
    (QuotientGroup.mk (conj e) : (level (K := K) e n).Quot) ≠ 1 := fun h =>
  conj_ne_one (K := K) e ((mk_eq_mk_iff e n _ 1).1 h)

theorem quot_cases (n : ℕ+) (q : (level (K := K) e n).Quot) :
    q = 1 ∨ q = QuotientGroup.mk (conj e) := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  rcases eq_one_or_eq_conj e τ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `f ↦ f(1) f(c)⁻¹` on `R_{K/F}[n](K)`. -/
def evalR (n : ℕ+) : levelR (level (K := K) e n) →* Kˣ where
  toFun f := f.val 1 * (f.val (QuotientGroup.mk (conj e)))⁻¹
  map_one' := by
    change (1 : Kˣ) * (1 : Kˣ)⁻¹ = 1
    rw [inv_one, mul_one]
  map_mul' f g := by
    change f.val _ * g.val _ * (f.val _ * g.val _)⁻¹ =
      f.val _ * (f.val _)⁻¹ * (g.val _ * (g.val _)⁻¹)
    rw [mul_inv, mul_mul_mul_comm]

/-- The isomorphism `u_{K/F,n}(K) → μ_n(K)`, `[f] ↦ f(1) f(c)⁻¹`. -/
def eval (n : ℕ+) : LevelU (level (K := K) e n) →* Kˣ :=
  QuotientGroup.lift _ (evalR e n) (by
    rintro f ⟨c, -, hf⟩
    have hf' : ∀ x, f.val x = c := hf
    change f.val _ * (f.val _)⁻¹ = 1
    rw [hf', hf', mul_inv_cancel])

theorem eval_mk (n : ℕ+) (f : levelR (level (K := K) e n)) :
    eval e n (QuotientGroup.mk f) =
      f.val 1 * (f.val (QuotientGroup.mk (conj e)))⁻¹ := rfl

theorem eval_injective (n : ℕ+) : Function.Injective (eval (K := K) e n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H f =>
    rw [eval_mk, mul_inv_eq_one] at hx
    rw [QuotientGroup.eq_one_iff]
    exact (⟨f.val 1, f.property _, fun q => by
      rcases quot_cases e n q with rfl | rfl
      · rfl
      · exact hx.symm⟩ : ∃ c : Kˣ, c ^ (n : ℕ) = 1 ∧ ∀ x, f.val x = c)

theorem eval_pow (n : ℕ+) (w : LevelU (level (K := K) e n)) : eval e n w ^ (n : ℕ) = 1 := by
  induction w using QuotientGroup.induction_on with
  | H f =>
    have h1 : f.val 1 ^ (n : ℕ) = 1 := f.property _
    have h2 : f.val (QuotientGroup.mk (conj e)) ^ (n : ℕ) = 1 := f.property _
    rw [eval_mk, mul_pow, inv_pow, h1, h2, inv_one, mul_one]

/-- The coordinate `u(K) → μ_n(K)` at the level `(K/F, n)`. -/
def coord (n : ℕ+) : U F K →* Kˣ := (eval e n).comp (levelProj (level e n))

theorem coord_apply (n : ℕ+) (y : U F K) :
    coord e n y = eval e n (levelProj (level e n) y) := rfl

theorem coord_pow (n : ℕ+) (y : U F K) : coord e n y ^ (n : ℕ) = 1 :=
  eval_pow e n _

theorem levelProj_eq_transitionU {i j : Level F K} (h : i ≤ j) (w : U F K) :
    levelProj i w = transitionU h (levelProj j w) :=
  (w.property i j h).symm

theorem transitionMaps_level_apply {n m : ℕ+} (h : level (K := K) e n ≤ level e m)
    (f : LevelMaps (level (K := K) e m)) (q : (level (K := K) e n).Quot) :
    transitionMaps h f q = f q ^ ((m : ℕ) / n) := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  rw [transitionMaps_apply, Finset.prod_eq_single_of_mem (QuotientGroup.mk τ)]
  · rfl
  · exact (mem_fibre h _ _).2 rfl
  · intro b hb hne
    exfalso
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    rw [mem_fibre] at hb
    have hb' : (QuotientGroup.mk b' : (level (K := K) e n).Quot) = QuotientGroup.mk τ := hb
    rw [mk_eq_mk_iff] at hb'
    exact hne (by rw [hb'])

theorem coord_pow_div {n m : ℕ+} (h : (n : ℕ) ∣ m) (y : U F K) :
    coord e m y ^ ((m : ℕ) / n) = coord e n y := by
  have hle : level (K := K) e n ≤ level e m := le_level e _ h
  rw [coord_apply, coord_apply, levelProj_eq_transitionU hle y]
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (levelProj (level (K := K) e m) y)
  rw [← hf]
  change eval e m (QuotientGroup.mk f) ^ _ =
    eval e n (QuotientGroup.mk (transitionR hle f))
  rw [eval_mk, eval_mk]
  change _ = transitionMaps hle f.val _ * (transitionMaps hle f.val _)⁻¹
  rw [transitionMaps_level_apply, transitionMaps_level_apply, mul_pow, inv_pow]
  rfl

theorem smul_eq_self (e : F ≃+* ℝ) (σ : K ≃ₐ[F] K) (y : U F K) : σ • y = y :=
  Subtype.ext (funext fun i => smul_levelU_eq_self_of_real e i σ (y.val i))

end RealU


namespace RealU

variable (e : F ≃+* ℝ)

/-- The element of `u(K)` whose component at a level `(E/F, n)` is the class of the map with
value `ζ n` at `1` and `1` elsewhere, for a compatible system `ζ` of roots of unity. -/
def ofRoots (ζ : ℕ+ → Kˣ) (hζ : ∀ n : ℕ+, ζ n ^ (n : ℕ) = 1)
    (hc : ∀ n m : ℕ+, (n : ℕ) ∣ m → ζ m ^ ((m : ℕ) / n) = ζ n) : U F K :=
  ⟨fun i => QuotientGroup.mk ⟨i.delta (ζ i.order), i.delta_mem (hζ i.order)⟩, fun i j h =>
    congrArg QuotientGroup.mk (Subtype.ext ((Level.transitionMaps_delta h _).trans
      (by rw [hc _ _ h.2])))⟩

theorem coord_ofRoots (ζ : ℕ+ → Kˣ) (hζ : ∀ n : ℕ+, ζ n ^ (n : ℕ) = 1)
    (hc : ∀ n m : ℕ+, (n : ℕ) ∣ m → ζ m ^ ((m : ℕ) / n) = ζ n) (n : ℕ+) :
    coord e n (ofRoots ζ hζ hc) = ζ n := by
  classical
  rw [coord_apply]
  change eval e n (QuotientGroup.mk _) = _
  rw [eval_mk]
  change (level e n).delta (ζ n) 1 *
    ((level e n).delta (ζ n) (QuotientGroup.mk (conj e)))⁻¹ = ζ n
  simp [Level.delta, mk_conj_ne_one e n]

/-- The primitive root of unity `exp(2πi/n)`, transported to `K`. -/
def root (n : ℕ+) : Kˣ :=
  Units.mk0 ((complexEquiv (K := K) e).symm
    (Complex.exp (2 * Real.pi * Complex.I / ((n : ℕ) : ℂ))))
    (by simp [Complex.exp_ne_zero])

theorem root_isPrimitiveRoot (n : ℕ+) : IsPrimitiveRoot (root (K := K) e n : K) n :=
  (Complex.isPrimitiveRoot_exp n n.ne_zero).map_of_injective
    (complexEquiv (K := K) e).symm.injective

theorem root_pow (n : ℕ+) : root (K := K) e n ^ (n : ℕ) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact (root_isPrimitiveRoot e n).pow_eq_one

theorem root_pow_div {n m : ℕ+} (h : (n : ℕ) ∣ m) :
    root (K := K) e m ^ ((m : ℕ) / n) = root e n := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (complexEquiv (K := K) e).symm _ ^ _ = (complexEquiv (K := K) e).symm _
  rw [← map_pow, ← Complex.exp_nat_mul]
  congr 2
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact m.ne_zero (by rw [hk, mul_zero])
  rw [hk, Nat.mul_div_cancel_left _ n.pos]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.ne_zero
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  push_cast
  field_simp

/-- A topological generator of `u(K) ≅ lim μ_n(K)`. -/
def generator : U F K :=
  ofRoots (root e) (root_pow e) (fun _ _ h => root_pow_div e h)

theorem coord_generator (n : ℕ+) : coord e n (generator (K := K) e) = root e n :=
  coord_ofRoots e _ _ _ n

variable {e}

/-- If every coordinate of `y` is a primitive root of unity, then the image of `y` generates
the level `(K/F, n)`. -/
theorem exists_eq_pow_of_level {y : U F K}
    (hy : ∀ n : ℕ+, IsPrimitiveRoot (coord e n y : K) n) (n : ℕ+)
    (w : LevelU (level (K := K) e n)) : ∃ k : ℕ, w = levelProj (level e n) y ^ k := by
  have hw : (eval e n w : K) ^ (n : ℕ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, eval_pow, Units.val_one]
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨k, -, hk⟩ := (hy n).eq_pow_of_pow_eq_one hw
  refine ⟨k, eval_injective e n ?_⟩
  rw [map_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact hk.symm

/-- If every coordinate of `y` is a primitive root of unity, then `y` topologically generates
`u(K)`: its image generates every finite level. -/
theorem exists_levelProj_eq_pow {y : U F K}
    (hy : ∀ n : ℕ+, IsPrimitiveRoot (coord e n y : K) n) (i : Level F K) (w : U F K) :
    ∃ k : ℕ, levelProj i w = levelProj i y ^ k := by
  have hij : i ≤ level e i.order := le_level e i (dvd_refl _)
  obtain ⟨k, hk⟩ := exists_eq_pow_of_level hy i.order (levelProj (level e i.order) w)
  refine ⟨k, ?_⟩
  rw [levelProj_eq_transitionU hij w, levelProj_eq_transitionU hij y, hk, map_pow]

/-- Algebraic homomorphisms out of `u(K)` agree once they agree on a topological generator. -/
theorem algebraicHom_ext {y : U F K}
    (hy : ∀ n : ℕ+, IsPrimitiveRoot (coord e n y : K) n) {A : Type*} [Group A]
    {φ₁ φ₂ : U F K →* A} (h₁ : IsAlgebraicHom φ₁) (h₂ : IsAlgebraicHom φ₂)
    (h : φ₁ y = φ₂ y) : φ₁ = φ₂ := by
  obtain ⟨i, ψ₁, rfl⟩ := h₁
  obtain ⟨j, ψ₂, rfl⟩ := h₂
  have hik : i ≤ level e (i.order * j.order) :=
    le_level e i (by rw [PNat.mul_coe]; exact dvd_mul_right _ _)
  have hjk : j ≤ level e (i.order * j.order) :=
    le_level e j (by rw [PNat.mul_coe]; exact dvd_mul_left _ _)
  have h' : ψ₁ (levelProj i y) = ψ₂ (levelProj j y) := h
  ext w
  obtain ⟨m, hm⟩ := exists_levelProj_eq_pow hy (level e (i.order * j.order)) w
  simp only [MonoidHom.comp_apply]
  rw [levelProj_eq_transitionU hik w, levelProj_eq_transitionU hjk w, hm]
  simp only [map_pow]
  rw [← levelProj_eq_transitionU hik y, ← levelProj_eq_transitionU hjk y, h']

/-- The image of a topological generator in the level `(K/F, n)` has order `n`. -/
theorem orderOf_levelProj {y : U F K} (hy : ∀ n : ℕ+, IsPrimitiveRoot (coord e n y : K) n)
    (n : ℕ+) : orderOf (levelProj (level (K := K) e n) y) = n := by
  rw [← orderOf_injective (eval e n) (eval_injective e n), ← coord_apply, ← orderOf_units]
  exact ((hy n).eq_orderOf).symm

section Section

variable {e : F ≃+* ℝ}

theorem rationalClass_half_ne_zero : rationalClass ((1 : ℚ) / 2) ≠ 0 := by
  intro h
  rw [rationalClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2 : ((2 * k : ℤ) : ℚ) = 1 := by
    push_cast
    rw [show (k : ℚ) = k • (1 : ℚ) by simp, hk]
    norm_num
  have h2' : 2 * k = 1 := by exact_mod_cast h2
  omega

variable (e) in
theorem index_level (n : ℕ+) :
    ((level (K := K) e n).subgroup : Subgroup (K ≃ₐ[F] K)).index = 2 := by
  rw [level_subgroup, Subgroup.index_bot, card_eq_two_of_real e]

variable (e) in
/-- On `u_{K/F,2}` the invariant character `N_{K/F}` is the isomorphism `eval`. -/
theorem levelCharacter_level_two (ha : ((level (K := K) e 2).order : ℕ) ∣
      1 * ((level (K := K) e 2).subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (w : LevelU (level (K := K) e 2)) :
    levelCharacter (level e 2) 1 ha w = eval e 2 w := by
  induction w using QuotientGroup.induction_on with
  | H f =>
    change ∏ q : (level (K := K) e 2).Quot, f.val q ^ 1 =
      f.val 1 * (f.val (QuotientGroup.mk (conj e)))⁻¹
    rw [Fintype.prod_eq_mul 1 (QuotientGroup.mk (conj e)) (mk_conj_ne_one e 2).symm
      fun x hx => ((quot_cases e 2 x).elim (fun h => absurd h hx.1) fun h => absurd h hx.2),
      pow_one, pow_one]
    congr 1
    have h2 : f.val (QuotientGroup.mk (conj e)) ^ 2 = 1 := f.property _
    rw [pow_two] at h2
    exact eq_inv_of_mul_eq_one_left h2

/-- For a canonical extension the element `s₀(c)²` of `u(K)` attached to any continuous section
`s₀` has coordinate `-1` at the level `(K/F, 2)`: the class `-1` has invariant `-1/2 ≠ 0`
under `N_{K/F}`, so its push-forward is not a coboundary. -/
theorem coord_two_eq_neg_one {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (W : UExtension F K) {s₀ : (K ≃ₐ[F] K) → W.carrier}
    {ξ₀ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K} (hs₀ : Continuous s₀)
    (hps₀ : ∀ σ, W.proj (s₀ σ) = σ)
    (hξ₀ : ∀ σ τ, W.incl (ξ₀ σ τ) = s₀ σ * s₀ τ * (s₀ (σ * τ))⁻¹)
    (hinv₀ : ∀ (i : Level F K) (a : ℕ)
      (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      HasInvariant inv (fun σ τ => levelCharacter i a ha (levelProj i (ξ₀ σ τ)))
        (-rationalClass ((a : ℚ) / (i.order : ℕ)))) :
    coord e 2 (ξ₀ (conj e) (conj e) * ξ₀ 1 1) = -1 := by
  have : DiscreteTopology (K ≃ₐ[F] K) := discreteTopology_of_archimedean (Or.inl ⟨e⟩)
  have ha : ((level (K := K) e 2).order : ℕ) ∣
      1 * ((level (K := K) e 2).subgroup : Subgroup (K ≃ₐ[F] K)).index := by
    rw [index_level e 2, one_mul]
    rfl
  set χ := levelCharacter (level (K := K) e 2) 1 ha
  have hf : IsTwoCocycle fun σ τ => χ (levelProj (level e 2) (ξ₀ σ τ)) :=
    W.isTwoCocycle_comp hs₀ hps₀ hξ₀ (φ := χ.comp (levelProj (level e 2)))
      ⟨level e 2, χ, rfl⟩ fun σ x => levelCharacter_smul _ 1 ha σ (levelProj _ x)
  have hnot : ¬ IsTwoCoboundary fun σ τ => χ (levelProj (level e 2) (ξ₀ σ τ)) := by
    intro hcb
    have h0 := hasInvariant_zero_of_isTwoCoboundary hinv hf hcb
    have h1 := hinv₀ (level e 2) 1 ha
    rw [hasInvariant_iff inv hf] at h0 h1
    apply rationalClass_half_ne_zero
    have h01 := h0.symm.trans h1
    rw [eq_comm, neg_eq_zero] at h01
    convert h01 using 2
    simp [level_order]
  have hne : orderTwoValue (conj e) (fun σ τ => χ (levelProj (level e 2) (ξ₀ σ τ))) ≠ 1 := by
    intro h1
    apply hnot
    refine (isTwoCoboundary_iff_orderTwoValue (eq_one_or_eq_conj e) (conj_ne_one e)
      (conj_mul_self e) hf).2 ⟨1, ?_⟩
    rw [h1, smul_one, mul_one]
  have hval : orderTwoValue (conj e) (fun σ τ => χ (levelProj (level e 2) (ξ₀ σ τ))) =
      coord e 2 (ξ₀ (conj e) (conj e) * ξ₀ 1 1) := by
    rw [orderTwoValue, ← map_mul, ← map_mul, coord_apply, levelCharacter_level_two]
  rw [hval] at hne
  have hsq : ((coord e 2 (ξ₀ (conj e) (conj e) * ξ₀ 1 1) : Kˣ) : K) *
      (coord e 2 (ξ₀ (conj e) (conj e) * ξ₀ 1 1) : K) = 1 := by
    rw [← Units.val_mul, ← pow_two]
    exact (congrArg Units.val (coord_pow e 2 (ξ₀ (conj e) (conj e) * ξ₀ 1 1))).trans
      Units.val_one
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · exact absurd (Units.ext (by rw [h, Units.val_one])) hne
  · exact Units.ext (by rw [h, Units.val_neg, Units.val_one])

variable (e) in
theorem coord_generator_two : coord e 2 (generator (K := K) e) = -1 := by
  rw [coord_generator]
  apply Units.ext
  rw [Units.val_neg, Units.val_one]
  exact (root_isPrimitiveRoot e 2).eq_neg_one_of_two_right

/-- **The generating section.** For `F ≅ ℝ` and a canonical extension `W`, there is a continuous
section `s` of `W → Γ` with `s(1) = 1` such that `s(c)² ∈ u(K)` is a topological generator of
`u(K)`: every coordinate of `s(c)²` is a primitive root of unity. -/
theorem exists_generatingSection {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (W : UExtension F K) (hW : W.IsCanonical inv) :
    ∃ s : (K ≃ₐ[F] K) → W.carrier, Continuous s ∧ (∀ σ, W.proj (s σ) = σ) ∧ s 1 = 1 ∧
      ∃ y : U F K, W.incl y = s (conj e) * s (conj e) ∧
        ∀ n : ℕ+, IsPrimitiveRoot (coord e n y : K) n := by
  classical
  have : DiscreteTopology (K ≃ₐ[F] K) := discreteTopology_of_archimedean (Or.inl ⟨e⟩)
  obtain ⟨s₀, ξ₀, hs₀, hps₀, hξ₀, hinv₀⟩ := hW
  have hx₀ : W.incl (ξ₀ (conj e) (conj e) * ξ₀ 1 1) = s₀ (conj e) * s₀ (conj e) := by
    rw [map_mul, hξ₀, hξ₀, conj_mul_self, one_mul]
    group
  have hc₀ := coord_two_eq_neg_one (e := e) hinv W hs₀ hps₀ hξ₀ hinv₀
  set x₀ := ξ₀ (conj e) (conj e) * ξ₀ 1 1
  set w := generator (K := K) e * x₀⁻¹
  have hw2 : coord e 2 w = 1 := by
    rw [map_mul, map_inv, coord_generator_two, hc₀, mul_inv_cancel]
  have hdiv : ∀ n : ℕ+, ((2 : ℕ+) : ℕ) ∣ ((2 * n : ℕ+) : ℕ) := fun n => by
    rw [PNat.mul_coe]
    exact dvd_mul_right _ _
  have hζ : ∀ n : ℕ+, coord e (2 * n) w ^ (n : ℕ) = 1 := fun n => by
    have h := coord_pow_div e (hdiv n) w
    rwa [PNat.mul_coe, Nat.mul_div_cancel_left _ (by norm_num), hw2] at h
  have hc : ∀ n m : ℕ+, (n : ℕ) ∣ m →
      coord e (2 * m) w ^ ((m : ℕ) / n) = coord e (2 * n) w := fun n m h => by
    have h2 : ((2 * n : ℕ+) : ℕ) ∣ ((2 * m : ℕ+) : ℕ) := by
      rw [PNat.mul_coe, PNat.mul_coe]
      exact mul_dvd_mul_left _ h
    have h' := coord_pow_div e h2 w
    rwa [PNat.mul_coe, PNat.mul_coe, Nat.mul_div_mul_left _ _ (by norm_num)] at h'
  set a := ofRoots (F := F) (fun n => coord e (2 * n) w) hζ hc
  have hσ : conj (K := K) e ≠ 1 := conj_ne_one e
  let s : (K ≃ₐ[F] K) → W.carrier := fun τ => if τ = 1 then 1 else W.incl a * s₀ τ
  refine ⟨s, continuous_of_discreteTopology, fun τ => ?_, by simp [s], a * a * x₀, ?_,
    fun n => ?_⟩
  · by_cases hτ : τ = 1
    · subst hτ
      simp [s]
    · simp [s, hτ, W.proj_incl, hps₀]
  · have hconj := W.conj_incl (s₀ (conj e)) a
    rw [hps₀, smul_eq_self e] at hconj
    have hcomm : s₀ (conj e) * W.incl a = W.incl a * s₀ (conj e) :=
      mul_inv_eq_iff_eq_mul.1 hconj
    have hs : s (conj e) = W.incl a * s₀ (conj e) := by simp [s, hσ]
    rw [hs, map_mul, map_mul, hx₀, mul_assoc (W.incl a) (s₀ _), ← mul_assoc (s₀ _) (W.incl a),
      hcomm]
    group
  · have h2n : ((n : ℕ+) : ℕ) ∣ ((2 * n : ℕ+) : ℕ) := by
      rw [PNat.mul_coe]
      exact dvd_mul_left _ _
    have hpow := coord_pow_div e h2n w
    rw [PNat.mul_coe, Nat.mul_div_cancel _ n.pos] at hpow
    have hpow' : coord e (2 * n) w ^ 2 = coord e n w := hpow
    have hval : coord e n (a * a * x₀) = coord e n (generator e) := by
      rw [map_mul, map_mul, coord_ofRoots, ← pow_two, hpow', map_mul, map_inv, inv_mul_cancel_right]
    rw [hval, coord_generator]
    exact root_isPrimitiveRoot e n

end Section

end RealU

end Langlands.Endoscopy.Rigid
