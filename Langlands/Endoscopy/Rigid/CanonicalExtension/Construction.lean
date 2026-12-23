import Langlands.Endoscopy.Rigid.CanonicalExtension.Limit
import Langlands.Endoscopy.Rigid.CanonicalExtension.Invariants

/-! # The canonical extension from the computation of `H²(Γ, u_{E/F,n})` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

theorem rationalClass_natCast (m : ℕ) : rationalClass (m : ℚ) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp⟩)

variable (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)

/-- A locally constant `2`-cocycle of `Γ` with values in `u_{E/F,n}` whose pairing with every
invariant character `a · N_{E/F}` (`n ∣ a [E : F]`) has invariant `-a/n`: a representative of the
image at the level `(E/F, n)` of Kaletha's canonical class. -/
def IsCanonicalLevelCocycle (i : Level F K)
    (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i) : Prop :=
  IsTwoCocycle c ∧
    ∀ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      HasInvariant inv (fun σ τ => levelCharacter i a ha (c σ τ))
        (-rationalClass ((a : ℚ) / (i.order : ℕ)))

variable {inv}

/-- The image of a canonical level cocycle under a transition map is canonical. -/
theorem IsCanonicalLevelCocycle.transition {i j : Level F K} (h : i ≤ j)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU j} (hc : IsCanonicalLevelCocycle inv j c) :
    IsCanonicalLevelCocycle inv i fun σ τ => transitionU h (c σ τ) := by
  refine ⟨hc.1.map_hom (transitionU h) (transitionU_smul h), fun a ha => ?_⟩
  have hb := dvd_transition h ha
  have := hc.2 _ hb
  rw [cast_mul_div_order h a] at this
  exact this.congr fun σ τ => (levelCharacter_transitionU_mul h a ha hb (c σ τ)).symm

/-- Every level carries a canonical level cocycle: take the cocycle whose pairing with the
generator `(n/d) · N_{E/F}` (`d = gcd(n, [E : F])`) has invariant `-1/d`; every invariant
character is a multiple `b (n/d) · N_{E/F}`, with invariant `-b/d = -a/n`. -/
theorem exists_isCanonicalLevelCocycle (hL : LevelSecondCohomologyStatement.{u})
    [IsSepClosure F K] (hinv : IsLocalInvariant F K inv)
    (hadd : ∀ x y, inv (x + y) = inv x + inv y) (i : Level F K) :
    ∃ c, IsCanonicalLevelCocycle inv i c := by
  have hn : 0 < (i.order : ℕ) := i.order.pos
  have hnq : ((i.order : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  set e := (i.subgroup : Subgroup (K ≃ₐ[F] K)).index with he
  set d := Nat.gcd (i.order : ℕ) e with hd_def
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : rationalClass (1 : ℚ) = 0 := by simpa using rationalClass_natCast 1
  have hq : d • (-rationalClass (1 / (d : ℚ))) = 0 := by
    rw [smul_neg, ← map_nsmul, nsmul_eq_mul, mul_one_div_cancel hdq, h1, neg_zero]
  obtain ⟨c, hc, ha₀, hc₀⟩ := (hL F K inv hinv i).2 _ hq
  refine ⟨c, hc, fun a ha => ?_⟩
  have hcop : Nat.Coprime ((i.order : ℕ) / d) (e / d) := Nat.coprime_div_gcd_div_gcd hd
  have hdvd : (i.order : ℕ) / d ∣ a * (e / d) := by
    have h₁ : (i.order : ℕ) / d * d = i.order := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have h₂ : e / d * d = e := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    refine Nat.dvd_of_mul_dvd_mul_right hd ?_
    rw [h₁, mul_assoc, h₂]
    exact ha
  obtain ⟨b, rfl⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hpow := hc₀.pow hadd b
  have hval : ((((i.order : ℕ) / d * b : ℕ) : ℚ) / (i.order : ℕ)) = b • (1 / (d : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_div (Nat.gcd_dvd_left _ _) hdq, nsmul_eq_mul]
    field_simp
    rw [← hd_def]
    ring
  rw [hval, map_nsmul, ← smul_neg]
  exact hpow.congr fun σ τ => (levelCharacter_mul i _ b ha₀ ha (c σ τ)).symm

/-- A canonical level cocycle at `i ≤ j` lifts to a canonical level cocycle at `j`: two canonical
cocycles at `i` differ by a coboundary (their pairings agree), and the coboundary lifts along the
surjective transition map. -/
theorem exists_isCanonicalLevelCocycle_lift (hL : LevelSecondCohomologyStatement.{u})
    [IsSepClosure F K] [CharZero K] (hinv : IsLocalInvariant F K inv)
    (hadd : ∀ x y, inv (x + y) = inv x + inv y) {i j : Level F K} (h : i ≤ j)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i} (hc : IsCanonicalLevelCocycle inv i c) :
    ∃ c' : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU j, IsCanonicalLevelCocycle inv j c' ∧
      ∀ σ τ, transitionU h (c' σ τ) = c σ τ := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨c₁, hc₁⟩ := exists_isCanonicalLevelCocycle hL hinv hadd j
  have ht := hc₁.transition h
  have hecoc : IsTwoCocycle fun σ τ => c σ τ * (transitionU h (c₁ σ τ))⁻¹ := hc.1.mul ht.1.inv
  have hcob : IsTwoCoboundary fun σ τ => c σ τ * (transitionU h (c₁ σ τ))⁻¹ := by
    refine ((hL F K inv hinv i).1 _ hecoc).2 fun a ha => ?_
    have := (hc.2 a ha).mul hadd ((ht.2 a ha).inv' hadd)
    rw [add_neg_cancel] at this
    exact this.congr fun σ τ => by rw [map_mul, map_inv]
  obtain ⟨b, hb, hcb⟩ := hcob
  have hsurj := transitionU_surjective (K := K) h
  let b' : (K ≃ₐ[F] K) → LevelU j := fun σ => Function.surjInv hsurj (b σ)
  have hb'lc : IsLocallyConstant b' := hb.comp (Function.surjInv hsurj)
  have hb'b : ∀ σ, transitionU h (b' σ) = b σ := fun σ => Function.surjInv_eq hsurj (b σ)
  have hδ : IsTwoCocycle fun σ τ => σ • b' τ * (b' (σ * τ))⁻¹ * b' σ :=
    isTwoCocycle_coboundary (isLocallyConstant_smul j) hb'lc
  have hδ0 := ((hL F K inv hinv j).1 _ hδ).1 ⟨b', hb'lc, fun _ _ => rfl⟩
  refine ⟨fun σ τ => c₁ σ τ * (σ • b' τ * (b' (σ * τ))⁻¹ * b' σ),
    ⟨hc₁.1.mul hδ, fun a ha => ?_⟩, fun σ τ => ?_⟩
  · have := (hc₁.2 a ha).mul hadd (hδ0 a ha)
    rw [add_zero] at this
    exact this.congr fun σ τ => (map_mul _ _ _).symm
  · simp only [map_mul, map_inv, transitionU_smul, hb'b]
    rw [← hcb σ τ]
    beta_reduce
    rw [mul_comm (c σ τ), mul_inv_cancel_left]

/-- Canonical level cocycles along a tower, each chosen to lift the previous one. -/
def canonicalSeq (T : LevelTower F K) (hA : ∀ i, ∃ c, IsCanonicalLevelCocycle inv i c)
    (hB : ∀ {i j : Level F K} (h : i ≤ j) {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i},
      IsCanonicalLevelCocycle inv i c →
      ∃ c' : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU j, IsCanonicalLevelCocycle inv j c' ∧
        ∀ σ τ, transitionU h (c' σ τ) = c σ τ) :
    ∀ m : ℕ, {c // IsCanonicalLevelCocycle inv (T.level m) c}
  | 0 => ⟨(hA _).choose, (hA _).choose_spec⟩
  | m + 1 => ⟨(hB (T.le_succ m) (canonicalSeq T hA hB m).2).choose,
      (hB (T.le_succ m) (canonicalSeq T hA hB m).2).choose_spec.1⟩

/-- If every level carries a canonical level cocycle and canonical level cocycles lift along the
transition maps, then a cofinal tower of levels yields an extension with the canonical class. -/
theorem exists_isCanonical_of_tower (T : LevelTower F K)
    (hA : ∀ i, ∃ c, IsCanonicalLevelCocycle inv i c)
    (hB : ∀ {i j : Level F K} (h : i ≤ j) {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i},
      IsCanonicalLevelCocycle inv i c →
      ∃ c' : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU j, IsCanonicalLevelCocycle inv j c' ∧
        ∀ σ τ, transitionU h (c' σ τ) = c σ τ) :
    ∃ W : UExtension F K, W.IsCanonical inv := by
  let C : CompatibleCocycles T :=
    { c := fun m => (canonicalSeq T hA hB m).1
      isTwoCocycle := fun m => (canonicalSeq T hA hB m).2.1
      compatible := fun m σ τ =>
        (hB (T.le_succ m) (canonicalSeq T hA hB m).2).choose_spec.2 σ τ }
  exact ⟨C.toUCocycle.toUExtension, C.toUCocycle.isCanonical_toUExtension inv
    (C.hasInvariant inv fun m => (canonicalSeq T hA hB m).2.2)⟩

/-- `LevelSecondCohomologyStatement` and the additivity of `inv` give an extension with the
canonical class, as soon as `𝓘₀` has a cofinal tower. -/
theorem exists_isCanonical_of_levelSecond (hL : LevelSecondCohomologyStatement.{u})
    [IsSepClosure F K] [CharZero K] (hinv : IsLocalInvariant F K inv)
    (hadd : ∀ x y, inv (x + y) = inv x + inv y) (T : LevelTower F K) :
    ∃ W : UExtension F K, W.IsCanonical inv :=
  exists_isCanonical_of_tower T (exists_isCanonicalLevelCocycle hL hinv hadd)
    fun h _ hc => exists_isCanonicalLevelCocycle_lift hL hinv hadd h hc

end Langlands.Endoscopy.Rigid
