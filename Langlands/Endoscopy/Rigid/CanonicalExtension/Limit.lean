import Langlands.Endoscopy.Rigid.CanonicalExtension.CrossedProduct
import Langlands.Endoscopy.Rigid.GerbeStatement

/-! # Continuous `u`-valued cocycles from compatible level cocycles along a tower of levels -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The character `a · N` at a level `i ≤ j` corresponds to `a (m/n) · N` at `j`
(`n = i.order`, `m = j.order`), and the two invariants `a/n` and `a (m/n) / m` agree. -/
theorem cast_mul_div_order {i j : Level F K} (h : i ≤ j) (a : ℕ) :
    ((a * ((j.order : ℕ) / i.order) : ℕ) : ℚ) / (j.order : ℕ) = (a : ℚ) / (i.order : ℕ) := by
  obtain ⟨s, hs⟩ := h.2
  have hi : (i.order : ℕ) ≠ 0 := i.order.ne_zero
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact j.order.ne_zero (by rw [hs, mul_zero])
  rw [hs, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hi)]
  push_cast
  field_simp

/-- A cofinal increasing sequence of levels `i₀ ≤ i₁ ≤ ⋯` of `𝓘₀`. -/
structure LevelTower (F K : Type u) [Field F] [Field K] [Algebra F K] where
  /-- The `m`-th level of the tower. -/
  level : ℕ → Level F K
  le_succ : ∀ m, level m ≤ level (m + 1)
  exists_le : ∀ i : Level F K, ∃ m, i ≤ level m

namespace LevelTower

variable (T : LevelTower F K)

theorem le_of_le {m m' : ℕ} (h : m ≤ m') : T.level m ≤ T.level m' := by
  induction m', h using Nat.le_induction with
  | base => exact Level.le_refl _
  | succ n _ ih => exact Level.refinement_trans ih (T.le_succ n)

/-- A level of the tower above `i`. -/
def index (i : Level F K) : ℕ := Classical.choose (T.exists_le i)

theorem le_index (i : Level F K) : i ≤ T.level (T.index i) := Classical.choose_spec (T.exists_le i)

variable [IsGalois F K]

/-- A family of points of the levels of the tower, compatible under the transition maps. -/
def IsCompatible (x : ∀ m, LevelU (T.level m)) : Prop :=
  ∀ m, transitionU (T.le_succ m) (x (m + 1)) = x m

variable {T}

theorem IsCompatible.transitionU_of_le {x : ∀ m, LevelU (T.level m)} (hx : T.IsCompatible x)
    {m m' : ℕ} (h : m ≤ m') : transitionU (T.le_of_le h) (x m') = x m := by
  induction m', h using Nat.le_induction with
  | base => exact transitionU_refl _ _
  | succ n hn ih =>
    rw [← transitionU_comp (T.le_of_le hn) (T.le_succ n), hx n, ih]

theorem IsCompatible.transitionU_eq {x : ∀ m, LevelU (T.level m)} (hx : T.IsCompatible x)
    {i : Level F K} {m m' : ℕ} (h : i ≤ T.level m) (h' : i ≤ T.level m') :
    transitionU h (x m) = transitionU h' (x m') := by
  rcases le_total m m' with hm | hm
  · rw [← hx.transitionU_of_le hm, transitionU_comp]
  · rw [← hx.transitionU_of_le hm, transitionU_comp]

variable (T)

/-- The point of `u(K)` defined by a compatible family along the tower: its component at a level
`i` is the image of the component at any level of the tower above `i`. -/
def limit (x : ∀ m, LevelU (T.level m)) (hx : T.IsCompatible x) : U F K :=
  ⟨fun i => transitionU (T.le_index i) (x (T.index i)), fun i j h => by
    change transitionU h (transitionU (T.le_index j) (x (T.index j))) =
      transitionU (T.le_index i) (x (T.index i))
    rw [transitionU_comp]
    exact hx.transitionU_eq _ _⟩

variable {T}

theorem levelProj_limit_of_le {x : ∀ m, LevelU (T.level m)} (hx : T.IsCompatible x)
    {i : Level F K} {m : ℕ} (h : i ≤ T.level m) :
    levelProj i (T.limit x hx) = transitionU h (x m) :=
  hx.transitionU_eq _ _

theorem levelProj_limit {x : ∀ m, LevelU (T.level m)} (hx : T.IsCompatible x) (m : ℕ) :
    levelProj (T.level m) (T.limit x hx) = x m := by
  rw [levelProj_limit_of_le hx (Level.le_refl _), transitionU_refl]

/-- Points of `u(K)` agreeing at every level of the tower are equal. -/
theorem U_ext {x y : U F K} (h : ∀ m, levelProj (T.level m) x = levelProj (T.level m) y) :
    x = y := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨m, hm⟩ := T.exists_le i
  rw [← x.property i _ hm, ← y.property i _ hm]
  exact congrArg (transitionU hm) (h m)

end LevelTower

variable [IsGalois F K]

/-- Locally constant `2`-cocycles `c_m` of `Γ` with values in the levels `u_m` of a tower,
compatible under the transition maps `u_{m+1} → u_m`. -/
structure CompatibleCocycles (T : LevelTower F K) where
  /-- The cocycle at the `m`-th level. -/
  c : ∀ m, (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU (T.level m)
  isTwoCocycle : ∀ m, IsTwoCocycle (c m)
  compatible : ∀ m σ τ, transitionU (T.le_succ m) (c (m + 1) σ τ) = c m σ τ

namespace CompatibleCocycles

variable {T : LevelTower F K} (C : CompatibleCocycles T)

/-- The `u(K)`-valued function `(σ, τ) ↦ lim c_m(σ, τ)`. -/
def toFun (σ τ : K ≃ₐ[F] K) : U F K := T.limit (fun m => C.c m σ τ) fun m => C.compatible m σ τ

theorem levelProj_toFun (m : ℕ) (σ τ : K ≃ₐ[F] K) :
    levelProj (T.level m) (C.toFun σ τ) = C.c m σ τ :=
  LevelTower.levelProj_limit _ m

theorem levelProj_toFun_of_le {i : Level F K} {m : ℕ} (h : i ≤ T.level m) (σ τ : K ≃ₐ[F] K) :
    levelProj i (C.toFun σ τ) = transitionU h (C.c m σ τ) :=
  LevelTower.levelProj_limit_of_le _ h

/-- The limit of compatible level cocycles is a continuous `u(K)`-valued `2`-cocycle. -/
def toUCocycle : UCocycle F K where
  toFun := C.toFun
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    have h := ((C.isTwoCocycle (T.index i)).1.comp
      (transitionU (T.le_index i))).continuous
    refine h.congr fun p => ?_
    rfl
  cocycle σ τ ρ := by
    refine LevelTower.U_ext (T := T) fun m => ?_
    simp only [map_mul, levelProj_smul, levelProj_toFun]
    exact (C.isTwoCocycle m).2 σ τ ρ

theorem toUCocycle_toFun (σ τ : K ≃ₐ[F] K) : C.toUCocycle.toFun σ τ = C.toFun σ τ := rfl

/-- If every level cocycle has Kaletha's invariants `-a/n` against the characters `a · N`, then
so does the limit cocycle at every level of `𝓘₀`. -/
theorem hasInvariant (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (h : ∀ (m : ℕ) (a : ℕ)
      (ha : ((T.level m).order : ℕ) ∣ a * ((T.level m).subgroup : Subgroup (K ≃ₐ[F] K)).index),
      HasInvariant inv (fun σ τ => levelCharacter (T.level m) a ha (C.c m σ τ))
        (-rationalClass ((a : ℚ) / ((T.level m).order : ℕ))))
    (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) :
    HasInvariant inv (fun σ τ => levelCharacter i a ha (levelProj i (C.toUCocycle.toFun σ τ)))
      (-rationalClass ((a : ℚ) / (i.order : ℕ))) := by
  obtain ⟨m, hm⟩ := T.exists_le i
  have hb := dvd_transition hm ha
  have key : (fun σ τ => levelCharacter i a ha (levelProj i (C.toUCocycle.toFun σ τ))) =
      fun σ τ => levelCharacter (T.level m) (a * (((T.level m).order : ℕ) / i.order)) hb
        (C.c m σ τ) := by
    funext σ τ
    rw [toUCocycle_toFun, C.levelProj_toFun_of_le hm, levelCharacter_transitionU_mul]
  rw [key, ← cast_mul_div_order hm a]
  exact h m _ hb

end CompatibleCocycles

end Langlands.Endoscopy.Rigid
