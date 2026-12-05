import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Langlands.Representation.Archimedean.Induction
import Langlands.Representation.Archimedean.BlockPrincipalSeriesNormalization
import Langlands.Representation.Archimedean.BanachModerateGrowth
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Langlands.Representation.Unitary.Basic

/-!
# Unnormalized local intertwining operators between block inductions of `GL_N(ℝ)` and `GL_N(ℂ)`

For `F = ℝ` or `ℂ` (any `RCLike F`), a block shape `N = N_1 + ⋯ + N_m`, representations
`π_i` of `GL_{N_i}(F)` and `s ∈ ℂ^m`, this module realizes MW's `I(π, s)` (Mœglin–Waldspurger
1989, §I.1, p. 607) as a space of functions on `GL_N(F)` under right translation, its
`(𝔤, K)`-module through the Library's `kFiniteRep` and `kFiniteLie`, meromorphic families of
`(𝔤, K)`-maps between such modules in the compact picture, and MW's unnormalized operator
`M(σ, π, s) : I(π, s) → I(σπ, σs)` through the standard intertwining integral over the
unipotent radical. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

-- As in `Langlands.Representation.Archimedean.GeneralLinear`: the charts on units need
-- reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type) [RCLike F]

/-! ### Blocks -/

/-- A representation of `GL_n(F)` realized on a space of functions: a space of smooth complex
functions of moderate growth on `GL_n(F)` stable under right translation by every element of
`GL_n(F)` and under the right derivative along every real direction of `𝔤𝔩_n(F)`. The group
acts by right translation. Moderate growth means a bound `|f(g)| ≤ C ‖g‖_H^k` by a power of
the Library's `unitHeight`, `‖g‖_H = max(1, ‖g‖, ‖g⁻¹‖)` for the operator norm. -/
structure Block (n : ℕ) where
  /-- The space of functions. -/
  space : Submodule ℂ (Langlands.GeneralLinear n F → ℂ)
  smooth : ∀ f ∈ space, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f
  translate : ∀ (g : Langlands.GeneralLinear n F), ∀ f ∈ space,
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f ∈ space
  derivative : ∀ (X : Matrix (Fin n) (Fin n) F), ∀ f ∈ space,
    rightDerivative (matrixModel F n) X f ∈ space
  moderateGrowth : ∀ f ∈ space, ∃ (C : ℝ) (k : ℕ), ∀ g : Langlands.GeneralLinear n F,
    ‖f g‖ ≤ C * unitHeight (A := Matrix (Fin n) (Fin n) F) g ^ k

namespace Block

variable {F} {n : ℕ} (b : Block F n)

/-- The `K`-finite functions of a block, `K = O(n)` or `U(n)`: the space of its
`(𝔤, K)`-module. -/
abbrev KFinite : Submodule ℂ (Langlands.GeneralLinear n F → ℂ) :=
  kFiniteFunctions b.space (unitaryCompact F n)

/-- The action of `K` on the `K`-finite functions of a block, by right translation. -/
def gkRep : Representation ℂ (Matrix.unitaryGroup (Fin n) F) b.KFinite :=
  kFiniteRep b.space fun k _ f hf => b.translate k f hf

/-- The action of `ℂ ⊗_ℝ 𝔤𝔩_n(F)` on the `K`-finite functions of a block, by right
derivatives. -/
def gkLie : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) →ₗ⁅ℂ⁆ Module.End ℂ b.KFinite :=
  kFiniteLie b.space b.smooth (fun k _ f hf => b.translate k f hf) b.derivative

/-- The `(𝔤, K)`-module of the block is irreducible and admissible. -/
def IsIrreducibleAdmissible : Prop :=
  IsIrreducibleGKModule b.gkRep b.gkLie ∧ IsAdmissibleGKModule b.gkRep

end Block

variable {N : ℕ} (B : BlockShape N)

/-- Families of blocks `π_i` of `GL_{N_i}(F)` for the blocks of a shape. -/
abbrev Blocks := ∀ i : Fin B.length, Block F (B.size i)

variable {F B}

/-- MW's `σπ`: its block `i` is `π_{σ⁻¹ i}`, a block of the permuted shape `σB`. -/
def permutedBlocks (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B) :
    Blocks F (permutedShape B σ) :=
  fun i => π (σ⁻¹ i)

/-! ### The induced representation `I(π, s)` -/

/-- The tensor product `π_1 ⊗ ⋯ ⊗ π_m`, realized on functions on the block Levi
`GL_{N_1}(F) × ⋯ × GL_{N_m}(F)`: the span of the products `m ↦ ∏_i v_i(m_i)` with `v_i` in
the space of `π_i`. -/
def leviProduct (π : Blocks F B) : Submodule ℂ (B.Levi F → ℂ) :=
  Submodule.span ℂ {φ | ∃ v : ∀ i, (π i).space,
    φ = fun m => ∏ i, (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m i)}

variable (B) in
/-- The character `m ↦ ∏_i |det m_i|_F^{s_i} δ_P(m)^{1/2}` of the block Levi, with
`δ_P(m)^{1/2} = ∏_i |det m_i|_F^{(∑_{j > i} N_j - ∑_{j < i} N_j)/2}` the square root of the
modulus character of the standard upper block parabolic. -/
def inducingCharacter (s : Fin B.length → ℂ) (m : B.Levi F) : ℂ :=
  ∏ i, ((((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^
    (s i + (blockHalfExponent B.size i : ℂ))

variable (B) in
/-- The slice of a function `f` on `GL_N(F)` at `g`: the function
`m ↦ (∏_i |det m_i|^{s_i} δ_P(m)^{1/2})⁻¹ f(m g)` on the block Levi. For `f ∈ I(π, s)` this is
the value `f(g) ∈ π_1 ⊗ ⋯ ⊗ π_m`, realized as a function on the Levi. -/
def slice (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (g : Langlands.GeneralLinear N F) : B.Levi F → ℂ :=
  fun m => (inducingCharacter B s m)⁻¹ * f (B.leviEmbedding F m * g)

variable (F) in
/-- The iterated right derivative `R(X_1) R(X_2) ⋯ R(X_k) f` along a word of real directions;
the empty word gives `f`. -/
def iteratedRightDerivative (Xs : List (Matrix (Fin N) (Fin N) F))
    (f : Langlands.GeneralLinear N F → ℂ) : Langlands.GeneralLinear N F → ℂ :=
  Xs.foldr (fun X h => rightDerivative (matrixModel F N) X h) f

/-- The functions on `GL_N(F)` invariant under left translation by the unipotent radical of the
standard upper block parabolic whose slices all lie in `π_1 ⊗ ⋯ ⊗ π_m`. -/
def covariantFunctions (π : Blocks F B) (s : Fin B.length → ℂ) :
    Submodule ℂ (Langlands.GeneralLinear N F → ℂ) where
  carrier := {f | (∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g) ∧
    ∀ g, slice B s f g ∈ leviProduct π}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, fun g => ?_⟩
    have h : slice B s (0 : Langlands.GeneralLinear N F → ℂ) g = 0 := by
      funext m
      simp [slice]
    rw [h]
    exact (leviProduct π).zero_mem
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨fun u hu g => ?_, fun g => ?_⟩
    · change f₁ (u * g) + f₂ (u * g) = f₁ g + f₂ g
      rw [hf₁.1 u hu g, hf₂.1 u hu g]
    · have h : slice B s (f₁ + f₂) g = slice B s f₁ g + slice B s f₂ g := by
        funext m
        simp [slice, mul_add]
      rw [h]
      exact (leviProduct π).add_mem (hf₁.2 g) (hf₂.2 g)
  smul_mem' c f hf := by
    refine ⟨fun u hu g => ?_, fun g => ?_⟩
    · change c * f (u * g) = c * f g
      rw [hf.1 u hu g]
    · have h : slice B s (c • f) g = c • slice B s f g := by
        funext m
        simp only [slice, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h]
      exact (leviProduct π).smul_mem c (hf.2 g)

theorem contMDiff_iteratedRightDerivative {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (iteratedRightDerivative F Xs f)
  | [] => hf
  | X :: Xs => contMDiff_rightDerivative (contMDiff_iteratedRightDerivative hf Xs) X

theorem iteratedRightDerivative_add {f₁ f₂ : Langlands.GeneralLinear N F → ℂ}
    (hf₁ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₁)
    (hf₂ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₂) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      iteratedRightDerivative F Xs (f₁ + f₂) =
        iteratedRightDerivative F Xs f₁ + iteratedRightDerivative F Xs f₂
  | [] => rfl
  | X :: Xs => by
    change rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs (f₁ + f₂)) = _
    rw [iteratedRightDerivative_add hf₁ hf₂ Xs]
    exact rightDerivative_add (contMDiff_iteratedRightDerivative hf₁ Xs)
      (contMDiff_iteratedRightDerivative hf₂ Xs) X

theorem iteratedRightDerivative_smul {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (c : ℂ) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      iteratedRightDerivative F Xs (c • f) = c • iteratedRightDerivative F Xs f
  | [] => rfl
  | X :: Xs => by
    change rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs (c • f)) = _
    rw [iteratedRightDerivative_smul hf c Xs]
    exact rightDerivative_smul (contMDiff_iteratedRightDerivative hf Xs) c X

/-- `I(π, s)`: the smooth functions `f` on `GL_N(F)` all of whose iterated right derivatives
are invariant under left translation by the unipotent radical of the standard upper block
parabolic and have all their slices in `π_1 ⊗ ⋯ ⊗ π_m`. Such an `f` satisfies
`f(m u g) = ∏_i |det m_i|^{s_i} δ_P(m)^{1/2} φ_g(m)` with `φ_g ∈ π_1 ⊗ ⋯ ⊗ π_m`: it is the
normalized induction of `π[s]` from the standard upper block parabolic, realized on
functions. -/
def inducedSpace (π : Blocks F B) (s : Fin B.length → ℂ) :
    Submodule ℂ (Langlands.GeneralLinear N F → ℂ) where
  carrier := {f | ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f ∧
    ∀ Xs : List (Matrix (Fin N) (Fin N) F), iteratedRightDerivative F Xs f ∈ covariantFunctions π s}
  zero_mem' := by
    refine ⟨contMDiff_const, fun Xs => ?_⟩
    have h : iteratedRightDerivative F Xs (0 : Langlands.GeneralLinear N F → ℂ) = 0 := by
      have h0 := iteratedRightDerivative_smul
        (contMDiff_const (c := (0 : ℂ)) (I := matrixModel F N)) 0 Xs
      simpa using h0
    rw [h]
    exact (covariantFunctions π s).zero_mem
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨hf₁.1.add hf₂.1, fun Xs => ?_⟩
    rw [iteratedRightDerivative_add hf₁.1 hf₂.1 Xs]
    exact (covariantFunctions π s).add_mem (hf₁.2 Xs) (hf₂.2 Xs)
  smul_mem' c f hf := by
    refine ⟨((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf.1,
      fun Xs => ?_⟩
    rw [iteratedRightDerivative_smul hf.1 c Xs]
    exact (covariantFunctions π s).smul_mem c (hf.2 Xs)

/-- Right translation commutes with iterated right derivatives up to conjugating the
directions: `R(X_1) ⋯ R(X_k) (R(g) f) = R(g) (R(g⁻¹ X_1 g) ⋯ R(g⁻¹ X_k g) f)`. -/
theorem iteratedRightDerivative_rightTranslation {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (g : Langlands.GeneralLinear N F) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      iteratedRightDerivative F Xs
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
          (iteratedRightDerivative F (Xs.map fun X =>
            ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * X *
              (g : Matrix (Fin N) (Fin N) F)) f)
  | [] => rfl
  | X :: Xs => by
    change rightDerivative (matrixModel F N) X
        (iteratedRightDerivative F Xs
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)) = _
    rw [iteratedRightDerivative_rightTranslation hf g Xs]
    change _ = Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
      (rightDerivative (matrixModel F N) _ (iteratedRightDerivative F _ f))
    rw [rightTranslation_rightDerivative (contMDiff_iteratedRightDerivative hf _)]
    congr 1
    have h1 : (g : Matrix (Fin N) (Fin N) F) *
        ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 : ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *
        (g : Matrix (Fin N) (Fin N) F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc X = ((g : Matrix (Fin N) (Fin N) F) *
            ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)) * X *
            ((g : Matrix (Fin N) (Fin N) F) *
              ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)) := by
          rw [h1, one_mul, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

theorem iteratedRightDerivative_append (f : Langlands.GeneralLinear N F → ℂ)
    (Xs Ys : List (Matrix (Fin N) (Fin N) F)) :
    iteratedRightDerivative F (Xs ++ Ys) f =
      iteratedRightDerivative F Xs (iteratedRightDerivative F Ys f) := by
  simp [iteratedRightDerivative, List.foldr_append]

/-- `I(π, s)` is stable under right translation by every element of `GL_N(F)`. -/
theorem rightTranslation_mem_inducedSpace {π : Blocks F B} {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedSpace π s)
    (g : Langlands.GeneralLinear N F) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f ∈ inducedSpace π s := by
  refine ⟨hf.1.comp contMDiff_mul_right, fun Xs => ?_⟩
  rw [iteratedRightDerivative_rightTranslation hf.1 g Xs]
  obtain ⟨hU, hS⟩ := hf.2 (Xs.map fun X =>
    ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * X *
      (g : Matrix (Fin N) (Fin N) F))
  refine ⟨fun u hu x => ?_, fun x => ?_⟩
  · change iteratedRightDerivative F _ f (u * x * g) = iteratedRightDerivative F _ f (x * g)
    rw [mul_assoc]
    exact hU u hu (x * g)
  · have h : slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
        (iteratedRightDerivative F (Xs.map fun X =>
          ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * X *
            (g : Matrix (Fin N) (Fin N) F)) f)) x =
        slice B s (iteratedRightDerivative F (Xs.map fun X =>
          ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * X *
            (g : Matrix (Fin N) (Fin N) F)) f) (x * g) := by
      funext m
      change _ * iteratedRightDerivative F _ f (B.leviEmbedding F m * x * g) =
        _ * iteratedRightDerivative F _ f (B.leviEmbedding F m * (x * g))
      rw [mul_assoc]
    rw [h]
    exact hS (x * g)

/-- `I(π, s)` is stable under the right derivative along every real direction. -/
theorem rightDerivative_mem_inducedSpace {π : Blocks F B} {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedSpace π s)
    (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X f ∈ inducedSpace π s := by
  refine ⟨contMDiff_rightDerivative hf.1 X, fun Xs => ?_⟩
  have h : iteratedRightDerivative F Xs (rightDerivative (matrixModel F N) X f) =
      iteratedRightDerivative F (Xs ++ [X]) f := by
    rw [iteratedRightDerivative_append]
    rfl
  rw [h]
  exact hf.2 _

/-- The `K`-finite functions of `I(π, s)`, `K = O(N)` or `U(N)`: the space of the
`(𝔤, K)`-module of `I(π, s)`. -/
abbrev inducedKFinite (π : Blocks F B) (s : Fin B.length → ℂ) :
    Submodule ℂ (Langlands.GeneralLinear N F → ℂ) :=
  kFiniteFunctions (inducedSpace π s) (unitaryCompact F N)

/-- The action of `K` on the `K`-finite functions of `I(π, s)`, by right translation. -/
def inducedRep (π : Blocks F B) (s : Fin B.length → ℂ) :
    Representation ℂ (Matrix.unitaryGroup (Fin N) F) (inducedKFinite π s) :=
  kFiniteRep (inducedSpace π s) fun k _ _ hf => rightTranslation_mem_inducedSpace hf k

/-- The action of `ℂ ⊗_ℝ 𝔤𝔩_N(F)` on the `K`-finite functions of `I(π, s)`, by right
derivatives. -/
def inducedLie (π : Blocks F B) (s : Fin B.length → ℂ) :
    (ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) →ₗ⁅ℂ⁆ Module.End ℂ (inducedKFinite π s) :=
  kFiniteLie (inducedSpace π s) (fun _ hf => hf.1)
    (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X)

/-! ### Maps of `(𝔤, K)`-modules -/

/-- The `(𝔤, K)`-maps `I(π, s) → I(π', s')` between the `K`-finite functions of two block
inductions to `GL_N(F)`: the Library's space `HarishChandraPair.coefficientIntertwiners` of
linear maps commuting with the actions of `K` and of `ℂ ⊗_ℝ 𝔤𝔩_N(F)`. -/
abbrev InducedMap {B' : BlockShape N} (π : Blocks F B) (s : Fin B.length → ℂ)
    (π' : Blocks F B') (s' : Fin B'.length → ℂ) :=
  ↥(HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
    (inducedRep π' s') (inducedLie π' s'))

/-! ### The compact picture and meromorphic families -/

variable (F B) in
/-- The fixed chart space of the compact picture: functions on `K × M`, `K = O(N)` or `U(N)`,
`M` the block Levi. -/
abbrev CompactChart := unitaryCompact F N → B.Levi F → ℂ

/-- The compact picture of `I(π, s)`: `f ↦ (k ↦ slice of f at k)`, the restriction to `K` of
`f`, read with values in `π_1 ⊗ ⋯ ⊗ π_m` realized as functions on the Levi. Since
`f(m u k) = ∏_i |det m_i|^{s_i} δ_P(m)^{1/2} (slice of f at k)(m)` and `GL_N(F) = P K`, it is
injective, and its image does not depend on `s`. -/
def compactRestriction {π : Blocks F B} {s : Fin B.length → ℂ} :
    inducedKFinite π s →ₗ[ℂ] CompactChart F B where
  toFun f k := slice B s (f : Langlands.GeneralLinear N F → ℂ) k
  map_add' f₁ f₂ := by
    funext k m
    simp [slice, mul_add]
  map_smul' c f := by
    funext k m
    simp only [slice, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- A meromorphic presentation of a family of `(𝔤, K)`-maps
`A(t) : I(π, θ t) → I(π', θ' t)`, `t ∈ ℂ^ι`, along parameter maps `θ`, `θ'`. It consists of
an entire denominator `den` on `ℂ^ι`, not identically zero; numerators `num t`, maps of
`(𝔤, K)`-modules for every `t`; and a numerator on the fixed compact chart, entire in `t` at
every input and every point of `K × M`, through which `num t` acts on compact pictures. The
family presented is `A(t) = den(t)⁻¹ • num t` wherever `den(t) ≠ 0`. -/
structure MeromorphicFamily {ι : Type} [Fintype ι] {B' : BlockShape N} (π : Blocks F B)
    (π' : Blocks F B') (θ : (ι → ℂ) → Fin B.length → ℂ) (θ' : (ι → ℂ) → Fin B'.length → ℂ)
    where
  /-- The denominator, an entire function of the parameter. -/
  den : (ι → ℂ) → ℂ
  den_differentiable : Differentiable ℂ den
  den_ne_zero : ∃ t, den t ≠ 0
  /-- The numerator on the compact chart, at every parameter. -/
  chartNumerator : (ι → ℂ) → CompactChart F B →ₗ[ℂ] CompactChart F B'
  chartNumerator_differentiable :
    ∀ (φ : CompactChart F B) (k : unitaryCompact F N) (m : B'.Levi F),
      Differentiable ℂ fun t => chartNumerator t φ k m
  /-- The numerator at `t`, a map of `(𝔤, K)`-modules `I(π, θ t) → I(π', θ' t)`. -/
  num : ∀ t, InducedMap π (θ t) π' (θ' t)
  chart : ∀ (t : ι → ℂ) (f : inducedKFinite π (θ t)),
    compactRestriction ((num t : inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite π' (θ' t)) f) =
      chartNumerator t (compactRestriction f)

namespace MeromorphicFamily

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The denominator of a presentation does not vanish at `t`. -/
def IsRegularAt (P : MeromorphicFamily π π' θ θ') (t : ι → ℂ) : Prop :=
  P.den t ≠ 0

/-- The value `den(t)⁻¹ • num t` of a presentation at `t`. -/
def value (P : MeromorphicFamily π π' θ θ') (t : ι → ℂ) : InducedMap π (θ t) π' (θ' t) :=
  (P.den t)⁻¹ • P.num t

end MeromorphicFamily

section Families

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- A family characterized by a property `IsPresentation` of its presentations is
holomorphic at `t` if some presentation with that property has nonvanishing denominator at
`t`. -/
def IsHolomorphicAt (IsPresentation : MeromorphicFamily π π' θ θ' → Prop) (t : ι → ℂ) : Prop :=
  ∃ P, IsPresentation P ∧ P.IsRegularAt t

/-- `A` is a value at `t` of the family characterized by `IsPresentation`: it is
`den(t)⁻¹ • num t` for a presentation with that property that is regular at `t`. -/
def IsValueAt (IsPresentation : MeromorphicFamily π π' θ θ' → Prop) (t : ι → ℂ)
    (A : InducedMap π (θ t) π' (θ' t)) : Prop :=
  ∃ P, IsPresentation P ∧ P.IsRegularAt t ∧ A = P.value t

variable {κ : Type} [Fintype κ]

/-- Restriction of a family along a continuous parameter map `θ₀ : ℂ^κ → ℂ^ι`: `Q`
presents `t ↦ A(θ₀ t)` for the family `A` presented by `P₀` when the points `t` with
`den₀(θ₀ t) ≠ 0` are dense and the two presentations agree after clearing denominators at
every `t`. -/
def IsRestrictionOf (θ₀ : (κ → ℂ) → ι → ℂ) (P₀ : MeromorphicFamily π π' θ θ')
    (Q : MeromorphicFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t))) : Prop :=
  Continuous θ₀ ∧ Dense {t | P₀.den (θ₀ t) ≠ 0} ∧
    ∀ t, P₀.den (θ₀ t) • Q.num t = Q.den t • P₀.num (θ₀ t)

/-- The presentations of the restriction along `θ₀` of the family characterized by
`IsPresentation`. -/
def IsRestrictedPresentation (IsPresentation : MeromorphicFamily π π' θ θ' → Prop)
    (θ₀ : (κ → ℂ) → ι → ℂ)
    (Q : MeromorphicFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t))) : Prop :=
  ∃ P₀, IsPresentation P₀ ∧ IsRestrictionOf θ₀ P₀ Q

end Families

/-! ### Weyl representatives and the standard intertwining integral -/

variable (F) in
/-- The diagonal sign matrix `diag((-1)^{d_1(τ)}, …, (-1)^{d_n(τ)})`, with
`d_j(τ) = #{k : j < k, τ k < τ j}` the Library's `titsExponent`. -/
def titsSign {n : ℕ} (τ : Equiv.Perm (Fin n)) : Langlands.GeneralLinear n F where
  val := Matrix.diagonal fun j => (-1 : F) ^ titsExponent τ j
  inv := Matrix.diagonal fun j => (-1 : F) ^ titsExponent τ j
  val_inv := by simp [Matrix.diagonal_mul_diagonal, ← mul_pow]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, ← mul_pow]

variable (F) in
/-- The Tits lift `t(τ)` of a permutation `τ` of the coordinates: `t(τ) e_j = (-1)^{d_j(τ)}
e_{τ j}`, as in `Langlands.Representation.NormalizedIntertwining.Basic`. -/
def titsLift {n : ℕ} (τ : Equiv.Perm (Fin n)) : Langlands.GeneralLinear n F :=
  permutation n F τ * titsSign F τ

variable (F B) in
/-- The Weyl representative `w_σ`, the Tits lift of the coordinate permutation moving
block `j` of `B` onto block `σ j` of `σB`; it conjugates the block Levi of `B` onto that
of `σB`. -/
def weylRepresentative (σ : Equiv.Perm (Fin B.length)) : Langlands.GeneralLinear N F :=
  titsLift F (B.blockPermutation σ⁻¹)

variable (F B) in
/-- The element `n(x) = 1 + X` of `N_σ = U_{σB} ∩ w_σ U⁻ w_σ⁻¹` whose inverted blocks have the
coordinates `x`, the other blocks above the diagonal being zero. -/
def inversionRadical (σ : Equiv.Perm (Fin B.length)) (x : InversionCoordinates B σ → F) :
    Langlands.GeneralLinear N F :=
  (permutedShape B σ).radicalMatrix F fun ij a b =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0

/-- `A` is the standard intertwining integral at `s` for the Haar measure `μ` on `F`: for every
`K`-finite `f ∈ I(π, s)` and every `g`, the integral
`∫ f(w_σ⁻¹ n(x) g) dx` over the coordinates of `N_σ`, each with the measure `μ`, converges
absolutely and equals `(A f)(g)`. -/
def IsIntertwiningIntegral [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B) (s : Fin B.length → ℂ)
    (A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)) : Prop :=
  ∀ (f : inducedKFinite π s) (g : Langlands.GeneralLinear N F),
    Integrable (fun x : InversionCoordinates B σ → F =>
        (f : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
      (Measure.pi fun _ => μ.measure) ∧
    ∫ x, (f : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
          ∂(Measure.pi fun _ => μ.measure) =
      ((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
        (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ) g

/-- `P` presents MW's unnormalized operator `M(σ, π, ·)` for the Haar measure `μ`: for some
real `c`, at every `s` with `Re(s_i - s_j) > c` for all `(i, j) ∈ inv(σ)`, the denominator
does not vanish and the value is the convergent intertwining integral. -/
def IsUnnormalizedPresentation [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
    (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
      P.IsRegularAt s ∧ IsIntertwiningIntegral μ σ π s (P.value s)

end Langlands.NormalizedIntertwining.Archimedean
