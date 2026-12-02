import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Matrix
import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Shimura.Unitary.Domain

/-!
# The pair `(𝔤, K_∞)` of the archimedean Harris similitude group

Let `G(ℝ)` be the similitude group of the involution `harrisArchimedeanInvolution n I d` of
`∏_{i ∈ I} M_n(ℂ)`, `X ↦ (J_i X_i^* J_i)_i`, with `J_d = diag(1, …, 1, -1)` (signature
`(n - 1, 1)`) at the distinguished index `d` and `J_i = 1` elsewhere: the pairs `(u, ν)` of a
unit `u` and a real scalar `ν` with `u σ(u) = ν`. This is the Library's matrix model of the
real points of a unitary similitude group of Harris's signature (`realSimilitudesEquiv`).

Its Lie algebra is `𝔤₀ = {(c, X) ∈ ℝ × ∏ M_n(ℂ) | X + σ(X) = c}`, of real dimension
`1 + |I| n²`; the map `(c, X) ⊗ z ↦ (z c, z X)` identifies its complexification with
`𝔤 = ℂ × ∏_{i ∈ I} M_n(ℂ)` (`HarrisLieAlgebra n I`), with bracket
`[(c, X), (c', X')] = (0, X X' - X' X)`. The group `K_∞` is the stabilizer of the Harris
homomorphism `h` under conjugation (`harrisDomainHom`), so that `G(ℝ)/K_∞` is the Library's
`StandardArchimedeanDomain`; its complexified Lie algebra is
`𝔨 = {(c, X) ∈ 𝔤 | X_d J_d = J_d X_d}`, and `G(ℝ)` acts on `𝔤` by `Ad(u, ν)(c, X) = (c, u X u⁻¹)`.

This file defines the pair `(𝔤, K_∞)` as a `HarishChandraPair`, essential unitarizability of a
`(𝔤, K_∞)`-module (a twist of an infinitesimally unitary module by a real power of the absolute
value of the similitude factor), and the condition that a representation of `𝔤` is the
differential of a representation of `G(ℝ)`. See `HarrisArchimedeanPair.md`.
-/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

universe v uV uW

/-! ## The complexified Lie algebra `ℂ × ∏ M_n(ℂ)` -/

/-- The complexified Lie algebra `𝔤 = ℂ × ∏_{i ∈ I} M_n(ℂ)` of the Harris similitude group:
the first coordinate is the derivative of the similitude factor, the second the derivative of
the matrices. The bracket is the commutator of the product algebra. -/
def HarrisLieAlgebra (n : ℕ) (I : Type v) : Type v :=
  ℂ × (I → Matrix (Fin n) (Fin n) ℂ)

namespace HarrisLieAlgebra

variable {n : ℕ} {I : Type v}

instance : Ring (HarrisLieAlgebra n I) :=
  inferInstanceAs (Ring (ℂ × (I → Matrix (Fin n) (Fin n) ℂ)))

instance : Algebra ℂ (HarrisLieAlgebra n I) :=
  inferInstanceAs (Algebra ℂ (ℂ × (I → Matrix (Fin n) (Fin n) ℂ)))

instance : LieRing (HarrisLieAlgebra n I) := LieRing.ofAssociativeRing

instance : LieAlgebra ℂ (HarrisLieAlgebra n I) := LieAlgebra.ofAssociativeAlgebra

/-- The element `(c, X)`. -/
def mk (c : ℂ) (X : I → Matrix (Fin n) (Fin n) ℂ) : HarrisLieAlgebra n I := (c, X)

/-- The similitude-factor coordinate `c` of `(c, X)`. -/
def factor (x : HarrisLieAlgebra n I) : ℂ :=
  Prod.fst (β := I → Matrix (Fin n) (Fin n) ℂ) x

/-- The matrix coordinate `X` of `(c, X)`. -/
def matrices (x : HarrisLieAlgebra n I) : I → Matrix (Fin n) (Fin n) ℂ :=
  Prod.snd (α := ℂ) x

@[simp] theorem factor_mk (c : ℂ) (X : I → Matrix (Fin n) (Fin n) ℂ) :
    (mk c X).factor = c := rfl

@[simp] theorem matrices_mk (c : ℂ) (X : I → Matrix (Fin n) (Fin n) ℂ) :
    (mk c X).matrices = X := rfl

@[ext] theorem ext {x y : HarrisLieAlgebra n I} (h₁ : x.factor = y.factor)
    (h₂ : x.matrices = y.matrices) : x = y :=
  Prod.ext h₁ h₂

@[simp] theorem matrices_mul (x y : HarrisLieAlgebra n I) :
    (x * y).matrices = x.matrices * y.matrices := rfl

@[simp] theorem factor_mul (x y : HarrisLieAlgebra n I) :
    (x * y).factor = x.factor * y.factor := rfl

@[simp] theorem matrices_sub (x y : HarrisLieAlgebra n I) :
    (x - y).matrices = x.matrices - y.matrices := rfl

theorem lie_def (x y : HarrisLieAlgebra n I) : ⁅x, y⁆ = x * y - y * x := rfl

@[simp] theorem matrices_lie (x y : HarrisLieAlgebra n I) :
    (⁅x, y⁆).matrices = x.matrices * y.matrices - y.matrices * x.matrices := rfl

end HarrisLieAlgebra

/-! ## The group `G(ℝ)`, its action on `𝔤`, and `K_∞` -/

variable (n : ℕ) (I : Type v) [DecidableEq I] (d : I)

/-- The real similitude group `G(ℝ)` of the matrix model: pairs `(u, ν)` with
`u σ(u) = ν` for the involution `harrisArchimedeanInvolution n I d`. -/
abbrev HarrisRealGroup : Type v :=
  (harrisArchimedeanInvolution n I d).similitudes

/-- `(u, ν) ↦ (1, u)`, a unit of the algebra `ℂ × ∏ M_n(ℂ)`. -/
def harrisLieUnit : HarrisRealGroup n I d →* (HarrisLieAlgebra n I)ˣ :=
  (Units.map (MonoidHom.inr ℂ (I → Matrix (Fin n) (Fin n) ℂ))).comp
    (harrisArchimedeanInvolution n I d).underlyingUnit

/-- The adjoint action `Ad(u, ν)(c, X) = (c, u X u⁻¹)` of `G(ℝ)` on `𝔤`. -/
def harrisAd : Representation ℂ (HarrisRealGroup n I d) (HarrisLieAlgebra n I) where
  toFun g := LinearMap.mulLeft ℂ (harrisLieUnit n I d g : HarrisLieAlgebra n I) ∘ₗ
    LinearMap.mulRight ℂ (↑(harrisLieUnit n I d g)⁻¹ : HarrisLieAlgebra n I)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    simp [mul_assoc]

theorem harrisAd_apply (g : HarrisRealGroup n I d) (x : HarrisLieAlgebra n I) :
    harrisAd n I d g x =
      (harrisLieUnit n I d g : HarrisLieAlgebra n I) * x *
        (↑(harrisLieUnit n I d g)⁻¹ : HarrisLieAlgebra n I) := by
  simp [harrisAd, mul_assoc]

@[simp] theorem matrices_harrisAd (g : HarrisRealGroup n I d) (x : HarrisLieAlgebra n I) :
    (harrisAd n I d g x).matrices =
      ((g.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) *
        x.matrices * ((g⁻¹ : HarrisRealGroup n I d).val.1 : I → Matrix (Fin n) (Fin n) ℂ) := by
  rw [harrisAd_apply, ← map_inv]
  rfl

theorem harrisAd_lie (g : HarrisRealGroup n I d) (x y : HarrisLieAlgebra n I) :
    harrisAd n I d g ⁅x, y⁆ = ⁅harrisAd n I d g x, harrisAd n I d g y⁆ := by
  simp only [harrisAd_apply, HarrisLieAlgebra.lie_def, mul_sub, sub_mul, mul_assoc,
    Units.inv_mul_cancel_left]

/-- `K_∞`: the stabilizer of the Harris homomorphism `h` under conjugation, equivalently its
centralizer (`ConjugationHom.stabilizer_eq_centralizer`). It contains the real points of the
centre, so it is not compact. -/
def harrisKInfinity : Subgroup (HarrisRealGroup n I d) :=
  MulAction.stabilizer (HarrisRealGroup n I d) (harrisDomainHom n I d)

/-- `h(i)` at the distinguished index is `-i J_d`. -/
theorem harrisDomainHom_I_distinguished :
    ((((harrisDomainHom n I d).hom (Units.mk0 Complex.I Complex.I_ne_zero)).val.1 :
        (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d =
      (-Complex.I) • signatureMatrix n (n - 1) := by
  change correctedComplexHom n (if d = d then n - 1 else n) Complex.I = _
  simp only [ite_true]
  rw [correctedComplexHom_apply]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, signatureMatrix, smul_eq_mul]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hab, signatureMatrix]

/-- An element of `K_∞` commutes at the distinguished index with the signature matrix
`J_d = diag(1, …, 1, -1)`. -/
theorem harrisKInfinity_commute {k : HarrisRealGroup n I d} (hk : k ∈ harrisKInfinity n I d) :
    ((k.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d *
        signatureMatrix n (n - 1) =
      signatureMatrix n (n - 1) *
        ((k.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d := by
  rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer,
    Subgroup.mem_centralizer_iff] at hk
  have h := hk _ ⟨Units.mk0 Complex.I Complex.I_ne_zero, rfl⟩
  have h' := congrFun (congrArg (fun x : HarrisRealGroup n I d =>
    ((x.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ)) h) d
  simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, Pi.mul_apply] at h'
  rw [harrisDomainHom_I_distinguished, Matrix.smul_mul, Matrix.mul_smul] at h'
  have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact (smul_right_injective _ hI h').symm

/-- The complexified Lie algebra `𝔨 = {(c, X) | X_d J_d = J_d X_d}` of `K_∞`. -/
def harrisKAlgebra : LieSubalgebra ℂ (HarrisLieAlgebra n I) where
  carrier := {x | x.matrices d * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * x.matrices d}
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) ℂ) * _ = _ * 0
    simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    change (x.matrices d + y.matrices d) * _ = _ * (x.matrices d + y.matrices d)
    rw [add_mul, mul_add, hx, hy]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    change (c • x.matrices d) * _ = _ * (c • x.matrices d)
    rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  lie_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [HarrisLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, sub_mul,
      mul_sub, mul_assoc, hy, ← mul_assoc, hx, mul_assoc (y.matrices d), hx, ← mul_assoc, hy,
      mul_assoc, mul_assoc]

theorem harrisAd_mem_kAlgebra (k : harrisKInfinity n I d) (x : HarrisLieAlgebra n I)
    (hx : x ∈ harrisKAlgebra n I d) : harrisAd n I d k x ∈ harrisKAlgebra n I d := by
  have hk := harrisKInfinity_commute n I d k.property
  have hk' := harrisKInfinity_commute n I d (inv_mem k.property)
  change (harrisAd n I d k x).matrices d * _ = _ * (harrisAd n I d k x).matrices d
  change x.matrices d * _ = _ * x.matrices d at hx
  rw [matrices_harrisAd, Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc,
    hk', ← mul_assoc (x.matrices d), hx, mul_assoc, ← mul_assoc, hk]
  simp only [mul_assoc]

/-! ## Tangent curves, the pair, and the conditions on modules -/

/-- `γ` is a curve in `G(ℝ)` through `1` with tangent vector `x = (c, X)` at `0`: `γ(0) = 1`,
the similitude factor `ν(γ(t))` has derivative `c` and the entries of the matrices of `γ(t)`
have derivatives the entries of `X`. -/
def IsHarrisTangent (γ : ℝ → HarrisRealGroup n I d) (x : HarrisLieAlgebra n I) : Prop :=
  γ 0 = 1 ∧
  HasDerivAt (fun t => ((((harrisArchimedeanInvolution n I d).multiplier (γ t) : ℝˣ) : ℝ) : ℂ))
    x.factor 0 ∧
  ∀ (i : I) (a b : Fin n), HasDerivAt
    (fun t => (((γ t).val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ)
      i a b) (x.matrices i a b) 0

/-- The real form `𝔤₀ = {(c, X) | c ∈ ℝ, X + σ(X) = c}` of `𝔤`, the Lie algebra of `G(ℝ)`. -/
def harrisRealForm : Set (HarrisLieAlgebra n I) :=
  {x | x.factor.im = 0 ∧ x.matrices + harrisArchimedeanInvolution n I d x.matrices =
    algebraMap ℝ (I → Matrix (Fin n) (Fin n) ℂ) x.factor.re}

/-- The pair `(𝔤, K_∞)` of the archimedean Harris similitude group: the pair data of the closed
subgroup `K_∞` of the matrix group `G(ℝ)`, with tangent curves the curves in `K_∞` that are
differentiable at `0` entrywise. -/
def harrisPair :
    Archimedean.HarishChandraPair (harrisKInfinity n I d) (HarrisLieAlgebra n I) where
  kAlgebra := harrisKAlgebra n I d
  realForm := harrisRealForm n I d
  ad := (harrisAd n I d).comp (harrisKInfinity n I d).subtype
  ad_lie k x y := harrisAd_lie n I d k x y
  ad_mem_kAlgebra k x hx := harrisAd_mem_kAlgebra n I d k x hx
  IsTangent γ x := IsHarrisTangent n I d (fun t => (γ t : HarrisRealGroup n I d)) x

variable {n I d}

/-- A `(𝔤, K_∞)`-module `(ρ, π)` is essentially unitarizable: for some real `t` there is a
positive definite Hermitian form with `⟨ρ(k) v, ρ(k) w⟩ = |ν(k)|^t ⟨v, w⟩` for `k ∈ K_∞` and
`⟨π(x) v, w⟩ + ⟨v, π(x) w⟩ = t c ⟨v, w⟩` for `x = (c, X)` in the real form `𝔤₀`. These are the
conditions saying that the twist of `(ρ, π)` by the character `|ν|^{-t/2}` of `G(ℝ)` (whose
differential is `(c, X) ↦ -(t/2) c`) is infinitesimally unitary (Knapp–Vogan 1995, (0.5)): the
`(𝔤, K_∞)`-module of a representation `π_∞` such that `π_∞ ⊗ |ν|^{-t/2}` is unitary has this
property. -/
def IsHarrisEssentiallyUnitarizable {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (harrisKInfinity n I d) V)
    (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ (t : ℝ) (b : InnerProductSpace.Core ℂ V),
    (∀ (k : harrisKInfinity n I d) (v w : V),
      b.inner (ρ k v) (ρ k w) =
        ((|(((harrisArchimedeanInvolution n I d).multiplier k : ℝˣ) : ℝ)| ^ t : ℝ) : ℂ) *
          b.inner v w) ∧
    ∀ x ∈ harrisRealForm n I d, ∀ v w : V,
      b.inner (π x v) w + b.inner v (π x w) = ((t * x.factor.re : ℝ) : ℂ) * b.inner v w

/-- `σ` is the differential of the representation `τ` of `G(ℝ)`: along every curve `γ` in
`G(ℝ)` through `1` with tangent vector `x`, every matrix coefficient `t ↦ ℓ(τ(γ(t)) w)` has
derivative `ℓ(σ(x) w)` at `0`. -/
def IsHarrisDifferential {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (HarrisRealGroup n I d) W)
    (σ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W) : Prop :=
  ∀ (γ : ℝ → HarrisRealGroup n I d) (x : HarrisLieAlgebra n I), IsHarrisTangent n I d γ x →
    ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (τ (γ t) w)) (ℓ (σ x w)) 0

/-- `HarishChandraPair.tensorCohomology` of `harrisPair` for `(ρ, π)` on `V` and, on `W`, the
restriction to `K_∞` of a representation `τ` of `G(ℝ)` with a representation `σ` of `𝔤`. It is
the relative cohomology `H^q(𝔤, K_∞; V ⊗ W)` when `(ρ, π)` and `(τ|_{K_∞}, σ)` are
`(𝔤, K_∞)`-modules; this is the case in Matsushima's formula, where `(ρ, π)` is the
`(𝔤, K_∞)`-module of a representation of `G(ℝ)`, `τ` is a finite-dimensional representation of
`G(ℝ)` and `σ` is its complexified differential (`IsHarrisDifferential τ σ`). -/
abbrev harrisTensorCohomology {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (harrisKInfinity n I d) V)
    (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : Representation ℂ (HarrisRealGroup n I d) W)
    (σ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ) : Type _ :=
  (harrisPair n I d).tensorCohomology ρ π (τ.comp (harrisKInfinity n I d).subtype) σ q

end Langlands.Shimura
