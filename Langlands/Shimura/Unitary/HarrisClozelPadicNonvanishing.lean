import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Shimura.Unitary.UnitaryTwistedNorm
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The non-vanishing of twisted traces at the finite places of Clozel's descent

At a finite place `v` of the totally real field that is inert or ramified in the CM field, the
descent of Clozel (1991), §4.4, compares the twisted trace formula of `GL_n` over the quadratic
extension `E_v / k_v` with the trace formula of the quasi-split unitary group `U` in `n`
variables. To isolate a `θ`-stable representation `Π` of `GL_n(E_v)`, it needs a test function
`φ` on `GL_n(E_v)` with `θ`-regular support and a function `f` on `U(k_v)` associated with `φ`
such that the twisted trace `tr(Π(φ) I)` is not zero (Clozel 1991, p. 130, from Lemma 4.10 and the
non-vanishing of the twisted character of `Π` on the regular set). This file states that input,
`HarrisClozelTwistedTraceNonvanishing`, for every quadratic extension of nonarchimedean local
fields of characteristic zero. It does not prove it.

The model is `M_n(E)` over `k` with the involution `X ↦ J c(X)ᵀ J`, where `c` is the nontrivial
automorphism of `E / k` and `J` is the antidiagonal matrix; its unitary group is the quasi-split
unitary group of the hermitian form with matrix `J`, and `θ(g) = J c(g)ᵀ⁻¹ J` on `GL_n(E)`.
See `HarrisClozelPadicNonvanishing.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace

open AlgebraInvolution Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.HarmonicAnalysis Langlands.JacquetLanglands

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

/-! ## The quasi-split involution -/

section Involution

variable {k E : Type*} [Field k] [Field E] [Algebra k E] (n : ℕ)

/-- The antidiagonal matrix `J`, with `J i j = 1` if `i + j = n - 1` and `0` otherwise. -/
def antidiagonal : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => if j = i.rev then 1 else 0

theorem antidiagonal_mul_self : antidiagonal (E := E) n * antidiagonal n = 1 := by
  ext i j
  simp only [antidiagonal, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i.rev]
  · simp only [Fin.rev_rev, ite_true]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [hb]
  · simp

theorem antidiagonal_transpose : (antidiagonal (E := E) n)ᵀ = antidiagonal n := by
  ext i j
  simp only [antidiagonal, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : j = i.rev
  · simp [h]
  · have h' : ¬ i = j.rev := fun h' => h (by rw [h', Fin.rev_rev])
    simp [h, h']

variable {n}

theorem antidiagonal_map (c : E ≃ₐ[k] E) : (antidiagonal n).map c = antidiagonal (E := E) n := by
  ext i j
  simp only [antidiagonal, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

variable (n)

/-- The `k`-linear map `X ↦ J c(X)ᵀ J` of `M_n(E)`. -/
def quasiSplitLinear (c : E ≃ₐ[k] E) : Matrix (Fin n) (Fin n) E →ₗ[k] Matrix (Fin n) (Fin n) E where
  toFun X := antidiagonal n * (X.map c)ᵀ * antidiagonal n
  map_add' X Y := by
    rw [Matrix.map_add _ (map_add c), Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    have h : (r • X).map c = r • X.map c := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, map_smul]
    rw [h, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- **The quasi-split involution** `X ↦ J c(X)ᵀ J` of `M_n(E)` over `k`, for an automorphism `c`
of `E` over `k` with `c ∘ c = id`. Its unitary group is the group of `g ∈ GL_n(E)` with
`c(g)ᵀ J g = J`, the unitary group of the hermitian form with matrix `J`; for the nontrivial
automorphism of a quadratic extension this is the quasi-split unitary group in `n` variables. -/
def quasiSplitInvolution (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x) :
    AlgebraInvolution k (Matrix (Fin n) (Fin n) E) where
  linear := quasiSplitLinear n c
  map_one := by
    change antidiagonal n * ((1 : Matrix (Fin n) (Fin n) E).map c)ᵀ * antidiagonal n = 1
    rw [Matrix.map_one _ (map_zero c) (map_one c), Matrix.transpose_one, Matrix.mul_one,
      antidiagonal_mul_self]
  map_mul X Y := by
    change antidiagonal n * ((X * Y).map c)ᵀ * antidiagonal n =
      (antidiagonal n * (Y.map c)ᵀ * antidiagonal n) * (antidiagonal n * (X.map c)ᵀ * antidiagonal n)
    have hm : (X * Y).map c = X.map c * Y.map c := Matrix.map_mul (f := (c : E →+* E))
    rw [hm, Matrix.transpose_mul]
    have hJ := antidiagonal_mul_self (E := E) n
    calc antidiagonal n * ((Y.map c)ᵀ * (X.map c)ᵀ) * antidiagonal n
        = antidiagonal n * (Y.map c)ᵀ * (antidiagonal n * antidiagonal n) * (X.map c)ᵀ *
            antidiagonal n := by rw [hJ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (antidiagonal n * (Y.map c)ᵀ * antidiagonal n) *
            (antidiagonal n * (X.map c)ᵀ * antidiagonal n) := by simp only [Matrix.mul_assoc]
  involutive X := by
    change antidiagonal n * ((antidiagonal n * (X.map c)ᵀ * antidiagonal n).map c)ᵀ *
      antidiagonal n = X
    have hm : (antidiagonal n * (X.map c)ᵀ * antidiagonal n).map c =
        antidiagonal n * Xᵀ * antidiagonal n := by
      have e : ∀ A B : Matrix (Fin n) (Fin n) E, (A * B).map c = A.map c * B.map c :=
        fun A B => Matrix.map_mul (f := (c : E →+* E))
      rw [e, e]
      have h1 : (antidiagonal (E := E) n).map c = antidiagonal n := antidiagonal_map c
      have h2 : ((X.map c)ᵀ).map c = Xᵀ := by
        ext i j
        simp [hc]
      rw [h1, h2]
    rw [hm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      antidiagonal_transpose]
    have hJ := antidiagonal_mul_self (E := E) n
    calc antidiagonal n * (antidiagonal n * (X * antidiagonal n)) * antidiagonal n
        = (antidiagonal n * antidiagonal n) * X * (antidiagonal n * antidiagonal n) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hJ, Matrix.one_mul, Matrix.mul_one]

end Involution

/-! ## Stable orbital integrals and association -/

section Association

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
variable [TopologicalSpace E] [IsTopologicalRing E]
variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
variable (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E))

/-- Measures `μ` on `H` and `μ'` on `H'`, two groups mapped to `GL_n(E)` by `ι` and `ι'`, match
through conjugation: some `x ∈ GL_n(E)` conjugates `a` to `b`, and the image of `μ` under
`h ↦ x⁻¹ ι(h) x` is the image of `μ'` under `ι'`. -/
def IsConjugateTransport {H H' : Type*} [MeasurableSpace H] [MeasurableSpace H']
    (ι : H → GeneralLinear n E) (ι' : H' → GeneralLinear n E) (a b : GeneralLinear n E)
    (μ : Measure H) (μ' : Measure H') : Prop :=
  ∃ x : GeneralLinear n E, x⁻¹ * a * x = b ∧
    μ.map (fun h => x⁻¹ * ι h * x) = μ'.map ι'

/-- The centralizer `U_γ` of `γ` in the unitary group `U` of `σ`. -/
abbrev unitaryCentralizer (γ : σ.unitary) : Subgroup σ.unitary :=
  twistedCentralizer (MonoidHom.id σ.unitary) γ

/-- The `θ`-centralizer `{x | x⁻¹ δ θ(x) = δ}` of `δ ∈ GL_n(E)`, for `θ(x) = σ(x)⁻¹`. -/
abbrev thetaCentralizer (δ : GeneralLinear n E) : Subgroup (GeneralLinear n E) :=
  twistedCentralizer σ.inverseUnits δ

/-- The measures of an orbit of a group `X` mapped to `GL_n(E)` by `ι`, at a point whose image
`a` is conjugate to `γ ∈ U`: a right-invariant Haar measure on the centralizer `H`, transported
by conjugation to the reference measure `μγ` on `U_γ`, and a quotient measure on `H \ X`
compatible with `μ`. -/
structure OrbitMeasures {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (H : Subgroup X)
    (ι : X → GeneralLinear n E) (a : GeneralLinear n E) (γ : σ.unitary)
    (μγ : Measure (unitaryCentralizer σ γ)) where
  /-- The Haar measure on the centralizer. -/
  centralizer : Measure H
  [haar : IsHaarMeasure centralizer]
  [rightInvariant : IsMulRightInvariant centralizer]
  transport : IsConjugateTransport (fun h : H => ι h)
    (fun t : unitaryCentralizer σ γ => ((t : σ.unitary) : GeneralLinear n E)) a γ centralizer μγ
  /-- The measure on the space of left cosets `H \ X`. -/
  quotient : Measure (LeftQuotient H)
  compatible : IsCompatible H μ centralizer quotient

/-- A complete set of representatives of the `U`-conjugacy classes in the stable class of `γ`,
the points of `U` conjugate to `γ` in `GL_n(E)`, with orbit measures transported from `μγ`. -/
structure UnitaryStableClass (μU : Measure σ.unitary) (γ : σ.unitary)
    (μγ : Measure (unitaryCentralizer σ γ)) where
  /-- The number of conjugacy classes in the stable class. -/
  size : ℕ
  /-- The representatives. -/
  representatives : Fin size → σ.unitary
  stablyConjugate (i : Fin size) :
    IsConj (γ : GeneralLinear n E) (representatives i : GeneralLinear n E)
  distinct : Pairwise fun i j => ¬ IsConj (representatives i) (representatives j)
  exhaustive (γ' : σ.unitary) : IsConj (γ : GeneralLinear n E) (γ' : GeneralLinear n E) →
    ∃ i, IsConj (representatives i) γ'
  /-- The orbit measures at each representative. -/
  orbit (i : Fin size) : OrbitMeasures σ μU (unitaryCentralizer σ (representatives i))
    (fun u => (u : GeneralLinear n E)) (representatives i : GeneralLinear n E) γ μγ

variable {σ} in
/-- The stable orbital integral `SO_γ(f) = ∑_i O_{γ_i}(f)`. -/
def UnitaryStableClass.stableOrbitalIntegral {μU : Measure σ.unitary} {γ : σ.unitary}
    {μγ : Measure (unitaryCentralizer σ γ)} (M : UnitaryStableClass σ μU γ μγ)
    (f : σ.unitary → ℂ) : ℂ :=
  ∑ i, orbitalIntegral (M.representatives i) (M.orbit i).quotient f

/-- A complete set of representatives of the `θ`-conjugacy classes of `GL_n(E)` whose norm
`N δ = δ θ(δ)` is conjugate in `GL_n(E)` to `γ ∈ U`, with orbit measures transported from `μγ`
through the norm. -/
structure TwistedStableClass (μG : Measure (GeneralLinear n E)) (γ : σ.unitary)
    (μγ : Measure (unitaryCentralizer σ γ)) where
  /-- The number of `θ`-conjugacy classes. -/
  size : ℕ
  /-- The representatives. -/
  representatives : Fin size → GeneralLinear n E
  norm (i : Fin size) : IsConj (σ.twistedNorm (representatives i)) (γ : GeneralLinear n E)
  distinct : Pairwise fun i j =>
    ¬ IsTwistedConjugate ⊤ σ.inverseUnits (representatives i) (representatives j)
  exhaustive (δ : GeneralLinear n E) : IsConj (σ.twistedNorm δ) (γ : GeneralLinear n E) →
    ∃ i, IsTwistedConjugate ⊤ σ.inverseUnits (representatives i) δ
  /-- The orbit measures at each representative. -/
  orbit (i : Fin size) : OrbitMeasures σ μG (thetaCentralizer σ (representatives i)) id
    (σ.twistedNorm (representatives i)) γ μγ

variable {σ} in
/-- The stable twisted orbital integral `SO_{δθ}(φ) = ∑_i O_{δ_i θ}(φ)` over the `θ`-classes
whose norm is the stable class of `γ`. -/
def TwistedStableClass.stableOrbitalIntegral {μG : Measure (GeneralLinear n E)}
    {γ : σ.unitary} {μγ : Measure (unitaryCentralizer σ γ)} (M : TwistedStableClass σ μG γ μγ)
    (φ : GeneralLinear n E → ℂ) : ℂ :=
  ∑ i, twistedOrbitalIntegral σ.inverseUnits (M.representatives i) (M.orbit i).quotient φ

/-- **Association** (Clozel 1991, (4.15)(i)), for Haar measures `μG` on `GL_n(E)` and `μU` on the
unitary group `U` of `σ`: at every regular semisimple `γ ∈ U`, for every right-invariant Haar
measure `μγ` on `U_γ` and all orbit measures transported from it, `SO_γ(f) = 0` if `γ` is not a
norm `N δ = δ θ(δ)` up to conjugacy in `GL_n(E)`, and `SO_γ(f) = SO_{δθ}(φ)` if it is. -/
def IsAssociated (μG : Measure (GeneralLinear n E)) (μU : Measure σ.unitary)
    (φ : GeneralLinear n E → ℂ) (f : σ.unitary → ℂ) : Prop :=
  ∀ γ : σ.unitary, IsRegularSemisimple (γ : GeneralLinear n E) →
    ∀ (μγ : Measure (unitaryCentralizer σ γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
      (M : UnitaryStableClass σ μU γ μγ),
      ((∀ δ : GeneralLinear n E, ¬ IsConj (σ.twistedNorm δ) (γ : GeneralLinear n E)) →
        M.stableOrbitalIntegral f = 0) ∧
      ∀ δ : GeneralLinear n E, IsConj (σ.twistedNorm δ) (γ : GeneralLinear n E) →
        ∀ M' : TwistedStableClass σ μG γ μγ,
          M.stableOrbitalIntegral f = M'.stableOrbitalIntegral φ

end Association

/-! ## Regular support -/

section Support

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
variable (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E))

/-- `φ` is supported in the `θ`-regular set: `φ(δ) ≠ 0` implies that the norm `δ θ(δ)` is
regular semisimple. -/
def IsThetaRegularSupported (φ : GeneralLinear n E → ℂ) : Prop :=
  ∀ δ : GeneralLinear n E, φ δ ≠ 0 → IsRegularSemisimple (σ.twistedNorm δ)

end Support

/-! ## The statement -/

/-- **The non-vanishing of twisted traces** (Clozel 1991, p. 130, with Lemma 4.10). Let `k` be a
nonarchimedean local field of characteristic zero, `E` a quadratic extension of `k` with its
module topology, `c` the nontrivial automorphism of `E / k`, `n : ℕ`, and `U` the quasi-split
unitary group of the involution `σ : X ↦ J c(X)ᵀ J` of `M_n(E)`, with `θ(g) = σ(g)⁻¹` on
`GL_n(E)`. For every irreducible admissible representation `ρ` of `GL_n(E)` on a complex vector
space `V`, every `θ`-intertwiner `I` (`I ∘ ρ(g) = ρ(θ g) ∘ I`) and all Haar measures `μG` on
`GL_n(E)` and `μU` on `U` (Borel σ-algebras), there are a Schwartz–Bruhat function `φ` on
`GL_n(E)` supported in the `θ`-regular set and a locally constant compactly supported function
`f` on `U`, associated with `φ` for `μG` and `μU`, such that `tr(ρ(φ) ∘ I) ≠ 0`, computed with
`μG`. -/
def HarrisClozelTwistedTraceNonvanishing : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [CharZero k] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra k E] [FiniteDimensional k E] [IsModuleTopology k E],
    Module.finrank k E = 2 →
    ∀ (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x), c ≠ AlgEquiv.refl →
    ∀ n : ℕ,
    haveI := LocalFieldTopology.generalLinear_t2Space E n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n E) V)
      (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∀ I : Representation.Equiv ρ
          (ρ.comp (quasiSplitInvolution n c hc).inverseUnits.toMonoidHom),
      ∀ (μG : Measure (GeneralLinear n E)) [μG.IsHaarMeasure]
        (μU : Measure (quasiSplitInvolution n c hc).unitary) [μU.IsHaarMeasure],
        ∃ (φ : SchwartzBruhat (GeneralLinear n E))
          (f : SchwartzBruhat (quasiSplitInvolution n c hc).unitary),
          IsThetaRegularSupported (quasiSplitInvolution n c hc) (φ : GeneralLinear n E → ℂ) ∧
          IsAssociated (quasiSplitInvolution n c hc) μG μU (φ : GeneralLinear n E → ℂ)
            (f : (quasiSplitInvolution n c hc).unitary → ℂ) ∧
          Langlands.BaseChange.twistedDistribution μG ρ hρ I.toLinearMap φ ≠ 0

end Langlands.Shimura.ClozelPadicPlace
