import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Hermitian gradings of a pair `(𝔤, K)`

A Hermitian grading of a pair `(𝔤, K)` is an element `H₀` of `𝔨`, fixed by `Ad(K)`, such that
`ad H₀` is diagonalizable on `𝔤` with eigenvalues in `{−1, 0, 1}` and `𝔨` is its
`0`-eigenspace. The eigenspaces `𝔭⁺` and `𝔭⁻` for `1` and `−1` are abelian, stable under `𝔨`
and `K`, and `[𝔭⁺, 𝔭⁻] ⊆ 𝔨`. This is the structure of the complexified Lie algebra of a group
of Hermitian type, with `H₀ = −i Z₀` for the element `Z₀` of the centre of the Lie algebra of
`K` defining the complex structure (`ad Z₀ = i` on `𝔭⁺`, `−i` on `𝔭⁻`, `0` on `𝔨`).

The file defines `HermitianGrading`, the eigenspaces `plus = 𝔭⁺` and `minus = 𝔭⁻`, the
projections of `𝔤` onto `𝔭⁺`, `𝔨` and `𝔭⁻` (polynomials in `ad H₀`, since
`(ad H₀)³ = ad H₀`), and, for a finite family of pairs `(aᵢ, bᵢ)` (the Casimir data of
`WignerLemma`), the parts `Ω_𝔨 = Σᵢ pr₀(aᵢ) pr₀(bᵢ) ∈ U(𝔨)` and
`Z = Σᵢ [pr₊(aᵢ), pr₋(bᵢ)] ∈ 𝔨` of the Casimir element. It also defines the actions of `K` on
`U(𝔤)` and `U(𝔨)`, the inclusion `U(𝔨) → U(𝔤)`, the left ideal `U(𝔤) 𝔭⁻`, and the condition
`IsCentreKPart z u` on an element `u ∈ U(𝔨)` attached to an element `z ∈ U(𝔤)`. See
`HermitianGrading.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uι

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]

/-! ## The group `K` acting on enveloping algebras -/

namespace HarishChandraPair

variable (P : HarishChandraPair K L)

/-- `Ad(k)` as a Lie algebra endomorphism of `𝔤`. -/
def adLieHom (k : K) : L →ₗ⁅ℂ⁆ L :=
  { P.ad k with map_lie' := fun {X Y} => P.ad_lie k X Y }

@[simp]
theorem adLieHom_apply (k : K) (X : L) : P.adLieHom k X = P.ad k X :=
  rfl

/-- `Ad(k)` restricted to `𝔨`, as a Lie algebra endomorphism of `𝔨`. -/
def kAdLieHom (k : K) : P.kAlgebra →ₗ⁅ℂ⁆ P.kAlgebra where
  toFun X := ⟨P.ad k X, P.ad_mem_kAlgebra k X X.2⟩
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp
  map_lie' {X Y} := by ext; exact P.ad_lie k X Y

@[simp]
theorem coe_kAdLieHom_apply (k : K) (X : P.kAlgebra) : (P.kAdLieHom k X : L) = P.ad k X :=
  rfl

/-- The action of `k ∈ K` on `U(𝔤)`: the algebra endomorphism extending `Ad(k)`. -/
def envelopingAd (k : K) :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (P.adLieHom k))

/-- The action of `k ∈ K` on `U(𝔨)`: the algebra endomorphism extending `Ad(k)` on `𝔨`. -/
def envelopingAdK (k : K) :
    UniversalEnvelopingAlgebra ℂ P.kAlgebra →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ P.kAlgebra :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (P.kAdLieHom k))

/-- The algebra map `U(𝔨) → U(𝔤)` induced by the inclusion `𝔨 ⊆ 𝔤`. -/
def envelopingKInclusion :
    UniversalEnvelopingAlgebra ℂ P.kAlgebra →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp P.kAlgebra.incl)

end HarishChandraPair

/-! ## Hermitian gradings -/

/-- **A Hermitian grading** of the pair `P = (𝔤, K)`: an element `H₀ ∈ 𝔤` fixed by every
`Ad(k)`, such that `ad H₀` is diagonalizable with eigenvalues in `{−1, 0, 1}` (the sum of its
eigenspaces for `−1`, `0` and `1` is `𝔤`) and `𝔨` is the `0`-eigenspace of `ad H₀`
(`X ∈ 𝔨 ↔ [H₀, X] = 0`). In particular `H₀ ∈ 𝔨` (`HermitianGrading.element_mem_kAlgebra`). -/
structure HermitianGrading (P : HarishChandraPair K L) where
  /-- The grading element `H₀`. -/
  element : L
  /-- `Ad(k) H₀ = H₀` for every `k ∈ K`. -/
  ad_element : ∀ k : K, P.ad k element = element
  /-- `ad H₀` is diagonalizable with eigenvalues in `{−1, 0, 1}`. -/
  eigenspace_sup : Module.End.eigenspace (LieAlgebra.ad ℂ L element) (-1) ⊔
      Module.End.eigenspace (LieAlgebra.ad ℂ L element) 0 ⊔
      Module.End.eigenspace (LieAlgebra.ad ℂ L element) 1 = ⊤
  /-- `𝔨` is the `0`-eigenspace of `ad H₀`. -/
  mem_kAlgebra_iff : ∀ X : L, X ∈ P.kAlgebra ↔ ⁅element, X⁆ = 0

namespace HermitianGrading

variable {P : HarishChandraPair K L} (G : HermitianGrading P)

/-- `ad H₀` as an endomorphism of `𝔤`. -/
abbrev adElement : Module.End ℂ L :=
  LieAlgebra.ad ℂ L G.element

/-- `𝔭⁺`: the eigenspace of `ad H₀` for the eigenvalue `1`. -/
def plus : Submodule ℂ L :=
  Module.End.eigenspace G.adElement 1

/-- `𝔭⁻`: the eigenspace of `ad H₀` for the eigenvalue `−1`. -/
def minus : Submodule ℂ L :=
  Module.End.eigenspace G.adElement (-1)

theorem mem_plus_iff {X : L} : X ∈ G.plus ↔ ⁅G.element, X⁆ = X := by
  simp [plus]

theorem mem_minus_iff {X : L} : X ∈ G.minus ↔ ⁅G.element, X⁆ = -X := by
  simp [minus]

theorem element_mem_kAlgebra : G.element ∈ P.kAlgebra :=
  (G.mem_kAlgebra_iff _).mpr (lie_self _)

/-- `(ad H₀)³ = ad H₀`. -/
theorem lie_lie_lie (X : L) :
    ⁅G.element, ⁅G.element, ⁅G.element, X⁆⁆⁆ = ⁅G.element, X⁆ := by
  have hX : X ∈ (⊤ : Submodule ℂ L) := Submodule.mem_top
  rw [← G.eigenspace_sup] at hX
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hX
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at ha hb hz
  simp only [lie_add, ha, hb, hz, lie_neg, neg_neg, zero_smul, lie_zero, one_smul,
    neg_one_smul]

/-- The projection of `𝔤` onto `𝔭⁺` along `𝔨 ⊕ 𝔭⁻`: `½ ((ad H₀)² + ad H₀)`. -/
def projPlus : L →ₗ[ℂ] L :=
  (2⁻¹ : ℂ) • (G.adElement * G.adElement + G.adElement)

/-- The projection of `𝔤` onto `𝔨` along `𝔭⁺ ⊕ 𝔭⁻`: `1 − (ad H₀)²`. -/
def projZero : L →ₗ[ℂ] L :=
  1 - G.adElement * G.adElement

/-- The projection of `𝔤` onto `𝔭⁻` along `𝔭⁺ ⊕ 𝔨`: `½ ((ad H₀)² − ad H₀)`. -/
def projMinus : L →ₗ[ℂ] L :=
  (2⁻¹ : ℂ) • (G.adElement * G.adElement - G.adElement)

theorem projPlus_apply (X : L) :
    G.projPlus X = (2⁻¹ : ℂ) • (⁅G.element, ⁅G.element, X⁆⁆ + ⁅G.element, X⁆) := by
  simp [projPlus]

theorem projZero_apply (X : L) : G.projZero X = X - ⁅G.element, ⁅G.element, X⁆⁆ := by
  simp [projZero]

theorem projMinus_apply (X : L) :
    G.projMinus X = (2⁻¹ : ℂ) • (⁅G.element, ⁅G.element, X⁆⁆ - ⁅G.element, X⁆) := by
  simp [projMinus]

theorem projPlus_mem_plus (X : L) : G.projPlus X ∈ G.plus := by
  rw [mem_plus_iff, projPlus_apply, lie_smul, lie_add, G.lie_lie_lie, add_comm]

theorem projZero_mem_kAlgebra (X : L) : G.projZero X ∈ P.kAlgebra := by
  rw [G.mem_kAlgebra_iff, projZero_apply, lie_sub, G.lie_lie_lie, sub_self]

theorem projMinus_mem_minus (X : L) : G.projMinus X ∈ G.minus := by
  rw [mem_minus_iff, projMinus_apply, lie_smul, lie_sub, G.lie_lie_lie, ← smul_neg, neg_sub]

/-- `[𝔨, 𝔭⁻] ⊆ 𝔭⁻`. -/
theorem lie_mem_minus {X Y : L} (hX : X ∈ P.kAlgebra) (hY : Y ∈ G.minus) :
    ⁅X, Y⁆ ∈ G.minus := by
  rw [mem_minus_iff] at hY ⊢
  rw [leibniz_lie, (G.mem_kAlgebra_iff X).mp hX, zero_lie, zero_add, hY, lie_neg]

/-- `[𝔨, 𝔭⁺] ⊆ 𝔭⁺`. -/
theorem lie_mem_plus {X Y : L} (hX : X ∈ P.kAlgebra) (hY : Y ∈ G.plus) :
    ⁅X, Y⁆ ∈ G.plus := by
  rw [mem_plus_iff] at hY ⊢
  rw [leibniz_lie, (G.mem_kAlgebra_iff X).mp hX, zero_lie, zero_add, hY]

/-- `[𝔭⁺, 𝔭⁻] ⊆ 𝔨`. -/
theorem lie_plus_minus_mem_kAlgebra {X Y : L} (hX : X ∈ G.plus) (hY : Y ∈ G.minus) :
    ⁅X, Y⁆ ∈ P.kAlgebra := by
  rw [mem_plus_iff] at hX
  rw [mem_minus_iff] at hY
  rw [G.mem_kAlgebra_iff, leibniz_lie, hX, hY, lie_neg, add_neg_cancel]

/-- `Ad(k) 𝔭⁻ ⊆ 𝔭⁻`. -/
theorem ad_mem_minus (k : K) {Y : L} (hY : Y ∈ G.minus) : P.ad k Y ∈ G.minus := by
  rw [mem_minus_iff] at hY ⊢
  rw [← G.ad_element k, ← P.ad_lie, hY, map_neg]

/-- `𝔭⁻` is abelian: `[Y, Y']` would be an eigenvector of `ad H₀` for `−2`, and
`(ad H₀)³ = ad H₀`. -/
theorem lie_minus_minus {Y Y' : L} (hY : Y ∈ G.minus) (hY' : Y' ∈ G.minus) : ⁅Y, Y'⁆ = 0 := by
  rw [mem_minus_iff] at hY hY'
  have h : ⁅G.element, ⁅Y, Y'⁆⁆ = (-2 : ℂ) • ⁅Y, Y'⁆ := by
    rw [leibniz_lie, hY, hY', neg_lie, lie_neg, show (-2 : ℂ) = -1 + -1 by norm_num, add_smul,
      neg_one_smul]
  have h3 := G.lie_lie_lie ⁅Y, Y'⁆
  simp only [h, lie_smul, smul_smul] at h3
  rw [← sub_eq_zero, ← sub_smul] at h3
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

/-- `𝔭⁺` is abelian: `[X, X']` would be an eigenvector of `ad H₀` for `2`, and
`(ad H₀)³ = ad H₀`. -/
theorem lie_plus_plus {X X' : L} (hX : X ∈ G.plus) (hX' : X' ∈ G.plus) : ⁅X, X'⁆ = 0 := by
  rw [mem_plus_iff] at hX hX'
  have h : ⁅G.element, ⁅X, X'⁆⁆ = (2 : ℂ) • ⁅X, X'⁆ := by
    rw [leibniz_lie, hX, hX', two_smul]
  have h3 := G.lie_lie_lie ⁅X, X'⁆
  simp only [h, lie_smul, smul_smul] at h3
  rw [← sub_eq_zero, ← sub_smul] at h3
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

/-- `ad X` restricted to `𝔭⁻`, for `X ∈ 𝔨`. -/
def minusBracket (X : P.kAlgebra) : G.minus →ₗ[ℂ] G.minus where
  toFun Y := ⟨⁅(X : L), (Y : L)⁆, G.lie_mem_minus X.2 Y.2⟩
  map_add' Y Y' := by ext; simp [lie_add]
  map_smul' c Y := by ext; simp [lie_smul]

@[simp]
theorem coe_minusBracket_apply (X : P.kAlgebra) (Y : G.minus) :
    (G.minusBracket X Y : L) = ⁅(X : L), (Y : L)⁆ :=
  rfl

/-- `Ad(k)` restricted to `𝔭⁻`. -/
def minusAd (k : K) : G.minus →ₗ[ℂ] G.minus :=
  (P.ad k).restrict fun _ hY => G.ad_mem_minus k hY

@[simp]
theorem coe_minusAd_apply (k : K) (Y : G.minus) : (G.minusAd k Y : L) = P.ad k Y :=
  rfl

/-! ## The parts of the Casimir element -/

variable {ι : Type uι} [Fintype ι]

/-- The `𝔨`-components `pr₀(cᵢ)` of a family `c` of elements of `𝔤`. -/
def kFamily (c : ι → L) (i : ι) : P.kAlgebra :=
  ⟨G.projZero (c i), G.projZero_mem_kAlgebra _⟩

/-- The `𝔭⁻`-components `pr₋(cᵢ)` of a family `c` of elements of `𝔤`. -/
def minusFamily (c : ι → L) (i : ι) : G.minus :=
  ⟨G.projMinus (c i), G.projMinus_mem_minus _⟩

/-- `Ω_𝔨 = Σᵢ pr₀(aᵢ) pr₀(bᵢ) ∈ U(𝔨)`: the image in `U(𝔨)` of the component in `𝔨 ⊗ 𝔨` of the
tensor `Σᵢ aᵢ ⊗ bᵢ`. -/
def kCasimir (a b : ι → L) : UniversalEnvelopingAlgebra ℂ P.kAlgebra :=
  ∑ i, UniversalEnvelopingAlgebra.ι ℂ (G.kFamily a i) *
    UniversalEnvelopingAlgebra.ι ℂ (G.kFamily b i)

/-- `Z = Σᵢ [pr₊(aᵢ), pr₋(bᵢ)] ∈ 𝔨`: the bracket of the component in `𝔭⁺ ⊗ 𝔭⁻` of the tensor
`Σᵢ aᵢ ⊗ bᵢ`. For dual bases `X_a` of `𝔭⁺` and `Y^a` of `𝔭⁻` of an invariant form whose
Casimir tensor is `Σᵢ aᵢ ⊗ bᵢ`, it is `Σ_a [X_a, Y^a]`. -/
def casimirBracket (a b : ι → L) : P.kAlgebra :=
  ⟨∑ i, ⁅G.projPlus (a i), G.projMinus (b i)⁆,
    P.kAlgebra.toSubmodule.sum_mem fun _ _ =>
      G.lie_plus_minus_mem_kAlgebra (G.projPlus_mem_plus _) (G.projMinus_mem_minus _)⟩

/-- `Ω_𝔨 − Z ∈ U(𝔨)`. -/
def casimirKPart (a b : ι → L) : UniversalEnvelopingAlgebra ℂ P.kAlgebra :=
  G.kCasimir a b - UniversalEnvelopingAlgebra.ι ℂ (G.casimirBracket a b)

/-! ## The left ideal `U(𝔤) 𝔭⁻` and the `𝔨`-part of central elements -/

/-- The left ideal `U(𝔤) 𝔭⁻` of `U(𝔤)` generated by `𝔭⁻`. -/
def minusLeftIdeal :
    Submodule (UniversalEnvelopingAlgebra ℂ L) (UniversalEnvelopingAlgebra ℂ L) :=
  Submodule.span (UniversalEnvelopingAlgebra ℂ L)
    (UniversalEnvelopingAlgebra.ι ℂ '' (G.minus : Set L))

/-- `u ∈ U(𝔨)` is a `𝔨`-part of `z ∈ U(𝔤)`: `u` commutes with `U(𝔨)` (equivalently with `𝔨`),
is fixed by the action of `K` on `U(𝔨)`, and `z − u ∈ U(𝔤) 𝔭⁻`, with `u` mapped to `U(𝔤)` by the
inclusion `U(𝔨) → U(𝔤)`. -/
def IsCentreKPart (z : UniversalEnvelopingAlgebra ℂ L)
    (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra) : Prop :=
  u ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra) ∧
    (∀ k : K, P.envelopingAdK k u = u) ∧
    z - P.envelopingKInclusion u ∈ G.minusLeftIdeal

end HermitianGrading

/-- The Casimir element `Ω = Σᵢ aᵢ bᵢ ∈ U(𝔤)` of a finite family of pairs `(aᵢ, bᵢ)`. In a
representation `π` it acts by `casimirOperator a b π`. -/
def casimirElement {ι : Type uι} [Fintype ι] (a b : ι → L) : UniversalEnvelopingAlgebra ℂ L :=
  ∑ i, UniversalEnvelopingAlgebra.ι ℂ (a i) * UniversalEnvelopingAlgebra.ι ℂ (b i)

end Langlands.Archimedean
