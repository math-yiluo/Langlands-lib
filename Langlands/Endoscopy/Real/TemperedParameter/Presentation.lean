import Langlands.Endoscopy.Real.TemperedParameter.Unitary
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups
import Langlands.Representation.RealReductive.TemperedEmbeddingStatement
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # Bounded parameters of irreducible tempered representations of the real classical groups

The parameter of an irreducible unitary tempered representation `π` is read off from a
Knapp–Zuckerman presentation `π ≅ Ind_P(δ ⊗ e^ν)` (fine basic data, imaginary `ν`) through the
weights of the compact Cartan subalgebra of `M` and of the split component `𝔞` in the standard
representation, the Harish-Chandra parameter of `δ` and the signs of `δ` on the `GL_1(ℝ)`
blocks. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Langlands.RealReductive Langlands.Endoscopy.GenericIntertwining MeasureTheory Complex
open scoped _root_.Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

/-! ## Presentations, constituents and weight bases -/

section Generic

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A constituent of `δ` on the identity component `M⁰` of `M = P.zeroLeviSubgroup`: a nonzero
closed `M⁰`-invariant subspace on which `δ` is a limit of discrete series, or a discrete series,
of `M⁰` with compact Cartan subalgebra `cartan` and Harish-Chandra parameter `lam`. -/
structure Constituent (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    where
  V : Submodule ℂ δ.Space
  closed : IsClosed (V : Set δ.Space)
  invariant : ∀ g ∈ Subgroup.connectedComponentOfOne P.zeroLeviSubgroup, ∀ x ∈ V,
    δ.action g x ∈ V
  ne_bot : V ≠ ⊥
  cartan : LieSubalgebra ℝ P.zeroLevi.identityComponent.lieAlgebra
  lam : cartan →ₗ[ℝ] ℂ
  limit :
    (∃ Δ : Set (cartan →ₗ[ℝ] ℂ), P.zeroLevi.identityComponent.IsLimitOfDiscreteSeries cartan lam Δ
        (δ.subrepresentation (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup) V closed
          invariant)) ∨
      ∃ (_ : MeasurableSpace P.zeroLevi.identityComponent.zeroGroup)
        (_ : BorelSpace P.zeroLevi.identityComponent.zeroGroup)
        (μ : Measure P.zeroLevi.identityComponent.zeroGroup),
        P.zeroLevi.identityComponent.IsDiscreteSeriesOfParameter cartan lam μ
          (δ.subrepresentation (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup) V closed
            invariant)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `v` is a basis of `ℂ^ι` of joint eigenvectors, in the standard representation `std`, of the
Lie subalgebra `𝔥` (with weights `wh`) and of the subspace `𝔞` (with weights `wa`). -/
def IsWeightBasis (std : 𝔸 →ₐ[ℝ] Matrix ι ι ℂ) {L : LieSubalgebra ℝ 𝔸}
    (𝔥 : LieSubalgebra ℝ L) (𝔞 : Submodule ℝ 𝔸) {κ : Type} (v : Module.Basis κ ℂ (ι → ℂ))
    (wh : κ → 𝔥 → ℂ) (wa : κ → 𝔞 → ℂ) : Prop :=
  ∀ k, (∀ X : 𝔥, std ((X : L) : 𝔸) *ᵥ v k = wh k X • v k) ∧
    ∀ a : 𝔞, std (a : 𝔸) *ᵥ v k = wa k a • v k

/-- Some `g ∈ M` acts in the standard representation by `-1` on the basis vectors `v k` with
`S k` and by `1` on the others, and `δ(g)` is the scalar `c`. -/
def IsSignElement (std : 𝔸 →ₐ[ℝ] Matrix ι ι ℂ) (P : ParabolicPair R)
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) {κ : Type}
    (v : Module.Basis κ ℂ (ι → ℂ)) (S : κ → Bool) (c : ℂ) : Prop :=
  ∃ g : P.zeroLeviSubgroup,
    (∀ k, std ((R.toUnits g : 𝔸ˣ) : 𝔸) *ᵥ v k = (if S k then -1 else 1 : ℂ) • v k) ∧
      ∀ x, δ.action g x = c • x

/-- A Knapp–Zuckerman presentation of `π`: `(P, δ, ν)` are fine basic data with imaginary `ν`,
and `π` is isometrically equivalent to the normalized induction `Ind_P(δ ⊗ e^ν)`. -/
def IsPresentation (π : HilbertRepresentation.{v, w'} G) (P : ParabolicPair R)
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) : Prop :=
  P.IsFineBasicData δ ν ∧ (∀ a, (ν a).re = 0) ∧
    ∃ e : π.Space ≃ₗᵢ[ℂ] (P.normalizedInduction δ ν).Space,
      ∀ g x, e (π.action g x) = (P.normalizedInduction δ ν).action g (e x)

/-- `π` is isometrically equivalent to a closed invariant subspace of `ρ`: there is an isometric
intertwining embedding of `π` into `ρ`. -/
def IsSubrepresentation (π : HilbertRepresentation.{v, w'} G)
    (ρ : HilbertRepresentation.{v, w} G) : Prop :=
  ∃ e : π.Space →ₗᵢ[ℂ] ρ.Space, ∀ g x, e (π.action g x) = ρ.action g (e x)

/-- A presentation of `π` presents every representation isometrically equivalent to `π`. -/
theorem IsPresentation.of_equiv {π π' : HilbertRepresentation.{v, w'} G} {P : ParabolicPair R}
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (h : IsPresentation π P δ ν) (f : π'.Space ≃ₗᵢ[ℂ] π.Space)
    (hf : ∀ g x, f (π'.action g x) = π.action g (f x)) : IsPresentation π' P δ ν := by
  obtain ⟨hb, hre, e, he⟩ := h
  exact ⟨hb, hre, f.trans e, fun g x => by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hf, he]⟩

end Generic

/-! ## Block weights of symplectic and orthogonal groups -/

namespace OrthoBlocks

/-- `1` or `-1`. -/
def sgn (s : Bool) : ℂ := if s then -1 else 1

/-- The standard weights of a cuspidal Levi subgroup `GL_1(ℝ)^a × GL_2(ℝ)^c × G_-` with `G_-` of
rank `r` and `z` zero weights: two for each `GL_1(ℝ)` block, four for each `GL_2(ℝ)` block, two
for each residual coordinate. -/
abbrev Index (a c r z : ℕ) : Type :=
  ((Fin a × Bool) ⊕ (Fin c × Bool × Bool)) ⊕ ((Fin r × Bool) ⊕ Fin z)

variable {a c r z : ℕ}

/-- The weights `±x_i` (on a `GL_1(ℝ)` block) and `±β_j` (on a `GL_2(ℝ)` block) of the split
component. -/
def splitWeight {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (x : Fin a → 𝔞 →ₗ[ℝ] ℝ)
    (β : Fin c → 𝔞 →ₗ[ℝ] ℝ) : Index a c r z → 𝔞 → ℂ
  | .inl (.inl (i, s)) => fun H => sgn s * x i H
  | .inl (.inr (j, s, _)) => fun H => sgn s * β j H
  | .inr _ => fun _ => 0

/-- The weights `±i e_j` (on a `GL_2(ℝ)` block) and `±i t_l` (on the residual group) of the
compact Cartan subalgebra. -/
def compactWeight {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℝ 𝔥] (e : Fin c → 𝔥 →ₗ[ℝ] ℝ)
    (t : Fin r → 𝔥 →ₗ[ℝ] ℝ) : Index a c r z → 𝔥 → ℂ
  | .inl (.inl _) => fun _ => 0
  | .inl (.inr (j, _, s)) => fun X => I * sgn s * e j X
  | .inr (.inl (l, s)) => fun X => I * sgn s * t l X
  | .inr (.inr _) => fun _ => 0

/-- The two weights of the `GL_1(ℝ)` block `i`. -/
def isLine (i : Fin a) : Index a c r z → Bool
  | .inl (.inl (i', _)) => decide (i' = i)
  | _ => false

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(P, δ, ν)` has the block data `(line, plane, weight)`: for a constituent of `δ` with
compact Cartan subalgebra `𝔥` and Harish-Chandra parameter `λ`, a basis of the standard
representation diagonalizes `𝔥 ⊕ 𝔞` with the weights `±x_i`, `±β_j ± i e_j`, `±i t_l` (and `z`
zero weights), and in these coordinates

* `ν = Σ_i i ν_i x_i + Σ_j 2 i ν'_j β_j`, the exponents of `sgn^{ε_i} |·|^{iν_i}` and of
  `|det|^{iν'_j}`;
* `λ = Σ_j k_j (i e_j) + Σ_l (m_l / 2) (i t_l)`: the discrete series of weight `k_j + 1` of the
  `GL_2(ℝ)` blocks, and the residual Harish-Chandra parameter with coordinates `m_l / 2`;
* `δ` is `(-1)^{ε_i}` on the element of `M` that is `-1` on the `GL_1(ℝ)` block `i`. -/
def Matches (std : 𝔸 →ₐ[ℝ] Matrix ι ι ℂ) (P : ParabolicPair R)
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (line : Fin a → Bool × ℝ) (plane : Fin c → ℕ × ℝ) (weight : Fin r → ℤ) : Prop :=
  ∃ (C : Constituent P δ) (vb : Module.Basis (Index a c r z) ℂ (ι → ℂ))
    (x : Fin a → P.splitPart →ₗ[ℝ] ℝ) (β : Fin c → P.splitPart →ₗ[ℝ] ℝ)
    (e : Fin c → C.cartan →ₗ[ℝ] ℝ) (t : Fin r → C.cartan →ₗ[ℝ] ℝ),
    IsWeightBasis std C.cartan P.splitPart vb (compactWeight e t) (splitWeight x β) ∧
    (∀ H, ν H = ∑ i, I * (line i).2 * x i H + ∑ j, 2 * I * (plane j).2 * β j H) ∧
    (∀ X, C.lam X = ∑ j, I * ((plane j).1 : ℂ) * e j X + ∑ l, I * ((weight l : ℂ) / 2) * t l X) ∧
    ∀ i, IsSignElement std P δ vb (isLine i) (sgn (line i).1)

end OrthoBlocks

/-- The complexification `Mat_ι(ℝ) → Mat_ι(ℂ)`, the standard representation of a real matrix
group. -/
def realStd (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ →ₐ[ℝ] Matrix ι ι ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix

/-! ## Symplectic and odd orthogonal groups -/

/-- The number of zero weights of the standard representation: one for `SO_{2n+1}`. -/
def zeroWeights : SplitBC.Family → ℕ
  | .sp => 0
  | .oddSO => 1

namespace BCData

variable {b : SplitBC.Family}

/-- Block data of `(P, δ, ν)` for `Sp_{2n}(ℝ)` or `SO(n+1, n)`. -/
def Matches (D : BCData b) {n : ℕ} (P : ParabolicPair (ClassicalForm.bcReal b n))
    (δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) : Prop :=
  OrthoBlocks.Matches (z := zeroWeights b) (realStd _) P δ ν D.line D.plane D.weight

end BCData

/-- `φ` is a bounded parameter of the representation `π` of `Sp_{2(m+1)}(ℝ)` or
`SO(m+2, m+1)`: `π` has a presentation with block data `D` of rank `m + 1` whose parameter is
equivalent to `φ`. -/
def IsBCParameter (b : SplitBC.Family) (m : ℕ)
    (π : HilbertRepresentation.{0, w'} (SplitBC.points b (m + 1) ℝ))
    (φ : StandardParameter (.bc b m)) : Prop :=
  ∃ (P : ParabolicPair (ClassicalForm.bcReal b (m + 1)))
    (δ : HilbertRepresentation.{0, w'} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsPresentation π P δ ν ∧
      ∃ (D : BCData b) (h : D.rank = m + 1), D.Matches P δ ν ∧ StandardParameter.Equiv (D.parameter h) φ

/-! ## Even orthogonal groups -/

namespace EvenData

variable {η : Bool}

/-- Block data of `(P, δ, ν)` for `SO_{2(m+1)}^η(ℝ)`, realized as `specialReal m (!η)`. -/
def Matches (D : EvenData η) {m : ℕ} (P : ParabolicPair (ClassicalForm.specialReal m (!η)))
    (δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) : Prop :=
  OrthoBlocks.Matches (z := 0) (realStd _) P δ ν D.line D.plane D.weight

end EvenData

/-- `φ` is a bounded parameter of the representation `π` of `SO_{2(m+1)}^η(ℝ)`. -/
def IsEvenParameter (m : ℕ) (η : Bool)
    (π : HilbertRepresentation.{0, w'} (ClassicalForm.evenSO m (!η) ℝ))
    (φ : StandardParameter (evenStandard m η)) : Prop :=
  ∃ (P : ParabolicPair (ClassicalForm.specialReal m (!η)))
    (δ : HilbertRepresentation.{0, w'} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsPresentation π P δ ν ∧
      ∃ (D : EvenData η) (h : D.rank = m + 1), D.Matches P δ ν ∧
        StandardParameter.Equiv (D.parameter h) φ

/-! ## Unitary groups -/

namespace UnitaryBlocks

/-- The standard weights of a cuspidal Levi subgroup `GL_1(ℂ)^c × U_r`: two for each `GL_1(ℂ)`
block and one for each residual coordinate. -/
abbrev Index (c r : ℕ) : Type := (Fin c × Bool) ⊕ Fin r

variable {c r : ℕ}

/-- The weights `±β_j` of the split component on a `GL_1(ℂ)` block. -/
def splitWeight {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (β : Fin c → 𝔞 →ₗ[ℝ] ℝ) :
    Index c r → 𝔞 → ℂ
  | .inl (j, s) => fun H => OrthoBlocks.sgn s * β j H
  | .inr _ => fun _ => 0

/-- The weights `i e_j` (twice, on a `GL_1(ℂ)` block) and `i t_l` (on the residual group) of the
compact Cartan subalgebra. -/
def compactWeight {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℝ 𝔥] (e : Fin c → 𝔥 →ₗ[ℝ] ℝ)
    (t : Fin r → 𝔥 →ₗ[ℝ] ℝ) : Index c r → 𝔥 → ℂ
  | .inl (j, _) => fun X => I * e j X
  | .inr l => fun X => I * t l X

end UnitaryBlocks

namespace UData

/-- Block data of `(P, δ, ν)` for `U_N`: a basis of `ℂ^N` diagonalizes `𝔥 ⊕ 𝔞` with the weights
`±β_j + i e_j` and `i t_l`, `ν = Σ_j 2 i ν_j β_j` and `λ = Σ_j k_j (i e_j) + Σ_l (m_l / 2) (i t_l)`,
where `(k_j, ν_j) = D.block j` and `m_l = D.weight l`. -/
def Matches {N : ℕ} (D : UData N) (P : ParabolicPair (ClassicalForm.unitaryReal N))
    (δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) : Prop :=
  ∃ (C : Constituent P δ)
    (vb : Module.Basis (UnitaryBlocks.Index D.blocks D.residualRank) ℂ (Fin N → ℂ))
    (β : Fin D.blocks → P.splitPart →ₗ[ℝ] ℝ) (e : Fin D.blocks → C.cartan →ₗ[ℝ] ℝ)
    (t : Fin D.residualRank → C.cartan →ₗ[ℝ] ℝ),
    IsWeightBasis (AlgHom.id ℝ (Matrix (Fin N) (Fin N) ℂ)) C.cartan P.splitPart vb
      (UnitaryBlocks.compactWeight e t) (UnitaryBlocks.splitWeight β) ∧
    (∀ H, ν H = ∑ j, 2 * I * (D.block j).2 * β j H) ∧
    ∀ X, C.lam X = ∑ j, I * ((D.block j).1 : ℂ) * e j X + ∑ l, I * ((D.weight l : ℂ) / 2) * t l X

end UData

/-- `φ` is a bounded parameter of the representation `π` of the quasi-split `U_N`. -/
def IsUnitaryParameter (N : ℕ)
    (π : HilbertRepresentation.{0, w'} (QuasiSplitUnitary.groupOf Complex.conjAe N))
    (φ : UnitaryParameter N) : Prop :=
  ∃ (P : ParabolicPair (ClassicalForm.unitaryReal N))
    (δ : HilbertRepresentation.{0, w'} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsPresentation π P δ ν ∧ ∃ D : UData N, D.Matches P δ ν ∧ UnitaryParameter.Equiv D.parameter φ

/-! ## Invariance -/

section Invariance

variable {b : SplitBC.Family} {m N : ℕ} {η : Bool}

theorem IsBCParameter.of_equiv {π π' : HilbertRepresentation.{0, w'} (SplitBC.points b (m + 1) ℝ)}
    {φ : StandardParameter (.bc b m)} (h : IsBCParameter b m π φ) (f : π'.Space ≃ₗᵢ[ℂ] π.Space)
    (hf : ∀ g x, f (π'.action g x) = π.action g (f x)) : IsBCParameter b m π' φ := by
  obtain ⟨P, δ, ν, hp, rest⟩ := h
  exact ⟨P, δ, ν, hp.of_equiv f hf, rest⟩

theorem IsBCParameter.of_param {π : HilbertRepresentation.{0, w'} (SplitBC.points b (m + 1) ℝ)}
    {φ ψ : StandardParameter (.bc b m)} (h : IsBCParameter b m π φ)
    (hφ : StandardParameter.Equiv φ ψ) : IsBCParameter b m π ψ := by
  obtain ⟨P, δ, ν, hp, D, hD, hm, he⟩ := h
  exact ⟨P, δ, ν, hp, D, hD, hm, StandardParameter.equiv_trans he hφ⟩

theorem IsEvenParameter.of_equiv
    {π π' : HilbertRepresentation.{0, w'} (ClassicalForm.evenSO m (!η) ℝ)}
    {φ : StandardParameter (evenStandard m η)} (h : IsEvenParameter m η π φ)
    (f : π'.Space ≃ₗᵢ[ℂ] π.Space) (hf : ∀ g x, f (π'.action g x) = π.action g (f x)) :
    IsEvenParameter m η π' φ := by
  obtain ⟨P, δ, ν, hp, rest⟩ := h
  exact ⟨P, δ, ν, hp.of_equiv f hf, rest⟩

theorem IsEvenParameter.of_param {π : HilbertRepresentation.{0, w'} (ClassicalForm.evenSO m (!η) ℝ)}
    {φ ψ : StandardParameter (evenStandard m η)} (h : IsEvenParameter m η π φ)
    (hφ : StandardParameter.Equiv φ ψ) : IsEvenParameter m η π ψ := by
  obtain ⟨P, δ, ν, hp, D, hD, hm, he⟩ := h
  exact ⟨P, δ, ν, hp, D, hD, hm, StandardParameter.equiv_trans he hφ⟩

theorem IsUnitaryParameter.of_equiv
    {π π' : HilbertRepresentation.{0, w'} (QuasiSplitUnitary.groupOf Complex.conjAe N)}
    {φ : UnitaryParameter N} (h : IsUnitaryParameter N π φ) (f : π'.Space ≃ₗᵢ[ℂ] π.Space)
    (hf : ∀ g x, f (π'.action g x) = π.action g (f x)) : IsUnitaryParameter N π' φ := by
  obtain ⟨P, δ, ν, hp, rest⟩ := h
  exact ⟨P, δ, ν, hp.of_equiv f hf, rest⟩

theorem IsUnitaryParameter.of_param
    {π : HilbertRepresentation.{0, w'} (QuasiSplitUnitary.groupOf Complex.conjAe N)}
    {φ ψ : UnitaryParameter N} (h : IsUnitaryParameter N π φ)
    (hφ : UnitaryParameter.Equiv φ ψ) : IsUnitaryParameter N π ψ := by
  obtain ⟨P, δ, ν, hp, D, hm, he⟩ := h
  exact ⟨P, δ, ν, hp, D, hm, UnitaryParameter.equiv_trans he hφ⟩

end Invariance

/-! ## Statements -/

/-- **Existence.** Every irreducible unitary tempered representation of `Sp_{2(m+1)}(ℝ)`,
`SO(m+2, m+1)`, `SO_{2(m+1)}^η(ℝ)` or the quasi-split `U_N` has a bounded parameter. -/
def ExistenceStatement : Prop :=
  (∀ (b : SplitBC.Family) (m : ℕ)
      (π : HilbertRepresentation.{0, w} (SplitBC.points b (m + 1) ℝ))
      [MeasurableSpace (ClassicalForm.bcReal b (m + 1)).zeroGroup]
      [BorelSpace (ClassicalForm.bcReal b (m + 1)).zeroGroup]
      (μ₀ : Measure (ClassicalForm.bcReal b (m + 1)).zeroGroup) [μ₀.IsHaarMeasure],
      π.IsIrreducible → π.IsUnitary → IsTempered (ClassicalForm.bcReal b (m + 1)) π μ₀ →
        ∃ φ, IsBCParameter b m π φ) ∧
  (∀ (m : ℕ) (η : Bool) (π : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ))
      [MeasurableSpace (ClassicalForm.specialReal m (!η)).zeroGroup]
      [BorelSpace (ClassicalForm.specialReal m (!η)).zeroGroup]
      (μ₀ : Measure (ClassicalForm.specialReal m (!η)).zeroGroup) [μ₀.IsHaarMeasure],
      π.IsIrreducible → π.IsUnitary → IsTempered (ClassicalForm.specialReal m (!η)) π μ₀ →
        ∃ φ, IsEvenParameter m η π φ) ∧
  ∀ (N : ℕ) (π : HilbertRepresentation.{0, w} (QuasiSplitUnitary.groupOf Complex.conjAe N))
    [MeasurableSpace (ClassicalForm.unitaryReal N).zeroGroup]
    [BorelSpace (ClassicalForm.unitaryReal N).zeroGroup]
    (μ₀ : Measure (ClassicalForm.unitaryReal N).zeroGroup) [μ₀.IsHaarMeasure],
    π.IsIrreducible → π.IsUnitary → IsTempered (ClassicalForm.unitaryReal N) π μ₀ →
      ∃ φ, IsUnitaryParameter N π φ

/-- **Independence.** Any two bounded parameters of the same representation are equivalent
(conjugate under the dual group, up to `O_{2n}(ℂ)` in the even orthogonal case). -/
def IndependenceStatement : Prop :=
  (∀ (b : SplitBC.Family) (m : ℕ)
      (π : HilbertRepresentation.{0, w} (SplitBC.points b (m + 1) ℝ))
      (φ ψ : StandardParameter (.bc b m)), IsBCParameter b m π φ → IsBCParameter b m π ψ →
        StandardParameter.Equiv φ ψ) ∧
  (∀ (m : ℕ) (η : Bool) (π : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ))
      (φ ψ : StandardParameter (evenStandard m η)), IsEvenParameter m η π φ →
        IsEvenParameter m η π ψ → StandardParameter.Equiv φ ψ) ∧
  ∀ (N : ℕ) (π : HilbertRepresentation.{0, w} (QuasiSplitUnitary.groupOf Complex.conjAe N))
    (φ ψ : UnitaryParameter N), IsUnitaryParameter N π φ → IsUnitaryParameter N π ψ →
      UnitaryParameter.Equiv φ ψ

/-- **Tempered induction.** If `(P, δ, ν)` are basic data (discrete series or nondegenerate
limits, not necessarily fine) with imaginary `ν` and block data `D`, every irreducible
subrepresentation of `Ind_P(δ ⊗ e^ν)` has the parameter of `D`. -/
def InductionStatement : Prop :=
  (∀ (b : SplitBC.Family) (m : ℕ) (P : ParabolicPair (ClassicalForm.bcReal b (m + 1)))
      (δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) (D : BCData b)
      (h : D.rank = m + 1) (π : HilbertRepresentation.{0, w} (SplitBC.points b (m + 1) ℝ)),
      P.IsBasicData δ ν → (∀ a, (ν a).re = 0) → D.Matches P δ ν → π.IsIrreducible →
        IsSubrepresentation π (P.normalizedInduction δ ν) → IsBCParameter b m π (D.parameter h)) ∧
  (∀ (m : ℕ) (η : Bool) (P : ParabolicPair (ClassicalForm.specialReal m (!η)))
      (δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) (D : EvenData η)
      (h : D.rank = m + 1) (π : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ)),
      P.IsBasicData δ ν → (∀ a, (ν a).re = 0) → D.Matches P δ ν → π.IsIrreducible →
        IsSubrepresentation π (P.normalizedInduction δ ν) →
          IsEvenParameter m η π (D.parameter h)) ∧
  ∀ (N : ℕ) (P : ParabolicPair (ClassicalForm.unitaryReal N))
    (δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) (D : UData N)
    (π : HilbertRepresentation.{0, w} (QuasiSplitUnitary.groupOf Complex.conjAe N)),
    P.IsBasicData δ ν → (∀ a, (ν a).re = 0) → D.Matches P δ ν → π.IsIrreducible →
      IsSubrepresentation π (P.normalizedInduction δ ν) → IsUnitaryParameter N π D.parameter

/-- **Reflection.** Twisting a representation of `SO_{2(m+1)}^η(ℝ)` by conjugation with an
element `g` of the full orthogonal group keeps its parameters: if `e` intertwines `π(h)` with
`π'(g h g⁻¹)`, then `π` and `π'` have the same parameters. -/
def ReflectionStatement : Prop :=
  ∀ (m : ℕ) (η : Bool) (g : ClassicalForm.evenO m (!η) ℝ)
    (π π' : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ))
    (e : π.Space ≃ₗᵢ[ℂ] π'.Space),
    (∀ (h h' : ClassicalForm.evenSO m (!η) ℝ),
      (h' : GeneralLinear (SplitBC.size .sp (m + 1)) ℝ) = g * h * g⁻¹ →
        ∀ x, e (π.action h x) = π'.action h' (e x)) →
      ∀ φ, IsEvenParameter m η π φ → IsEvenParameter m η π' φ

/-! ## The parameter of a representation -/

section Choice

variable (hE : ExistenceStatement.{w})

/-- The class of bounded parameters of an irreducible unitary tempered representation `π` of
`Sp_{2(m+1)}(ℝ)` or `SO(m+2, m+1)`, chosen by the existence statement. -/
def bcParameterClass (b : SplitBC.Family) (m : ℕ)
    (π : HilbertRepresentation.{0, w} (SplitBC.points b (m + 1) ℝ))
    [MeasurableSpace (ClassicalForm.bcReal b (m + 1)).zeroGroup]
    [BorelSpace (ClassicalForm.bcReal b (m + 1)).zeroGroup]
    (μ₀ : Measure (ClassicalForm.bcReal b (m + 1)).zeroGroup) [μ₀.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (ClassicalForm.bcReal b (m + 1)) π μ₀) :
    Quotient (StandardParameter.setoid (.bc b m)) :=
  ⟦_root_.Classical.choose (hE.1 b m π μ₀ hi hu ht)⟧

theorem bcParameterClass_spec (hI : IndependenceStatement.{w}) (b : SplitBC.Family) (m : ℕ)
    (π : HilbertRepresentation.{0, w} (SplitBC.points b (m + 1) ℝ))
    [MeasurableSpace (ClassicalForm.bcReal b (m + 1)).zeroGroup]
    [BorelSpace (ClassicalForm.bcReal b (m + 1)).zeroGroup]
    (μ₀ : Measure (ClassicalForm.bcReal b (m + 1)).zeroGroup) [μ₀.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (ClassicalForm.bcReal b (m + 1)) π μ₀) (φ : StandardParameter (.bc b m))
    (hφ : IsBCParameter b m π φ) : bcParameterClass hE b m π μ₀ hi hu ht = ⟦φ⟧ :=
  Quotient.sound (hI.1 b m π _ φ (_root_.Classical.choose_spec (hE.1 b m π μ₀ hi hu ht)) hφ)

/-- The class of bounded parameters of an irreducible unitary tempered representation `π` of
`SO_{2(m+1)}^η(ℝ)`, chosen by the existence statement. -/
def evenParameterClass (m : ℕ) (η : Bool)
    (π : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ))
    [MeasurableSpace (ClassicalForm.specialReal m (!η)).zeroGroup]
    [BorelSpace (ClassicalForm.specialReal m (!η)).zeroGroup]
    (μ₀ : Measure (ClassicalForm.specialReal m (!η)).zeroGroup) [μ₀.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (ClassicalForm.specialReal m (!η)) π μ₀) :
    Classical.ParameterClass (.evenSO (m + 1) η) :=
  ⟦_root_.Classical.choose (hE.2.1 m η π μ₀ hi hu ht)⟧

theorem evenParameterClass_spec (hI : IndependenceStatement.{w}) (m : ℕ) (η : Bool)
    (π : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ))
    [MeasurableSpace (ClassicalForm.specialReal m (!η)).zeroGroup]
    [BorelSpace (ClassicalForm.specialReal m (!η)).zeroGroup]
    (μ₀ : Measure (ClassicalForm.specialReal m (!η)).zeroGroup) [μ₀.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (ClassicalForm.specialReal m (!η)) π μ₀)
    (φ : StandardParameter (evenStandard m η)) (hφ : IsEvenParameter m η π φ) :
    evenParameterClass hE m η π μ₀ hi hu ht = (⟦φ⟧ : Classical.ParameterClass (.evenSO (m + 1) η)) :=
  Quotient.sound (hI.2.1 m η π _ φ (_root_.Classical.choose_spec (hE.2.1 m η π μ₀ hi hu ht)) hφ)

/-- The class of bounded parameters of an irreducible unitary tempered representation `π` of
the quasi-split `U_N`, chosen by the existence statement. -/
def unitaryParameterClass (N : ℕ)
    (π : HilbertRepresentation.{0, w} (QuasiSplitUnitary.groupOf Complex.conjAe N))
    [MeasurableSpace (ClassicalForm.unitaryReal N).zeroGroup]
    [BorelSpace (ClassicalForm.unitaryReal N).zeroGroup]
    (μ₀ : Measure (ClassicalForm.unitaryReal N).zeroGroup) [μ₀.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (ClassicalForm.unitaryReal N) π μ₀) :
    Classical.ParameterClass (.unitary N) :=
  ⟦_root_.Classical.choose (hE.2.2 N π μ₀ hi hu ht)⟧

theorem unitaryParameterClass_spec (hI : IndependenceStatement.{w}) (N : ℕ)
    (π : HilbertRepresentation.{0, w} (QuasiSplitUnitary.groupOf Complex.conjAe N))
    [MeasurableSpace (ClassicalForm.unitaryReal N).zeroGroup]
    [BorelSpace (ClassicalForm.unitaryReal N).zeroGroup]
    (μ₀ : Measure (ClassicalForm.unitaryReal N).zeroGroup) [μ₀.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (ClassicalForm.unitaryReal N) π μ₀) (φ : UnitaryParameter N)
    (hφ : IsUnitaryParameter N π φ) :
    unitaryParameterClass hE N π μ₀ hi hu ht = (⟦φ⟧ : Classical.ParameterClass (.unitary N)) :=
  Quotient.sound (hI.2.2 N π _ φ (_root_.Classical.choose_spec (hE.2.2 N π μ₀ hi hu ht)) hφ)

end Choice

end Langlands.Endoscopy.Real.TemperedParameter
