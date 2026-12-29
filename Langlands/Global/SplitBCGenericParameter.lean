import Langlands.Global.SphericalHeckeEigencharacter
import Langlands.Global.SplitBCDiscreteGlobalizationStatement
import Langlands.Automorphic.GroupSchemeFullAEL2Integrated
import Langlands.Global.FiniteAdelicGL.LocalFactor
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.Group.GL.TriangularParabolic

/-!
# Generic global parameters of discrete automorphic representations of split `Sp_{2n}` and
`SO_{2n+1}`

Let `K` be a number field and `Ġ = splitBC K b n` the split symplectic group `Sp_{2n}`
(`b = .sp`) or odd orthogonal group `SO_{2n+1}` (`b = .oddSO`). Its dual group is `SO_{2n+1}(ℂ)`
or `Sp_{2n}(ℂ)`, with standard representation of dimension `standardDegree b n`, which is `2n + 1`
or `2n`. This module defines when a family `Π̇_1, …, Π̇_r` of irreducible summands of the cuspidal
spectra of `GL_{N_j}` over `K` is a *generic global parameter* of an irreducible summand `P` of
the discrete spectrum of `Ġ`, matched through Satake parameters at the finite places other than a
given place `u` (`IsGenericGlobalParameter`).

Satake parameters are expressed through Hecke eigenvalues (`HasSphericalEigencharacter`). The
parameter `t ∈ (ℂˣ)^n` of `Ġ` at a finite place `v` gives the character of the upper triangular
Borel subgroup `diag(a_1, …, a_n, (1), a_n⁻¹, …, a_1⁻¹) ↦ ∏ t_i^{ord a_i} |a_i|^{ρ_i}`. Here
`ρ_i = n - i + 1` for `Sp_{2n}` and `ρ_i = n - i + 1/2` for `SO_{2n+1}` (`i = 1, …, n`), so the
factor `∏ |a_i|^{ρ_i}` is `δ_B^{1/2}`. The parameter `s ∈ (ℂˣ)^N` of `GL_N` gives
`diag(a_1, …, a_N) ↦ ∏ s_k^{ord a_k} |a_k|^{(N + 1 - 2k)/2}`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, §1.3–1.4 (global parameters and their Satake parameters), §3.4 and Lemma 6.2.2 with
Corollary 6.2.3 (the generic parameter of the globalization).
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global

local instance generalLinearCuspidalDataIsAffine (K : Type u) [Field K] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of K)

local instance generalLinearCuspidalDataSmooth (K : Type u) [Field K] (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of K)

/-- The normalized order `ord_v x ∈ ℤ` of an element of the completion `K_v` at a finite place
(`ord_v` of a uniformizer is `1`; the value at `0` is `0`). -/
def placeOrd {K : Type u} [Field K] [NumberField K] (v : FinitePlace K) (x : v.adicCompletion K) :
    ℤ :=
  -WithZero.log (Valued.v x)

/-- The residue cardinality `q_v = |𝒪_K / 𝔭_v|` of a finite place, as a real number. -/
def placeResidueCard {K : Type u} [Field K] [NumberField K] (v : FinitePlace K) : ℝ :=
  (Ideal.absNorm v.asIdeal : ℝ)

/-- **Data for the cuspidal spectrum of `GL_m` over `K`.** The arguments of the Library's
`fullAEL2CuspidalSubmodule` for the group scheme `GL_m` over `K`: the parabolic-dynamic input,
reductivity, and central split torus data `(T, i, hi, I, e, hc)` with the right invariance of
Haar measure on `normOneSubgroup`. -/
structure GeneralLinearCuspidalData (K : Type u) [Field K] [NumberField K] (m : ℕ) where
  /-- The parabolic-dynamic input of the cuspidal spectrum. -/
  hPD : ParabolicDynamicStatement.{u}
  /-- `GL_m` is connected reductive. -/
  hG : IsConnectedReductive (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
  /-- The central split torus. -/
  T : CommGroupScheme (Spec (CommRingCat.of K))
  /-- Its inclusion. -/
  i : T.toGrp ⟶ GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)
  /-- Injectivity of the restriction of rational characters. -/
  hi : Function.Injective (characterRestrict i)
  /-- Finite index of the restricted characters. -/
  finiteIndex : (characterRestrict i).range.FiniteIndex
  /-- The index type of the splitting. -/
  I : Type u
  /-- Finiteness of the index type. -/
  fintype : Fintype I
  /-- The splitting of the torus. -/
  e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I
  /-- Centrality of the torus. -/
  hc : IsCentral i
  /-- Right invariance of Haar measure on the norm-one subgroup. -/
  haar : (Measure.haar : Measure (normOneSubgroup K
    (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)))).IsMulRightInvariant

namespace GeneralLinearCuspidalData

variable {K : Type u} [Field K] [NumberField K] {m : ℕ} (D : GeneralLinearCuspidalData K m)

/-- The cuspidal spectrum `L²_cusp([GL_m])` of the data. -/
def space :
    Submodule ℂ (Lp ℂ 2 (positiveRationalQuotientHaarMeasure K
      (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)) D.T D.i)) :=
  haveI := D.finiteIndex
  haveI := D.fintype
  haveI := D.haar
  fullAEL2CuspidalSubmodule K (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
    D.hPD D.hG D.T D.i D.hi D.I D.e D.hc

/-- The right action of `GL_m(𝔸_K)` on the cuspidal spectrum. -/
def action :
    AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)) →*
      (D.space →L[ℂ] D.space) :=
  haveI := D.finiteIndex
  haveI := D.fintype
  haveI := D.haar
  fullAEL2CuspidalBoundedRightAction K
    (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
    D.hPD D.hG D.T D.i D.hi D.I D.e D.hc

/-- The inclusion `GL_m(K_v) → GL_m(𝔸_K)` at a finite place `v`. -/
def placeInclusion (K : Type u) [Field K] [NumberField K] (m : ℕ) (v : FinitePlace K) :
    GeneralLinear m (v.adicCompletion K) →*
      AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)) :=
  (ofPlace K (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)) (.inr v)).comp
    (GroupScheme.GeneralLinear.affinePointsHomeomorph (Fin m) (CommRingCat.of K)
      (placeCompletion K (.inr v))).symm.toMulEquiv.toMonoidHom

/-- A submodule `Q₀` of the cuspidal spectrum is an *irreducible summand* when it is closed,
nonzero and invariant, and every closed invariant submodule of `Q₀` is `⊥` or `Q₀`. -/
def IsIrreducibleSummand (Q₀ : Submodule ℂ D.space) : Prop :=
  IsClosed (Q₀ : Set D.space) ∧ Q₀ ≠ ⊥ ∧
    (∀ a, ∀ x ∈ Q₀, D.action a x ∈ Q₀) ∧
    ∀ Q : Submodule ℂ D.space, Q ≤ Q₀ → IsClosed (Q : Set D.space) →
      (∀ a, ∀ x ∈ Q, D.action a x ∈ Q) → Q = ⊥ ∨ Q = Q₀

end GeneralLinearCuspidalData

/-- The Satake character of the upper triangular Borel subgroup of `GL_m(K_v)` attached to
`s ∈ (ℂˣ)^m`: `b ↦ ∏_k (s_k q_v^{-(m - 1 - 2k)/2})^{ord_v b_{kk}}` (indices `k = 0, …, m - 1`),
that is `χ_s δ_B^{1/2}`. -/
def generalLinearSatakeCharacter {K : Type u} [Field K] [NumberField K] (v : FinitePlace K)
    {m : ℕ} (s : Fin m → ℂˣ) (g : GeneralLinear m (v.adicCompletion K)) : ℂ :=
  ∏ k : Fin m, ((s k : ℂ) *
    ((placeResidueCard v ^ (-(((m : ℝ) - 1 - 2 * (k : ℝ)) / 2)) : ℝ) : ℂ)) ^
      placeOrd v ((g : Matrix (Fin m) (Fin m) (v.adicCompletion K)) k k)

namespace ClassicalMatrixModel

variable (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)

/-- The degree of the standard representation of the dual group: `2n + 1` for `Sp_{2n}` (dual
`SO_{2n+1}(ℂ)`) and `2n` for `SO_{2n+1}` (dual `Sp_{2n}(ℂ)`). -/
def standardDegree : ℕ :=
  match b with
  | .sp => 2 * n + 1
  | .oddSO => 2 * n

/-- The eigenvalues of the standard representation of the dual group at the Satake parameter
`t ∈ (ℂˣ)^n`: `t_1^{±1}, …, t_n^{±1}`, together with `1` for `Sp_{2n}`. -/
def standardMultiset (t : Fin n → ℂˣ) : Multiset ℂ :=
  (if b = .sp then {1} else 0) +
    (Finset.univ.val.map fun i => (t i : ℂ)) + (Finset.univ.val.map fun i => ((t i)⁻¹ : ℂ))

/-- The half-sum of positive roots, coordinate `i = 0, …, n - 1`: `n - i` for `Sp_{2n}` and
`n - i - 1/2` for `SO_{2n+1}`. -/
def rhoCoeff (i : Fin n) : ℝ :=
  (n : ℝ) - (i : ℝ) - (if b = .oddSO then 1 / 2 else 0)

/-- The coordinate `i < n` of the matrix model, as an index of `SplitBC.Index b n`. -/
def torusIndex (i : Fin n) : SplitBC.Index b n :=
  ⟨i, by
    have := i.isLt
    cases b <;> simp only [SplitBC.size] <;> omega⟩

/-- The upper triangular Borel subgroup of `Ġ(K_v)`, through the scaled matrix realization
(conjugation by the diagonal scaling matrix preserves upper triangularity). -/
def placeBorel (v : FinitePlace K) : Subgroup (PlaceGroupPoints K (splitBC K b n) (.inr v)) :=
  (GeneralLinear.upperTriangularSubgroup (SplitBC.size b n) (placeCompletion K (.inr v))).comap
    (scaledMatrixHom K b n v)

/-- The Satake character of the Borel subgroup of `Ġ(K_v)` attached to `t ∈ (ℂˣ)^n`:
`b ↦ ∏_i (t_i q_v^{-ρ_i})^{ord_v b_{ii}}` over the first `n` diagonal entries, that is
`χ_t δ_B^{1/2}`. -/
def satakeCharacter (v : FinitePlace K) (t : Fin n → ℂˣ)
    (g : PlaceGroupPoints K (splitBC K b n) (.inr v)) : ℂ :=
  ∏ i : Fin n, ((t i : ℂ) * ((placeResidueCard v ^ (-rhoCoeff b n i) : ℝ) : ℂ)) ^
    placeOrd v ((scaledMatrixHom K b n v g : Matrix (SplitBC.Index b n) (SplitBC.Index b n)
      (placeCompletion K (.inr v))) (torusIndex b n i) (torusIndex b n i))

/-- **Generic global parameter.** Let `Ġ = splitBC K b n` with central split torus data
`(T, i, hi, I, e, hc)` as in the Library's quotient `L²` space, with right action `R`, and let
`u` be a finite place of `K`. Let `P` be a submodule of `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))`, `D` data for
the cuspidal spectra of all `GL_m` over `K`, and `Π̇_j` (`j < r`) submodules of
`L²_cusp([GL_{N_j}])`. Then `Π̇` is a *generic global parameter of `P` away from `u`* when

1. each `N_j` is positive and each `Π̇_j` is an irreducible summand of the cuspidal spectrum;
2. the pairs `(N_j, Π̇_j)` are pairwise distinct;
3. `∑ N_j = standardDegree b n`;
4. at every finite place `v ≠ u` there are `t ∈ (ℂˣ)^n` and `s^{(j)} ∈ (ℂˣ)^{N_j}` such that `P`
   has spherical Hecke eigencharacter `satakeCharacter v t` for `integralSubgroup K b n v` and
   `placeBorel`, each `Π̇_j` has spherical Hecke eigencharacter
   `generalLinearSatakeCharacter v s^{(j)}` for `GL_{N_j}(𝒪_v)` and the upper triangular Borel
   subgroup, and `standardMultiset b t = ⊎_j {s^{(j)}_1, …, s^{(j)}_{N_j}}`. -/
def IsGenericGlobalParameter
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b n)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (splitBC K b n))).IsMulRightInvariant]
    (u : FinitePlace K)
    (P : Submodule ℂ (QuotientL2 K (splitBC K b n) T i
      (positiveRationalQuotientHaarMeasure K (splitBC K b n) T i)))
    (D : ∀ m : ℕ, GeneralLinearCuspidalData K m) (r : ℕ) (N : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (N j)).space) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (splitBC K b n) T i
  let R := quotientL2RightAction K (splitBC K b n) T i νQ
    (haarQuotientMeasureRightInvariant K (splitBC K b n) T i hi I e hc)
  (∀ j, 0 < N j) ∧
    (∀ j, (D (N j)).IsIrreducibleSummand (Pc j)) ∧
    Function.Injective (fun j => (⟨N j, Pc j⟩ : Σ m, Submodule ℂ (D m).space)) ∧
    ∑ j, N j = standardDegree b n ∧
    ∀ v : FinitePlace K, v ≠ u →
      ∃ (t : Fin n → ℂˣ) (s : ∀ j, Fin (N j) → ℂˣ),
        HasSphericalEigencharacter
          (fun g x => R (ofPlace K (splitBC K b n) (.inr v) g) x)
          (integralSubgroup K b n v) (placeBorel K b n v) (satakeCharacter K b n v t)
          (P : Set (QuotientL2 K (splitBC K b n) T i νQ)) ∧
        (∀ j, HasSphericalEigencharacter
          (fun g x => (D (N j)).action (GeneralLinearCuspidalData.placeInclusion K (N j) v g) x)
          (FiniteAdelicGL.localIntegral K (N j) v).toSubgroup
          (GeneralLinear.upperTriangularSubgroup (N j) (v.adicCompletion K))
          (generalLinearSatakeCharacter v (s j)) (Pc j : Set (D (N j)).space)) ∧
        standardMultiset b n t = ∑ j, Finset.univ.val.map fun k => (s j k : ℂ)

end ClassicalMatrixModel

end Langlands.Global
