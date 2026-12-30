import Langlands.Global.EvenOrthogonalDiscreteGlobalizationStatement
import Langlands.Global.SplitBCGenericParameter
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter
import Langlands.Weil.Local.DegreeCharacters
import Langlands.Correspondence.FullSpecification

/-!
# Generic global parameters of discrete automorphic representations of quasi-split `SO_{2m+2}`

Let `K` be a number field and `Ġ = evenSO K m d` the quasi-split special orthogonal group
`SO_{2m+2}` of discriminant `d`. Its dual group is `SO_{2m+2}(ℂ)`, with standard representation of
dimension `2m + 2`. This module defines when a family `Π̇_1, …, Π̇_r` of irreducible summands of
the cuspidal spectra of `GL_{N_j}` over `K` is a *generic global parameter* of an irreducible
summand `P` of the discrete spectrum of `Ġ` away from a finite place `u`, for subgroups `Kf v` of
`Ġ(K_v)` (`IsGenericGlobalParameter`). The parameters are matched at every finite place `v ≠ u`:

* where the discriminant character `η_v` of `d` is unramified, through Satake parameters
  (Hecke eigencharacters for `Kf v` and the standard minimal parabolic of `Ġ(K_v)`, and for
  `GL_{N_j}(𝒪_v)` and the upper triangular Borel subgroup);
* where `η_v` is ramified, through the local Langlands correspondence for the general linear
  groups: the direct sum of the L-parameters of the components of the `Π̇_j` at `v` is
  `X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ η_v` for the unramified characters `X(t)` of the Satake parameter `t` of
  `P` at `v`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, §1.3–1.4 (global parameters and their localizations), §3.4 and Lemma 6.2.2 with
Corollary 6.2.3 (the generic parameter of the globalization).
-/

noncomputable section

universe u w uP uA

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Correspondence Langlands.Weil.Local

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Endoscopy.SelfDualBlocks _root_.Langlands.GroupScheme.GeneralLinear
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord mid mid' IsDiscriminantCharacter)

/-- The finest flag of cuts `1, 2, …, m`: its standard parabolic is the standard minimal
parabolic subgroup of `SO_{2m+2}`, with Levi subgroup `GL_1^m × SO_2`. -/
def minimalCuts (m : ℕ) : EvenOrthogonal.Cuts m where
  ends := Finset.Icc 1 m
  bounds k hk := by
    rw [Finset.mem_Icc] at hk
    omega

/-- The outer coordinate `i < m` of the matrix model. -/
def outerCoord (m : ℕ) (i : Fin m) : Coord m :=
  ⟨i, by
    have := i.isLt
    simp only [SplitBC.size]
    omega⟩

variable (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)

/-- The standard minimal parabolic subgroup of `Ġ(K_v)`: the elements whose matrix is block upper
triangular for the blocks of the finest flag `minimalCuts m` (one block for each outer coordinate
and one block for the binary plane). -/
def placeMinimalParabolic (v : FinitePlace K) :
    Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v)) :=
  ((shape (SplitBC.cutLabel .sp (minimalCuts m).widen)).parabolic
    (placeCompletion K (.inr v))).comap (matrixHom K m d v)

/-- The outer part of the Satake character of the standard minimal parabolic attached to
`t ∈ (ℂˣ)^m`: `p ↦ ∏_{i < m} (t_i q_v^{-(m - i)})^{ord_v p_{ii}}` (indices `i = 0, …, m - 1`).
The exponents `m - i` are the coordinates of the half-sum of positive roots, so this is
`χ_t δ^{1/2}` on the outer coordinates. -/
def outerSatakeCharacter (v : FinitePlace K) (t : Fin m → ℂˣ)
    (g : PlaceGroupPoints K (evenSO K m d) (.inr v)) : ℂ :=
  ∏ i : Fin m, ((t i : ℂ) * ((placeResidueCard v ^ (-((m : ℝ) - (i : ℝ))) : ℝ) : ℂ)) ^
    placeOrd v ((matrixHom K m d v g : Matrix (Coord m) (Coord m) (placeCompletion K (.inr v)))
      (outerCoord m i) (outerCoord m i))

/-- For a square root `z` of `d` in `K_v`, the eigenvalue `p_{mid,mid} + z p_{mid',mid}` of the
binary block of `p` on the isotropic line spanned by `z e_mid + e_mid'`. -/
def wingEigenvalue (v : FinitePlace K) (z : placeCompletion K (.inr v))
    (g : PlaceGroupPoints K (evenSO K m d) (.inr v)) : placeCompletion K (.inr v) :=
  (matrixHom K m d v g : Matrix (Coord m) (Coord m) (placeCompletion K (.inr v))) (mid m) (mid m) +
    z * (matrixHom K m d v g : Matrix (Coord m) (Coord m) (placeCompletion K (.inr v)))
      (mid' m) (mid m)

/-- The Satake character of the standard Borel subgroup of `Ġ(K_v)` when `d = z²` in `K_v`,
attached to `t ∈ (ℂˣ)^{m+1}`: the outer part for `t_0, …, t_{m-1}` times
`t_m^{ord_v λ_z(p)}` for the wing eigenvalue `λ_z` (whose half-sum coefficient is `0`). -/
def splitSatakeCharacter (v : FinitePlace K) (z : placeCompletion K (.inr v))
    (t : Fin (m + 1) → ℂˣ) (g : PlaceGroupPoints K (evenSO K m d) (.inr v)) : ℂ :=
  outerSatakeCharacter K m d v (fun i => t i.castSucc) g *
    (t (Fin.last m) : ℂ) ^ placeOrd v (wingEigenvalue K m d v z g)

variable {K m}

/-- The eigenvalues `t_0^{±1}, …, t_m^{±1}` of the standard representation of `SO_{2m+2}(ℂ)` at
the Satake parameter `t ∈ (ℂˣ)^{m+1}` of the split group. -/
def splitStandardMultiset (t : Fin (m + 1) → ℂˣ) : Multiset ℂ :=
  (Finset.univ.val.map fun i => (t i : ℂ)) + (Finset.univ.val.map fun i => ((t i)⁻¹ : ℂ))

/-- The Frobenius eigenvalues `t_0^{±1}, …, t_{m-1}^{±1}, 1, -1` of the unramified parameter of
the quasi-split nonsplit group of an unramified quadratic discriminant at the Satake parameter
`t ∈ (ℂˣ)^m`. -/
def nonsplitStandardMultiset (t : Fin m → ℂˣ) : Multiset ℂ :=
  ({1, -1} : Multiset ℂ) + (Finset.univ.val.map fun i => (t i : ℂ)) +
    (Finset.univ.val.map fun i => ((t i)⁻¹ : ℂ))

/-- The quadratic character `eta` of `W_F`, or its absence, is unramified: trivial on the inertia
subgroup. -/
def IsUnramifiedQuadratic {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (eta : Option (Quadratic (localWeilGroup F))) : Prop :=
  ∀ w ∈ localInertia F, (eta.elim (1 : localWeilGroup F →* ℂˣ) Subtype.val) w = 1

/-- The diagonal entries of the parameter `X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ eta` at `w ∈ W_F`, for
`t ∈ (ℂˣ)^m` and the discriminant character `eta`: `unr(t_i)(w)`, then `unr(t_i⁻¹)(w)`, then `1`
and `eta(w)` (read as `1` when `eta` is absent). -/
def ramifiedEigenvalues {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (t : Fin m → ℂˣ)
    (eta : Option (Quadratic (localWeilGroup F))) (w : localWeilGroup F) :
    (Fin m ⊕ Fin m) ⊕ Fin 2 → ℂ :=
  let unr (z : ℂˣ) : ClassicalReflection.Tower.base F →ₜ* ℂˣ :=
    _root_.Langlands.Weil.Local.unramifiedCharacter
      (_root_.Langlands.LocalFactor.CommonClosureSpectral.baseDegree F
        (_root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart.baseExtension F)) z
  Sum.elim
    (Sum.elim (fun i => (unr (t i) (baseWeilEquiv F w) : ℂ))
      (fun i => (unr (t i)⁻¹ (baseWeilEquiv F w) : ℂ)))
    ![1, ((eta.elim (1 : localWeilGroup F →* ℂˣ) Subtype.val) w : ℂ)]

variable (K m)

/-- **Generic global parameter, quasi-split `SO_{2m+2}`.** Let `Ġ = evenSO K m d` with central
split torus data `(T, i, hi, I, e, hc)` as in the Library's quotient `L²` space, with right action
`R`, let `u` be a finite place of `K` and `Kf v` subgroups of `Ġ(K_v)` at the finite places. Let
`P` be a submodule of `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))`, `D` data for the cuspidal spectra of all `GL_n`
over `K`, and `Π̇_j` (`j < r`) submodules of `L²_cusp([GL_{N_j}])`. Then `Π̇` is a *generic global
parameter of `P` away from `u`* when

1. every `N_j` is positive, each `Π̇_j` is irreducible cuspidal, the pairs `(N_j, Π̇_j)` are
   pairwise distinct, and `∑ N_j = 2m + 2`;
2. at every finite place `v ≠ u`, for every presentation of `K_v` (a `p`-adic field `F`, a ring
   isomorphism `eF : F ≃ K_v` that is a homeomorphism, the unit `dv` of `F` with `eF dv = d`) and
   the discriminant character `eta` of `dv` (`IsDiscriminantCharacter`):
   * if `eta` is unramified, then for every square root `z` of `d` in `K_v` there are
     `t ∈ (ℂˣ)^{m+1}` and `s^{(j)} ∈ (ℂˣ)^{N_j}` such that `P` has spherical Hecke eigencharacter
     `splitSatakeCharacter v z t` for `Kf v` and the standard minimal parabolic, each `Π̇_j` has
     spherical Hecke eigencharacter `generalLinearSatakeCharacter v s^{(j)}` for `GL_{N_j}(𝒪_v)`
     and the upper triangular Borel subgroup, and `{t_i^{±1}} = ⊎_j {s^{(j)}_k}`; and if `d` is
     not a square in `K_v`, the same holds with `t ∈ (ℂˣ)^m`, the character
     `outerSatakeCharacter v t` and the multiset `{t_i^{±1}} + {1, -1}`;
   * if `eta` is ramified, there is `t ∈ (ℂˣ)^m` such that `P` has spherical Hecke eigencharacter
     `outerSatakeCharacter v t` for `Kf v` and the standard minimal parabolic, every `Π̇_j` has a
     component at `v` (an irreducible admissible representation `σ_j` of `GL_{N_j}(F)` with a
     nonzero linear map into `Π̇_j` intertwining `σ_j` with the action through `eF` and the
     inclusion at `v`), and for every full local Langlands correspondence `cGL` of `F` and all
     such components there are L-parameters `ρ_j` attached to the `σ_j` by `cGL` with
     `⊕_j ρ_j ≅ X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ eta` as representations of `W_F × SL₂`, trivial on `SL₂`. -/
def IsGenericGlobalParameter
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K m d)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (evenSO K m d))).IsMulRightInvariant]
    (u : FinitePlace K)
    (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v)))
    (P : Submodule ℂ (QuotientL2 K (evenSO K m d) T i
      (positiveRationalQuotientHaarMeasure K (evenSO K m d) T i)))
    (D : ∀ n : ℕ, GeneralLinearCuspidalData K n) (r : ℕ) (N : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (N j)).space) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (evenSO K m d) T i
  let R := quotientL2RightAction K (evenSO K m d) T i νQ
    (haarQuotientMeasureRightInvariant K (evenSO K m d) T i hi I e hc)
  (∀ j, 0 < N j) ∧
    (∀ j, (D (N j)).IsIrreducibleSummand (Pc j)) ∧
    Function.Injective (fun j => (⟨N j, Pc j⟩ : Σ n, Submodule ℂ (D n).space)) ∧
    ∑ j, N j = 2 * m + 2 ∧
    ∀ v : FinitePlace K, v ≠ u →
    ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
      (eF : F.Carrier ≃+* placeCompletion K (.inr v)) (_ : Continuous eF)
      (_ : Continuous eF.symm) (dv : F.Carrierˣ)
      (_ : eF dv = algebraMap K (placeCompletion K (.inr v)) d)
      (eta : Option (Quadratic (localWeilGroup F))), IsDiscriminantCharacter F dv eta →
      (IsUnramifiedQuadratic F eta →
        (∀ z : placeCompletion K (.inr v),
          z ^ 2 = algebraMap K (placeCompletion K (.inr v)) d →
          ∃ (t : Fin (m + 1) → ℂˣ) (s : ∀ j, Fin (N j) → ℂˣ),
            HasSphericalEigencharacter
              (fun g x => R (ofPlace K (evenSO K m d) (.inr v) g) x)
              (Kf v) (placeMinimalParabolic K m d v) (splitSatakeCharacter K m d v z t)
              (P : Set (QuotientL2 K (evenSO K m d) T i νQ)) ∧
            (∀ j, HasSphericalEigencharacter
              (fun g x => (D (N j)).action
                (GeneralLinearCuspidalData.placeInclusion K (N j) v g) x)
              (FiniteAdelicGL.localIntegral K (N j) v).toSubgroup
              (GeneralLinear.upperTriangularSubgroup (N j) (v.adicCompletion K))
              (generalLinearSatakeCharacter v (s j)) (Pc j : Set (D (N j)).space)) ∧
            splitStandardMultiset t = ∑ j, Finset.univ.val.map fun k => (s j k : ℂ)) ∧
        (¬ IsSquare (algebraMap K (placeCompletion K (.inr v)) d) →
          ∃ (t : Fin m → ℂˣ) (s : ∀ j, Fin (N j) → ℂˣ),
            HasSphericalEigencharacter
              (fun g x => R (ofPlace K (evenSO K m d) (.inr v) g) x)
              (Kf v) (placeMinimalParabolic K m d v) (outerSatakeCharacter K m d v t)
              (P : Set (QuotientL2 K (evenSO K m d) T i νQ)) ∧
            (∀ j, HasSphericalEigencharacter
              (fun g x => (D (N j)).action
                (GeneralLinearCuspidalData.placeInclusion K (N j) v g) x)
              (FiniteAdelicGL.localIntegral K (N j) v).toSubgroup
              (GeneralLinear.upperTriangularSubgroup (N j) (v.adicCompletion K))
              (generalLinearSatakeCharacter v (s j)) (Pc j : Set (D (N j)).space)) ∧
            nonsplitStandardMultiset t = ∑ j, Finset.univ.val.map fun k => (s j k : ℂ))) ∧
      (¬ IsUnramifiedQuadratic F eta →
        ∃ t : Fin m → ℂˣ,
          HasSphericalEigencharacter
            (fun g x => R (ofPlace K (evenSO K m d) (.inr v) g) x)
            (Kf v) (placeMinimalParabolic K m d v) (outerSatakeCharacter K m d v t)
            (P : Set (QuotientL2 K (evenSO K m d) T i νQ)) ∧
          (∀ j, ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W)
              (σ : Representation ℂ (GeneralLinear (N j) F.Carrier) W) (Tj : W →ₗ[ℂ] Pc j),
              σ.IsIrreducible ∧ Langlands.IsAdmissible σ ∧ Tj ≠ 0 ∧
              ∀ (g : GeneralLinear (N j) F.Carrier) (y : W),
                (Tj (σ g y) : (D (N j)).space) =
                  (D (N j)).action (GeneralLinearCuspidalData.placeInclusion K (N j) v
                    (Matrix.GeneralLinearGroup.map eF.toRingHom g)) (Tj y)) ∧
          ∀ cGL : FullMap.{u, uP, uA} F, IsFullCorrespondence F cGL →
          ∀ (W : Fin r → Type w) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
            (σ : ∀ j, Representation ℂ (GeneralLinear (N j) F.Carrier) (W j))
            (Tj : ∀ j, W j →ₗ[ℂ] Pc j),
            (∀ j, (σ j).IsIrreducible ∧ Langlands.IsAdmissible (σ j) ∧ Tj j ≠ 0 ∧
              ∀ (g : GeneralLinear (N j) F.Carrier) (y : W j),
                (Tj j (σ j g y) : (D (N j)).space) =
                  (D (N j)).action (GeneralLinearCuspidalData.placeInclusion K (N j) v
                    (Matrix.GeneralLinearGroup.map eF.toRingHom g)) (Tj j y)) →
            ∃ ρ : ∀ j, LRep .nonarchimedean (ClassicalReflection.Tower.base F) (N j),
              (∀ j (hj : 0 < N j), IsGLParameterOf F cGL ⟨N j, hj⟩
                (baseWeilEquiv F).toMulEquiv.toMonoidHom (ρ j) (σ j)) ∧
              ∃ (eσ : (Σ j, Fin (N j)) ≃ (Fin m ⊕ Fin m) ⊕ Fin 2)
                (A : Matrix.GeneralLinearGroup ((Fin m ⊕ Fin m) ⊕ Fin 2) ℂ),
                ∀ (w : localWeilGroup F) (x : SL₂),
                  (A : Matrix _ _ ℂ) * Matrix.diagonal (ramifiedEigenvalues F t eta w) *
                      ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ) =
                    Matrix.reindex eσ eσ (Matrix.blockDiagonal' fun j =>
                      ((ρ j).val (baseWeilEquiv F w, x) : Matrix _ _ ℂ)))

end Langlands.Global.EvenOrthogonalGroupScheme
