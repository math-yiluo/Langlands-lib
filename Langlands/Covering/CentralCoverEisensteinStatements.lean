import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Global.AdelicEisensteinContinuationStatement
import Langlands.Global.AdelicEisensteinFunctionalEquationStatement
import Langlands.Global.AdelicRootHyperplaneStatement

/-! # Bernstein–Lapid Theorem 2.3 on finite central coverings of adelic groups

Meromorphic continuation of Eisenstein series in the Fréchet form of the Corollary of
Bernstein–Lapid §8.6, meromorphic continuation of the intertwining operators, the functional
equation and the singularities along root hyperplanes (Bernstein–Lapid, Theorem 2.3 (1), (3),
(4), (6), number field case), for automorphic functions on a finite central covering
`π : E → G(𝔸)` in the setting of Mœglin–Waldspurger I.1.1–I.1.3. Each statement keeps the
group-scheme data of the corresponding linear statement and adds the covering, the lift `σ`
of `G(F)` and the lifts of the adelic unipotent radicals. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

/-- Meromorphic continuation of Eisenstein series on a finite central covering
(Bernstein–Lapid, Theorem 2.3 (1), number field case, in the Fréchet form of the Corollary
of §8.6). In the setting of `EisensteinMeromorphicContinuationStatement`, let `π : E → G(𝔸)`
be a finite central covering with a lift `σ` of `G(F)` and a lift `ι_U` of `U(𝔸)`, and let
`φ` be an automorphic function on `ι_U(U(𝔸)) σ(M(F)) \ E`. Then there is a function `E'` on
`X^*(P) ⊗ ℂ` with values in the functions on `E` such that `E'(λ)` is the Eisenstein series
`E(·, φ, λ)` for `Re λ` sufficiently regular, and near every point, in every linear
coordinate system, `E'` is a meromorphic function with values in one Fréchet space of right
`L`-invariant functions of uniform moderate growth on `σ(G(F)) \ E` (`L` a finite-level
subgroup of `E`), whose value at every regular point is an automorphic function on
`σ(G(F)) \ E`. -/
def CoverEisensteinMeromorphicContinuationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∃ E' : ComplexCharacterParameter F P → E → ℂ,
        (∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
          E' lam = eisensteinSeries hK π σ φ lam) ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ (f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L)
                (D : Set W),
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D ∧
                ∀ s ∈ D, UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                    E' (e s) ∧
                  IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range
                    (K.comap (ofInfinite F G).toMonoidHom) rho (E' (e s))

/-- Meromorphic continuation of intertwining operators on a finite central covering
(Bernstein–Lapid, Theorem 2.3 (3), number field case). In the setting of
`IntertwiningMeromorphicContinuationStatement`, let `π : E → G(𝔸)` be a finite central
covering with a lift `σ` of `G(F)` and lifts `ι_U`, `ι_V` of `U(𝔸)`, `V(𝔸)`, and let `φ` be an
automorphic function on `ι_U(U(𝔸)) σ(M(F)) \ E`. Then there are finitely many automorphic
functions `ψ i` on `ι_V(V(𝔸)) σ(M'(F)) \ E` and scalar functions `coeff i` on `X^*(P) ⊗ ℂ`,
meromorphic in linear coordinates, with `M(w, λ)φ = ∑ i, coeff i λ • ψ i` for `Re λ`
sufficiently regular. -/
def CoverIntertwiningMeromorphicContinuationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsRationalLeviSubgroup l' → IsIso (subgroupMultiplication l' iV) → l' ≫ π' = 𝟙 M' →
    IsWeylConjugation p l q l' w c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∃ (k : ℕ) (ψ : Fin k → E → ℂ)
        (coeff : Fin k → ComplexCharacterParameter F P → ℂ)
        (D : Set (ComplexCharacterParameter F P)),
        (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV l' jV)
          (K.comap (ofInfinite F G).toMonoidHom) rho (ψ i)) ∧
        (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) ∧
        ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
          ∀ g : E,
            intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam g = ∑ i, coeff i lam * ψ i g

/-- Functional equation of Eisenstein series on a finite central covering (Bernstein–Lapid,
Theorem 2.3 (4), number field case). In the setting of `EisensteinFunctionalEquationStatement`,
let `π : E → G(𝔸)` be a finite central covering with a lift `σ` of `G(F)` and lifts `ι_U`,
`ι_V` of `U(𝔸)`, `V(𝔸)`, and let `φ` be an automorphic function on
`ι_U(U(𝔸)) σ(M(F)) \ E`. Take

* `EP`, meromorphic in `λ` at each point of `E` with one domain `DP`, equal to `E(φ, λ)` for
  `Re λ` sufficiently regular;
* automorphic functions `ψ i` on `ι_V(V(𝔸)) σ(M'(F)) \ E` and meromorphic `coeff i` (domain
  `D`) with `M(w, λ)φ = ∑ i, coeff i λ • ψ i` for `Re λ` sufficiently regular;
* `EQ i`, meromorphic in `μ ∈ X^*(Q) ⊗ ℂ` at each point with one domain `DQ`, equal to
  `E(ψ i, μ)` for `Re μ` sufficiently regular.

Then `EP λ g = ∑ i, coeff i λ * EQ i (wλ) g` whenever `λ ∈ DP ∩ D` and `wλ ∈ DQ`. -/
def CoverEisensteinFunctionalEquationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (a' : A'.toGrp ⟶ M') (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV → l' ≫ π' = 𝟙 M' →
    IsWeylConjugation p l q l' w c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∀ (EP : ComplexCharacterParameter F P → E → ℂ)
        (DP : Set (ComplexCharacterParameter F P)),
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => EP lam g) DP) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
          EP lam = eisensteinSeries hK π σ φ lam) →
      ∀ (k : ℕ) (ψ : Fin k → E → ℂ)
        (coeff : Fin k → ComplexCharacterParameter F P → ℂ)
        (D : Set (ComplexCharacterParameter F P)),
        (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV l' jV)
          (K.comap (ofInfinite F G).toMonoidHom) rho (ψ i)) →
        (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
          intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam g =
            ∑ i, coeff i lam * ψ i g) →
      ∀ (EQ : Fin k → ComplexCharacterParameter F Q → E → ℂ)
        (DQ : Set (ComplexCharacterParameter F Q)),
        (∀ i g, IsMeromorphicInCoordinatesOn (fun mu => EQ i mu g) DQ) →
        (∀ i, ∃ R : ℝ, ∀ mu, r'.IsRegularParameter hA' hT' R mu →
          EQ i mu = eisensteinSeries hK' π σ (ψ i) mu) →
      ∀ lam ∈ DP ∩ D, weylParameter l c π' lam ∈ DQ → ∀ g : E,
        EP lam g = ∑ i, coeff i lam * EQ i (weylParameter l c π' lam) g

/-- Singularities of intertwining operators on a finite central covering lie along root
hyperplanes (Bernstein–Lapid, Theorem 2.3 (6), first sentence, number field case). In the
setting of `CoverIntertwiningMeromorphicContinuationStatement`, let `ψ i` and meromorphic
`coeff i` (domain `D`) satisfy `M(w, λ)φ = ∑ i, coeff i λ • ψ i` for `Re λ` sufficiently
regular. Then near every point `λ₀ = e s₀` (in any linear coordinates `e`) there are finitely
many roots `β` of `A` in the unipotent radical of `P` and an exponent `m` such that, for every
`g ∈ E`, `λ ↦ (∏ β, B(λ - λ₀, β))^m · ∑ i, coeff i λ * ψ i g` agrees on `D` with a function
holomorphic on one neighbourhood of `λ₀`. -/
def CoverIntertwiningRootHyperplaneStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsRationalLeviSubgroup l' → IsIso (subgroupMultiplication l' iV) → l' ≫ π' = 𝟙 M' →
    IsWeylConjugation p l q l' w c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∀ (k : ℕ) (ψ : Fin k → E → ℂ)
        (coeff : Fin k → ComplexCharacterParameter F P → ℂ)
        (D : Set (ComplexCharacterParameter F P)),
        (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
          intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam g =
            ∑ i, coeff i lam * ψ i g) →
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
        ∃ (S : Finset (characterLattice A)) (m : ℕ) (W : Set (Fin n → ℂ)),
          (S : Set (characterLattice A)) ⊆ r.unipotentRoots ∧ IsOpen W ∧ s₀ ∈ W ∧
          ∀ g : E, ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
            ∀ s ∈ W, e s ∈ D →
              h s = (∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m *
                ∑ i, coeff i (e s) * ψ i g

/-- Singularities of Eisenstein series on a finite central covering lie along root
hyperplanes (Bernstein–Lapid, Theorem 2.3 (6), second sentence, in the local form of the
Corollary in §8.6, number field case). In the setting of
`CoverEisensteinMeromorphicContinuationStatement`, let `EP` be meromorphic in `λ` at every
point of `E` with one domain `DP` and equal to `E(φ, λ)` for `Re λ` sufficiently regular.
Then near every point `λ₀ = e s₀` there are finitely many roots `β` of `A` in the unipotent
radical and an exponent `m` such that, for every `g ∈ E`, `λ ↦ (∏ β, B(λ - λ₀, β))^m · EP λ g`
agrees on `DP` with a function holomorphic on one neighbourhood of `λ₀`. -/
def CoverEisensteinRootHyperplaneStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∀ (EP : ComplexCharacterParameter F P → E → ℂ)
        (DP : Set (ComplexCharacterParameter F P)),
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => EP lam g) DP) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
          EP lam = eisensteinSeries hK π σ φ lam) →
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
        ∃ (S : Finset (characterLattice A)) (m : ℕ) (W : Set (Fin n → ℂ)),
          (S : Set (characterLattice A)) ⊆ r.unipotentRoots ∧ IsOpen W ∧ s₀ ∈ W ∧
          ∀ g : E, ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
            ∀ s ∈ W, e s ∈ DP →
              h s = (∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m * EP (e s) g

/-- Bernstein–Lapid, Theorem 2.3 (6), on finite central coverings: the singularities of
`M(w, λ)φ` and of `E(φ, λ)` lie along root hyperplanes. -/
def CoverRootHyperplaneSingularitiesStatement : Prop :=
  CoverIntertwiningRootHyperplaneStatement.{u, v} ∧ CoverEisensteinRootHyperplaneStatement.{u, v}

/-- Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), number field case, on finite central
coverings of adelic groups. -/
def CoverEisensteinTheoremStatement : Prop :=
  CoverEisensteinMeromorphicContinuationStatement.{u, v} ∧
    CoverIntertwiningMeromorphicContinuationStatement.{u, v} ∧
    CoverEisensteinFunctionalEquationStatement.{u, v} ∧
    CoverRootHyperplaneSingularitiesStatement.{u, v}

end Langlands.Covering.CentralCover
