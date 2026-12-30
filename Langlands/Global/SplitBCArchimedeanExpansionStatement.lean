import Langlands.Global.SplitBCInducedSlice
import Langlands.Global.SplitBCGenericParameter
import Langlands.Global.SplitBCPlaceIntertwining
import Langlands.Global.AdelicIntertwiningCocycleStatement
import Langlands.Global.AdelicGroupProduct
import Langlands.Analysis.Meromorphic.LinearCoordinates

/-!
# Archimedean expansion of the same-Levi intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}`

Let `G = splitBC K b n` over a number field `K`, `P`, `P'` the block parabolics of two chamber
weights of the cuts `c`, with common standard Levi `M = GL_{n_1} × ⋯ × GL_{n_r} × G_-`. This
module defines the archimedean part of the same-Levi intertwining operator `M_{P'|P}(λ)`,

`archimedeanIntertwining … φ λ x = m_{P'}(x)^{-λ'} ∫_{(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)} φ_λ(n x) dn`,

and the height factor `finiteHeightFactor … λ x = m_P(x_f)^λ m_{P'}(x_f)^{-λ'}` of the finite
component `x_f` of `x`, and states, without proof, the archimedean input of Arthur's proof of
Proposition 2.3.1 (§2.3, pp. 85–86, the archimedean places in (2.3.13)–(2.3.16)): for a form
`φ ∈ 𝒜_P` induced from an irreducible cuspidal representation of the `GL` blocks and an
irreducible discrete summand of `G_-`, the archimedean operators `M_{P'|P}(λ)` and `M_{P|P'}(μ)`
act on finitely many functions with coefficients meromorphic in `λ` and in `μ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Global.PositiveRealTorus
open _root_.Langlands.Analysis.Meromorphic

local instance archimedeanExpansionGeneralLinearIsAffine (K : Type u) [Field K] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of K)

local instance archimedeanExpansionGeneralLinearSmooth (K : Type u) [Field K] (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of K)

variable {K : Type u} [Field K] [NumberField K] {b : SplitBC.Family} {n : ℕ}
  {c : EvenOrthogonal.Cuts n}

/-- **Archimedean same-Levi intertwining operator.** For chamber weights `e`, `e'` of the cuts `c`
(block parabolics `P`, `P'` of `G = splitBC K b n` with common Levi `M`), a subgroup `𝒦` of
`G(𝔸_K)` with `P(𝔸)𝒦 = P'(𝔸)𝒦 = G(𝔸)`, a Borel measure `mu` on
`(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)`, a function `φ` on `G(𝔸_K)` and `λ ∈ X^*(P) ⊗ ℂ`, this is
`m_{P'}(x)^{-λ'} ∫_{(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)} φ_λ(n x) dn`, with `φ_λ = φ · m_P^λ`
(`parameterTwist`) and `λ'` the transport of `λ` to `X^*(P') ⊗ ℂ` through `M`: the archimedean
factor of `sameLeviIntertwiningOperator`, with the global height of `x`. -/
def archimedeanIntertwining {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') {𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n))}
    (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
    (hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦)
    (mu : @Measure (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) (borel _))
    (φ : AdelicGroupPoints K (splitBC K b n) → ℂ)
    (lam : ComplexCharacterParameter K (chamberParabolic K b n e))
    (x : AdelicGroupPoints K (splitBC K b n)) : ℂ :=
  letI : MeasurableSpace (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) := borel _
  hK'.heightPower (-weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) x *
    weylQuotientIntegral (archimedeanSubgroup K b n).subtype mu (hK.parameterTwist φ lam) x

/-- **The finite-place height factor.** For `x ∈ G(𝔸_K)` with finite component `x_f` (placed in
`G(𝔸_K)` with trivial archimedean components) and `λ ∈ X^*(P) ⊗ ℂ`, this is
`m_P(x_f)^λ m_{P'}(x_f)^{-λ'}`, `λ'` the transport of `λ` to `X^*(P') ⊗ ℂ` through `M`: the part
of the heights in `archimedeanIntertwining` that the archimedean integral does not change. -/
def finiteHeightFactor {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') {𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n))}
    (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
    (hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦)
    (lam : ComplexCharacterParameter K (chamberParabolic K b n e))
    (x : AdelicGroupPoints K (splitBC K b n)) : ℂ :=
  let xf := ofFinite K (splitBC K b n) (AdelicGroupPoints.finite K (splitBC K b n) x)
  hK.heightPower lam xf *
    hK'.heightPower (-weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) xf

/-- **Absolute convergence of the archimedean integral.** For `e`, `e'`, `𝒦` and the measure
`mu` on `(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)` as in `archimedeanIntertwining`, a function `φ` on
`G(𝔸_K)`, `λ ∈ X^*(P) ⊗ ℂ` and `x ∈ G(𝔸_K)`: the integrand `q ↦ φ_λ(n_q x)` of
`archimedeanIntertwining … mu φ λ x`, at the chosen representatives `n_q` of the cosets `q`, is
`mu`-integrable. -/
def IsArchimedeanIntegrable {e e' : SplitBC.Index b n → ℤ}
    {𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n))}
    (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
    (mu : @Measure (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) (borel _))
    (φ : AdelicGroupPoints K (splitBC K b n) → ℂ)
    (lam : ComplexCharacterParameter K (chamberParabolic K b n e))
    (x : AdelicGroupPoints K (splitBC K b n)) : Prop :=
  letI : MeasurableSpace (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) := borel _
  Integrable (fun q : AwayQuotient K b n e e' (archimedeanSubgroup K b n) =>
    hK.parameterTwist φ lam ((archimedeanSubgroup K b n).subtype
      ((Quotient.out q : (chamberUnipotentAdelicPoints K b n e').subgroupOf
        (archimedeanSubgroup K b n)) : archimedeanSubgroup K b n) * x)) mu

/-- **Archimedean expansion of the same-Levi intertwining operators, split `B` and `C`
families.** Let `K`, `G = splitBC K b n`, `c`, `e`, `e'`, `P`, `P'`, the parabolic root
presentations `r`, `r'` of `(P, M)` and `(P', M)`, and `𝒦` be as in the statement of Langlands'
functional equation for these groups (module `Langlands.Global.SplitBCIntertwiningInverseStatement`).
Let `Π̇_k ⊆ L²_cusp(GL_{n_k})` be irreducible summands (`IsIrreducibleSummand`), `P_-` an
irreducible closed invariant subspace of `L²` of `G_- = splitBC K b (n - c.last)`, and
`φ ∈ 𝒜_P` an automorphic function on `N_P(𝔸) M(K) \ G(𝔸)` induced from `(⊗_k Π̇_k) ⊗ P_-`
(`IsInducedFromSlices`). Let `mu`, `mu'` be Borel measures on
`(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)` and `(N_{P'} ∩ N_P)(𝔸_∞) \ N_P(𝔸_∞)`, invariant under right
translation and finite on compact sets. Then there are functions `ψ j`, `χ l` on `G(𝔸_K)`,
functions `coeff j` on `X^*(P) ⊗ ℂ` and `coeff' j l` on `X^*(P') ⊗ ℂ`, meromorphic with domains
of holomorphy `Dc`, `Dc'`, such that

1. `J_∞(λ)φ(x) = m_P(x_f)^λ m_{P'}(x_f)^{-λ'} ∑_j coeff j λ · ψ j x` for every `x` and every `λ`
   with `Re λ` sufficiently regular for `P`, where `J_∞ = archimedeanIntertwining … mu`;
2. `J'_∞(μ)(ψ j)(x) = m_{P'}(x_f)^μ m_P(x_f)^{-μ'} ∑_l coeff' j l μ · χ l x` for every `j`, every
   `x` and every `μ ∈ X^*(P') ⊗ ℂ` with `Re μ` sufficiently regular for `P'`, where
   `J'_∞ = archimedeanIntertwining … mu'` is the archimedean operator from `P'` back to `P`, and
   the integral defining `J'_∞(μ)(ψ j)(x)` converges absolutely (`IsArchimedeanIntegrable`).

The height factor is `finiteHeightFactor`. The coefficients do not depend on `x`; only the
archimedean components of the functions are changed by the archimedean integrals, and the
coefficients are the matrix coefficients of the archimedean intertwining operators on the
finitely many `𝒦_∞`-types of `φ`, meromorphic by Harish-Chandra's theory. -/
def SplitBCArchimedeanExpansionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (e e' : SplitBC.Index b n → ℤ)
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (A A' : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (splitBC K b n).X.hom]
    (a : A.toGrp ⟶ standardLevi K b n c)
    (r : ParabolicRootPresentation (chamberParabolicHom K b n e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (a' : A'.toGrp ⟶ standardLevi K b n c)
    (r' : ParabolicRootPresentation (chamberParabolicHom K b n e') (chamberLeviHom he') a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp),
    IsConnectedReductive (splitBC K b n) →
    IsParabolicSubgroup (chamberParabolicHom K b n e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K b n e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n)))
      (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
      (hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦) {N d : ℕ}
      (rho : MatrixRepresentation (splitBC K b n) (Fin N))
      (hsmooth : SmoothOfRelativeDimension d (splitBC K b n).X.hom)
      (hcalc : AdelicDifferentialCommutator K (splitBC K b n) hsmooth)
      (D : ∀ m : ℕ, GeneralLinearCuspidalData K m)
      (Pi : ∀ k : c.ends, Submodule ℂ (D (c.width k)).space)
      (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b (n - c.last))
      (hi : Function.Injective (characterRestrict i))
      [(characterRestrict i).range.FiniteIndex]
      (I : Type u) [Fintype I]
      (eT : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
      [(Measure.haar : Measure (normOneSubgroup K (splitBC K b (n - c.last)))).IsMulRightInvariant]
      (Pm : Submodule ℂ (QuotientL2 K (splitBC K b (n - c.last)) T i
        (positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) T i)))
      (φ : AdelicGroupPoints K (splitBC K b n) → ℂ),
      IsMaximalCompactSubgroup K (splitBC K b n) 𝒦 → IsClosedSubgroup rho →
      (∀ k, (D (c.width k)).IsIrreducibleSummand (Pi k)) →
      (let νQ := positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) T i
       let R := quotientL2RightAction K (splitBC K b (n - c.last)) T i νQ
         (haarQuotientMeasureRightInvariant K (splitBC K b (n - c.last)) T i hi I eT hc)
       IsClosed (Pm : Set (QuotientL2 K (splitBC K b (n - c.last)) T i νQ)) ∧ Pm ≠ ⊥ ∧
         (∀ (g : AdelicGroupPoints K (splitBC K b (n - c.last))), ∀ y ∈ Pm, R g y ∈ Pm) ∧
         ∀ Q : Submodule ℂ (QuotientL2 K (splitBC K b (n - c.last)) T i νQ), Q ≤ Pm →
           IsClosed (Q : Set (QuotientL2 K (splitBC K b (n - c.last)) T i νQ)) →
           (∀ (g : AdelicGroupPoints K (splitBC K b (n - c.last))), ∀ y ∈ Q, R g y ∈ Q) →
             Q = ⊥ ∨ Q = Pm) →
      IsAutomorphicFunctionOn K (splitBC K b n) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K b n e) (chamberUnipotentHom K b n e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (splitBC K b n)).toMonoidHom) rho φ →
      IsInducedFromSlices he (fun k => (D (c.width k)).T) (fun k => (D (c.width k)).i)
        (fun k => (Pi k).map (D (c.width k)).space.subtype) T i Pm φ →
    ∀ (mu : @Measure (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) (borel _))
      (mu' : @Measure (AwayQuotient K b n e' e (archimedeanSubgroup K b n)) (borel _)),
      letI : MeasurableSpace (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) := borel _
      letI : MeasurableSpace (AwayQuotient K b n e' e (archimedeanSubgroup K b n)) := borel _
      (∀ g, MeasurePreserving (QuotientIntegration.rightTranslate _ g) mu mu) →
      IsFiniteMeasureOnCompacts mu →
      (∀ g, MeasurePreserving (QuotientIntegration.rightTranslate _ g) mu' mu') →
      IsFiniteMeasureOnCompacts mu' →
      ∃ (s : ℕ) (ψ : Fin s → AdelicGroupPoints K (splitBC K b n) → ℂ)
        (coeff : Fin s → ComplexCharacterParameter K (chamberParabolic K b n e) → ℂ)
        (Dc : Set (ComplexCharacterParameter K (chamberParabolic K b n e)))
        (s' : ℕ) (χ : Fin s' → AdelicGroupPoints K (splitBC K b n) → ℂ)
        (coeff' : Fin s → Fin s' → ComplexCharacterParameter K (chamberParabolic K b n e') → ℂ)
        (Dc' : Set (ComplexCharacterParameter K (chamberParabolic K b n e'))),
        (∀ j, IsMeromorphicInCoordinatesOn (coeff j) Dc) ∧
        (∀ j l, IsMeromorphicInCoordinatesOn (coeff' j l) Dc') ∧
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
          ∀ x : AdelicGroupPoints K (splitBC K b n),
            archimedeanIntertwining he he' hK hK' mu φ lam x =
              finiteHeightFactor he he' hK hK' lam x * ∑ j, coeff j lam * ψ j x) ∧
        ∀ j, ∃ R : ℝ, ∀ lam', r'.IsRegularParameter hA' hT' R lam' →
          ∀ x : AdelicGroupPoints K (splitBC K b n),
            IsArchimedeanIntegrable hK' mu' (ψ j) lam' x ∧
            archimedeanIntertwining he' he hK' hK mu' (ψ j) lam' x =
              finiteHeightFactor he' he hK' hK lam' x * ∑ l, coeff' j l lam' * χ l x

end Langlands.Global.ClassicalMatrixModel
