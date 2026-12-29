import Langlands.Global.SplitBCSameLeviIntertwining
import Langlands.Global.AdelicIntertwiningCocycleStatement

/-!
# Langlands' functional equation `M_{P|P'} M_{P'|P} = 1` for split `Sp_{2n}` and `SO_{2n+1}`

This module states, without proof, the inverse form of Langlands' functional equation (2.3.12)
of Arthur, *The endoscopic classification of representations* (p. 85), for the same-Levi global
intertwining operators `sameLeviIntertwiningOperator` of the split groups `Sp_{2n}` and
`SO_{2n+1}` over a number field: for two parabolics `P, P'` with the common standard Levi `M`,
`M_{P|P'}(λ) M_{P'|P}(λ) = 1` as meromorphic functions of `λ`. It is the case `P'' = P` of
(2.3.12), with `M_{P|P}(λ) = 1`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Analysis.Meromorphic

/-- **Langlands' functional equation in inverse form (Arthur, (2.3.12) with `P'' = P`), split
`B` and `C` families.** Let `K` be a number field, `G = splitBC K b n`, `c` cuts with standard
Levi `M = standardLevi K b n c`, and `e, e'` chamber weights of `c`, with block parabolics
`P = P_e`, `P' = P_{e'}` (unipotent radicals `N_P`, `N_{P'}`, Levi inclusions
`chamberLeviHom he`, `chamberLeviHom he'`, Levi projections `chamberLeviProjection`). Assume that
`G` is connected reductive, that `P` is a parabolic subgroup with rational Levi subgroup `M` and
`M ⋉ N_P ≅ P`, that `N_P` and `N_{P'}` are the unipotent radicals, and take parabolic root
presentations `r`, `r'` of `(P, M)` and `(P', M)` with split tori (they define the regions
`Re λ` sufficiently regular). Let `𝒦` be a maximal compact subgroup of `G(𝔸_K)` with
`P(𝔸)𝒦 = P'(𝔸)𝒦 = G(𝔸)`, and `φ ∈ 𝒜_P` an automorphic function on `N_P(𝔸) M(K) \ G(𝔸)`. Take

* functions `ψ i ∈ 𝒜_{P'}` and meromorphic `coeff i` (domain `D`) with
  `M_{P'|P}(λ)φ = ∑ i, coeff i λ • ψ i` for `Re λ` sufficiently regular;
* functions `χ j` and meromorphic `coeff' i j` on `X^*(P') ⊗ ℂ` (domain `D'`) with
  `M_{P|P'}(μ)(ψ i) = ∑ j, coeff' i j μ • χ j` for `Re μ` sufficiently regular.

Then `∑ i, coeff i λ * ∑ j, coeff' i j λ' * χ j g = φ g` for every `λ ∈ D` whose transport
`λ' ∈ X^*(P') ⊗ ℂ` (restriction along `P' → M → P`) lies in `D'`: the meromorphic continuation
of `M_{P|P'}(λ') M_{P'|P}(λ)` is the identity. -/
def SplitBCIntertwiningInverseStatement : Prop :=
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
      (φ : AdelicGroupPoints K (splitBC K b n) → ℂ),
      IsMaximalCompactSubgroup K (splitBC K b n) 𝒦 → IsClosedSubgroup rho →
      IsAutomorphicFunctionOn K (splitBC K b n) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K b n e) (chamberUnipotentHom K b n e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (splitBC K b n)).toMonoidHom) rho φ →
      ∀ (k : ℕ) (ψ : Fin k → AdelicGroupPoints K (splitBC K b n) → ℂ)
        (coeff : Fin k → ComplexCharacterParameter K (chamberParabolic K b n e) → ℂ)
        (D : Set (ComplexCharacterParameter K (chamberParabolic K b n e))),
        (∀ i, IsAutomorphicFunctionOn K (splitBC K b n) hsmooth hcalc
          (parabolicQuotientSubgroup K (chamberParabolicHom K b n e')
            (chamberUnipotentHom K b n e') (chamberLeviHom he'))
          (𝒦.comap (ofInfinite K (splitBC K b n)).toMonoidHom) rho (ψ i)) →
        (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
          sameLeviIntertwiningOperator he he' hK hK' φ lam g = ∑ i, coeff i lam * ψ i g) →
      ∀ (k' : ℕ) (χ : Fin k' → AdelicGroupPoints K (splitBC K b n) → ℂ)
        (coeff' : Fin k → Fin k' → ComplexCharacterParameter K (chamberParabolic K b n e') → ℂ)
        (D' : Set (ComplexCharacterParameter K (chamberParabolic K b n e'))),
        (∀ i j, IsMeromorphicInCoordinatesOn (coeff' i j) D') →
        (∀ i, ∃ R : ℝ, ∀ mu, r'.IsRegularParameter hA' hT' R mu → ∀ g,
          sameLeviIntertwiningOperator he' he hK' hK (ψ i) mu g =
            ∑ j, coeff' i j mu * χ j g) →
      ∀ lam ∈ D,
        weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam ∈ D' →
        ∀ g : AdelicGroupPoints K (splitBC K b n),
          ∑ i, coeff i lam * ∑ j, coeff' i j
            (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) * χ j g =
              φ g

end Langlands.Global.ClassicalMatrixModel
