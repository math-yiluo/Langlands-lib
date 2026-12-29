import Langlands.Global.EvenOrthogonalSameLeviIntertwining
import Langlands.Global.AdelicIntertwiningCocycleStatement

/-!
# Langlands' functional equation `M_{P|P'} M_{P'|P} = 1` for quasi-split even orthogonal groups

This module states, without proof, the inverse form of Langlands' functional equation (2.3.12)
of Arthur, *The endoscopic classification of representations* (p. 85), for the same-Levi global
intertwining operators `sameLeviIntertwiningOperator` of the quasi-split special orthogonal
groups `SO_{2m+2}` (`groupScheme K m d True`) over a number field: for two parabolics `P, P'`
with the common standard Levi `M`, `M_{P|P'}(λ) M_{P'|P}(λ) = 1` as meromorphic functions of `λ`.
It is the case `P'' = P` of (2.3.12), with `M_{P|P}(λ) = 1`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Analysis.Meromorphic
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord)

/-- **Langlands' functional equation in inverse form (Arthur, (2.3.12) with `P'' = P`),
quasi-split even orthogonal groups.** Let `K` be a number field, `d ∈ Kˣ`,
`G = groupScheme K m d True` the quasi-split `SO_{2m+2}` of the Gram matrix `gram K m d`, `c` cuts
with standard Levi `M = standardLevi K m d True c`, and `e, e'` chamber weights of `c`, with block
parabolics `P = P_e`, `P' = P_{e'}` (unipotent radicals `N_P`, `N_{P'}`, Levi inclusions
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
def EvenOrthogonalIntertwiningInverseStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NeZero (2 : K)] (m : ℕ) (d : Kˣ)
    (c : EvenOrthogonal.Cuts m) (e e' : Coord m → ℤ)
    (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')
    (A A' : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (groupScheme K m d True).X.hom]
    (a : A.toGrp ⟶ standardLevi K m d True c)
    (r : ParabolicRootPresentation (chamberParabolicHom K m d True e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (a' : A'.toGrp ⟶ standardLevi K m d True c)
    (r' : ParabolicRootPresentation (chamberParabolicHom K m d True e') (chamberLeviHom he') a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp),
    IsConnectedReductive (groupScheme K m d True) →
    IsParabolicSubgroup (chamberParabolicHom K m d True e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K m d True e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (groupScheme K m d True)))
      (hK : IsIwasawaCompact (chamberParabolicHom K m d True e) 𝒦)
      (hK' : IsIwasawaCompact (chamberParabolicHom K m d True e') 𝒦) {N dim : ℕ}
      (rho : MatrixRepresentation (groupScheme K m d True) (Fin N))
      (hsmooth : SmoothOfRelativeDimension dim (groupScheme K m d True).X.hom)
      (hcalc : AdelicDifferentialCommutator K (groupScheme K m d True) hsmooth)
      (φ : AdelicGroupPoints K (groupScheme K m d True) → ℂ),
      IsMaximalCompactSubgroup K (groupScheme K m d True) 𝒦 → IsClosedSubgroup rho →
      IsAutomorphicFunctionOn K (groupScheme K m d True) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K m d True e) (chamberUnipotentHom K m d True e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (groupScheme K m d True)).toMonoidHom) rho φ →
      ∀ (k : ℕ) (ψ : Fin k → AdelicGroupPoints K (groupScheme K m d True) → ℂ)
        (coeff : Fin k → ComplexCharacterParameter K (chamberParabolic K m d True e) → ℂ)
        (D : Set (ComplexCharacterParameter K (chamberParabolic K m d True e))),
        (∀ i, IsAutomorphicFunctionOn K (groupScheme K m d True) hsmooth hcalc
          (parabolicQuotientSubgroup K (chamberParabolicHom K m d True e')
            (chamberUnipotentHom K m d True e') (chamberLeviHom he'))
          (𝒦.comap (ofInfinite K (groupScheme K m d True)).toMonoidHom) rho (ψ i)) →
        (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
          sameLeviIntertwiningOperator he he' hK hK' φ lam g = ∑ i, coeff i lam * ψ i g) →
      ∀ (k' : ℕ) (χ : Fin k' → AdelicGroupPoints K (groupScheme K m d True) → ℂ)
        (coeff' : Fin k → Fin k' → ComplexCharacterParameter K (chamberParabolic K m d True e') → ℂ)
        (D' : Set (ComplexCharacterParameter K (chamberParabolic K m d True e'))),
        (∀ i j, IsMeromorphicInCoordinatesOn (coeff' i j) D') →
        (∀ i, ∃ R : ℝ, ∀ mu, r'.IsRegularParameter hA' hT' R mu → ∀ g,
          sameLeviIntertwiningOperator he' he hK' hK (ψ i) mu g =
            ∑ j, coeff' i j mu * χ j g) →
      ∀ lam ∈ D,
        weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam ∈ D' →
        ∀ g : AdelicGroupPoints K (groupScheme K m d True),
          ∑ i, coeff i lam * ∑ j, coeff' i j
            (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) * χ j g =
              φ g

end Langlands.Global.EvenOrthogonalGroupScheme
