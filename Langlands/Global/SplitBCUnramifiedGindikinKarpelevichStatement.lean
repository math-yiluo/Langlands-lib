import Langlands.Global.SplitBCUnramifiedConstant
import Langlands.Global.AdelicIntertwiningCocycleStatement
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter

/-!
# The unramified places of the same-Levi intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}`

This module states, without proof, the evaluation of the intertwining integral over the finite
adeles away from a finite place `u` on automorphic functions that are unramified away from `u`:
the formula of Gindikin–Karpelevich at every finite place `v ≠ u`, in the form of Langlands, and
the product over these places. This is the computation at the unramified places behind the
factorization (2.3.13)–(2.3.14) of the global intertwining operators in Arthur, *The endoscopic
classification of representations* (§2.3, pp. 84–85), which Arthur leaves implicit.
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
open scoped Langlands.PadicField.CanonicalLocalField

/-- **The unramified intertwining integrals away from `u` (Gindikin–Karpelevich; Langlands;
Arthur, §2.3, pp. 84–85), split `B` and `C` families.** Let `K`, `G = splitBC K b n`, `c`, `e`,
`e'`, `P`, `P'`, the parabolic root presentation `r` of `(P, M)`, `𝒦` and the automorphic function
`φ ∈ 𝒜_P` be as in the statement of Langlands' functional equation for these groups
(module `Langlands.Global.SplitBCIntertwiningInverseStatement`). Let `u` be a finite place of
`K`, `ψ v` the local components `CuspidalWhittaker.localCharacter K v` of the standard character
of `𝔸_K / K` at the finite places `v`, with self-dual Haar measures `μF v`, and `mu_fin` a Borel
measure on `(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})` pinned by the volumes of the integral points
(`IsPinnedAwayMeasure`). Suppose that at every finite place `v ≠ u` the image `K_v` of
`integralSubgroup K b n v` in `G(𝔸_K)` lies in `𝒦` and `φ` is right invariant under it.

Then there is `R` such that for every `λ` with `Re λ` `R`-regular the following holds, with
`φ_λ = φ · m_P^λ`. Let `t_v ∈ (ℂˣ)^n` (`v ≠ u` finite) be such that at every finite `v ≠ u` the
slices `m ↦ φ_λ(y ι_v(m))` (`y ∈ G(𝔸_K)` with `y_v = 1`, `m` in the standard Levi subgroup `M` of
the matrix model over `F_v = CompletionPadic.padicField v`, `ι_v = finitePlaceEmbedding`) have,
under right translation, the spherical Hecke eigencharacter `χ_{t_v} δ_{B_Q}^{1/2}` for the
compact subgroup `K_M = M ∩ K_v`, the upper triangular Borel subgroup `B_M` of `M` and the local
chamber parabolic `Q` of `P` (`chamberSatakeCharacter`; `HasSphericalEigencharacter`, which
includes a nonzero `K_M`-fixed slice). Then the constants
`c_v(t_v) = unramifiedConstant v (μF v) he he' t_v` have a product `C = ∏_{v ≠ u} c_v(t_v)`
(`HasProd`), and for every `x ∈ G(𝔸_K)` whose components at the finite places `v ≠ u` lie in the
integral subgroups,
`∫_{(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})} φ_λ(n x) dn = C · φ_λ(x)`
(`weylQuotientIntegral` against `mu_fin`). -/
def SplitBCUnramifiedGindikinKarpelevichStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (e e' : SplitBC.Index b n → ℤ)
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (A : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (splitBC K b n).X.hom]
    (a : A.toGrp ⟶ standardLevi K b n c)
    (r : ParabolicRootPresentation (chamberParabolicHom K b n e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive (splitBC K b n) →
    IsParabolicSubgroup (chamberParabolicHom K b n e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K b n e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n)))
      (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
      (_hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦) {N d : ℕ}
      (rho : MatrixRepresentation (splitBC K b n) (Fin N))
      (hsmooth : SmoothOfRelativeDimension d (splitBC K b n).X.hom)
      (hcalc : AdelicDifferentialCommutator K (splitBC K b n) hsmooth)
      (φ : AdelicGroupPoints K (splitBC K b n) → ℂ),
      IsMaximalCompactSubgroup K (splitBC K b n) 𝒦 → IsClosedSubgroup rho →
      IsAutomorphicFunctionOn K (splitBC K b n) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K b n e) (chamberUnipotentHom K b n e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (splitBC K b n)).toMonoidHom) rho φ →
    ∀ (u : FinitePlace K)
      (ψ : ∀ v : FinitePlace K,
        @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
          (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology)
      (μF : ∀ v : FinitePlace K, LocalFactor.PadicAbelian.SelfDualHaar
        (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)) (ψ v))
      (mu_fin : @Measure (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) (borel _)),
      (∀ (v : FinitePlace K) (t : FiniteCompletion K v),
        @HarmonicAnalysis.UnitaryAdditiveCharacter.toAddChar _ _
            (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology (ψ v) t =
          _root_.Langlands.Automorphic.CuspidalWhittaker.localCharacter K v t) →
      IsPinnedAwayMeasure u μF he he' mu_fin →
      (∀ v : FinitePlace K, v ≠ u → ∀ k ∈ integralSubgroup K b n v,
        ofPlace K (splitBC K b n) (.inr v) k ∈ 𝒦 ∧
          ∀ x, φ (x * ofPlace K (splitBC K b n) (.inr v) k) = φ x) →
      letI : MeasurableSpace (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) := borel _
      ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        ∀ t : FinitePlace K → Fin n → ℂˣ,
          (∀ v : FinitePlace K, v ≠ u →
            HasSphericalEigencharacter
              (fun h (f : localLevi b (CompletionPadic.padicField v) c → ℂ) m => f (m * h))
              (leviIntegralSubgroup b (CompletionPadic.padicField v) v (finiteCompletionEquiv v)
                (continuous_finiteCompletionEquiv v) (continuous_finiteCompletionEquiv_symm v) c)
              (leviBorel b (CompletionPadic.padicField v) c)
              (chamberSatakeCharacter v he (t v))
              {f | ∃ y : AdelicGroupPoints K (splitBC K b n),
                atPlace K (splitBC K b n) (.inr v) y = 1 ∧
                  f = fun m : localLevi b (CompletionPadic.padicField v) c =>
                    hK.parameterTwist φ lam
                    (y * finitePlaceEmbedding (CompletionPadic.padicField v) v
                      (finiteCompletionEquiv v) (continuous_finiteCompletionEquiv v)
                      (continuous_finiteCompletionEquiv_symm v)
                      (m : SplitBC.points b n (CompletionPadic.padicField v).Carrier))}) →
          ∃ C : ℂ,
            HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
              unramifiedConstant v.1 (μF v.1) he he' (t v.1)) C ∧
            ∀ x : AdelicGroupPoints K (splitBC K b n),
              (∀ v : FinitePlace K, v ≠ u →
                atPlace K (splitBC K b n) (.inr v) x ∈ integralSubgroup K b n v) →
              weylQuotientIntegral (finiteAwaySubgroup K b n u).subtype mu_fin
                  (hK.parameterTwist φ lam) x =
                C * hK.parameterTwist φ lam x

end Langlands.Global.ClassicalMatrixModel
