import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Global.AdelicEisensteinAnalyticSystemStatement

/-! # The analytic system characterizing Eisenstein series on a finite central covering

Bernstein–Lapid, Proposition of §8.4 (the system `Ξ_fnl(λ)`), with Lemma 8.1 (its solutions
are automorphic forms) and the Fréchet refinement of the Corollary at the end of §8.6, number
field case, on a finite central covering `π : E → G(𝔸)` in the setting of
`CoverEisensteinMeromorphicContinuationStatement`: on every bounded open set of parameters
there is a holomorphic system of linear equations on one Fréchet space of functions of uniform
moderate growth on `σ(G(F)) \ E`, locally of finite type, whose solutions are automorphic
functions and whose unique solution at a sufficiently regular parameter `λ` is the Eisenstein
series `E(φ, λ)`. -/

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

/-- The Eisenstein series of `φ` on a finite central covering is characterized by an analytic
system of linear equations (Bernstein–Lapid, Proposition of §8.4 with Lemma 8.1 and the
Corollary of §8.6, number field case, on the covering). In the setting of
`CoverEisensteinMeromorphicContinuationStatement` there is `R₀` such that for every linear
coordinate system `e : ℂⁿ ≃ X^*(P) ⊗ ℂ` and every bounded open set `W ⊆ ℂⁿ` there are a real
`R`, a finite-level subgroup `L` of `E` and a family `eqn i s v = c i s`, `i ∈ Idx`, of scalar
linear equations on `v ∈ 𝔉^R_L` (`UniformGrowthFrechetSpace`), parametrized by `s ∈ W`,
such that

* the system is analytic on `W` (`IsAnalyticSystem`) and its solution sets are locally of
  finite type (`IsLocallyFiniteType`);
* at every `s ∈ W` with `e s` `R₀`-regular, the system has exactly one solution, whose
  underlying function is the Eisenstein series `E(φ, e s)` on `E`;
* at every `s ∈ W`, every solution is an automorphic function on `σ(G(F)) \ E`. -/
def CoverEisensteinAnalyticSystemStatement : Prop :=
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
      ∃ R₀ : ℝ, ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
        (W : TopologicalSpace.Opens (Fin n → ℂ)), Bornology.IsBounded (W : Set (Fin n → ℂ)) →
          ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
            ∃ (Idx : Type v)
              (eqn : Idx → W →
                UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ)
              (c : Idx → W → ℂ),
              IsAnalyticSystem 𝓘(ℂ, Fin n → ℂ) eqn c ∧
              IsLocallyFiniteType 𝓘(ℂ, Fin n → ℂ) (systemSolutions eqn c) ∧
              (∀ s : W, r.IsRegularParameter hA hT R₀ (e s) →
                ∃ v : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                  UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L v =
                      eisensteinSeries hK π σ φ (e s) ∧
                    systemSolutions eqn c s = {v}) ∧
              ∀ s : W, ∀ v ∈ systemSolutions eqn c s,
                IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range
                  (K.comap (ofInfinite F G).toMonoidHom) rho
                  (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L v)

end Langlands.Covering.CentralCover
