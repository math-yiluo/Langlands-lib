import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Covering.CentralCoverLocalFinitenessStatement

/-! # Domination of the Eisenstein system on a finite central covering

The covering form of the domination in the proof of Bernstein–Lapid, Proposition 8.4.
The solutions of the characterizing system `Ξ_fnl` lie among the solutions of `Ξ_main`.
The domination is required in one compact finite level, for every sufficiently large
growth exponent. -/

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

/-- In the setting of `CoverEisensteinMeromorphicContinuationStatement`, there is a uniform
regularity threshold `R₀`. For each bounded open coordinate set `W` there are admissible
covering data of `Ξ_main` on the whole coordinate space, a compact finite-level subgroup
`L` and a threshold `R₁`. At every growth exponent `R ≥ R₁`, scalar continuous linear
equations in the uniform-growth space at `R` and `L` form an analytic system on `W`.
Every solution satisfies `Ξ_main` and is a cover automorphic function on `σ(G(F)) \ E`.
At an `R₀`-regular parameter, the solution is unique and equals the Eisenstein series. -/
def CoverEisensteinSystemDominationStatement : Prop :=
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
      ∀ (hπ : IsFiniteCentralCovering π), IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      letI : Smooth G.X.hom := SmoothOfRelativeDimension.smooth (n := d) (f := G.X.hom)
      ∃ R₀ : ℝ, ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
        (W : TopologicalSpace.Opens (Fin n → ℂ)), Bornology.IsBounded (W : Set (Fin n → ℂ)) →
          ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ G)
            (ν : cocharacterLattice T), IsMaximalSplitTorus iT ∧ IsGenericCocharacter iT ν ∧
          ∃ (Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F)))
            (_ : ∀ α, IsAffine (Ua α).X.left) (u : ∀ α, Ua α ⟶ G)
            (_ : ∀ α, IsClosedImmersion (u α).hom.hom.left)
            (t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp) (nZ : ℕ)
            (z : Fin nZ → AdelicGroupPoints F T.toGrp)
            (D : LocalFinitenessCoverData π σ iT ν u t z)
            (X : CoverLocalFinitenessData E (simpleRelativeRoots iT ν) nZ n ⊤),
            X.IsAdmissible π ∧
          ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧
          ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R →
            ∃ (Idx : Type v)
              (eqn : Idx → W →
                UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ)
              (c : Idx → W → ℂ),
              IsAnalyticSystem 𝓘(ℂ, Fin n → ℂ) eqn c ∧
              (∀ s : W, systemSolutions eqn c s ⊆
                X.solutions hπ D rho hN hrho hsmooth hcalc R L ⟨s.1, trivial⟩) ∧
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
