import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Analysis.Meromorphic.FiniteDimensionalValues

/-! # Reduction of intertwining continuation on a finite central covering

A finite span on sufficiently regular parameters and a meromorphic continuation in the
space of functions on the covering imply meromorphic coefficients in an automorphic
expansion of the intertwining operator. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

/-- The covering form of the finiteness lemma of Bernstein–Lapid §8.2. The intertwining
integral on sufficiently regular parameters takes values in the span of a fixed finite
family of cover automorphic functions for the target parabolic. -/
def CoverIntertwiningFiniteSpanStatement : Prop :=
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
      ∃ (k : ℕ) (ψ : Fin k → E → ℂ),
        (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV l' jV)
          (K.comap (ofInfinite F G).toMonoidHom) rho (ψ i)) ∧
        ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
          intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam ∈
            Submodule.span ℂ (Set.range ψ)

/-- The covering form of weak meromorphic continuation in Bernstein–Lapid §8.5. The
intertwining integral continues meromorphically to the complex character space with values in
`E → ℂ` with the topology of pointwise convergence. -/
def CoverIntertwiningWeakMeromorphicContinuationStatement : Prop :=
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
      ∃ (family : ComplexCharacterParameter F P → E → ℂ)
        (D : Set (ComplexCharacterParameter F P)),
        IsMeromorphicInCoordinatesOn family D ∧
        ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
          family lam = intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam

/-- Finite span and weak meromorphic continuation imply the finite meromorphic expansion
in `CoverIntertwiningMeromorphicContinuationStatement`. -/
def CoverIntertwiningMeromorphicContinuationReductionStatement : Prop :=
  CoverIntertwiningFiniteSpanStatement.{u, v} →
    CoverIntertwiningWeakMeromorphicContinuationStatement.{u, v} →
      CoverIntertwiningMeromorphicContinuationStatement.{u, v}

/-- A parameter regular at a larger threshold is regular at a smaller threshold. -/
private theorem isRegularParameter_mono {F : Type u} [Field F] [NumberField F]
    {G P M : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
    {r : ParabolicRootPresentation p l a}
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    {hA : IsSplitTorus A.toGrp} {hT : IsSplitTorus r.data.T.toGrp} {R R' : ℝ}
    {lam : ComplexCharacterParameter F P} (h : r.IsRegularParameter hA hT R' lam)
    (hR : R ≤ R') : r.IsRegularParameter hA hT R lam :=
  fun α hα => lt_of_le_of_lt hR (h α hα)

/-- Extract the meromorphic coefficients by finitely many evaluations on the covering. -/
theorem coverIntertwiningMeromorphicContinuationReduction :
    CoverIntertwiningMeromorphicContinuationReductionStatement.{u, v} := by
  intro hfin hweak F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c
    hG hU hQ hV hl' hiso hπ' hW E _ _ _ π σ jU jV hcover hσ hjU hjV K hK hK' N d
    rho hsmooth hcalc φ hmax hrho hφ
  obtain ⟨k, ψ, hψ, R₁, hR₁⟩ := hfin F G P M U Q M' V A p iU l a r hA hT q iV l' π' w c
    hG hU hQ hV hl' hiso hπ' hW E π σ jU jV hcover hσ hjU hjV
    K hK hK' rho hsmooth hcalc φ hmax hrho hφ
  obtain ⟨family, D, hfamily, R₂, hR₂⟩ := hweak F G P M U Q M' V A p iU l a r hA hT q iV l' π' w c
    hG hU hQ hV hl' hiso hπ' hW E π σ jU jV hcover hσ hjU hjV
    K hK hK' rho hsmooth hcalc φ hmax hrho hφ
  obtain ⟨m, basis, coeff, hbasis, hcoeff, hexp⟩ :=
    exists_meromorphic_expansion_of_mem_span
      (IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV l' jV)
        (K.comap (ofInfinite F G).toMonoidHom) rho) ψ hψ hfamily
      (S := {lam | r.IsRegularParameter hA hT (max R₁ R₂) lam}) (fun lam hlam => by
        rw [hR₂ lam (isRegularParameter_mono hlam (le_max_right R₁ R₂))]
        exact hR₁ lam (isRegularParameter_mono hlam (le_max_left R₁ R₂)))
  refine ⟨m, basis, coeff, D, hbasis, hcoeff, max R₁ R₂, fun lam hlam g => ?_⟩
  rw [← hR₂ lam (isRegularParameter_mono hlam (le_max_right R₁ R₂))]
  exact hexp lam hlam g

end Langlands.Covering.CentralCover
