import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Analysis.Meromorphic.ScalarSumIdentityProof
import Langlands.Global.AdelicWeylParameterEquivalence

/-! # Functional equation from comparison on a regular region of the cover

A comparison with the convergent Eisenstein series for the target parabolic on a nonempty
open set determines the functional equation on the common holomorphy domain. -/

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

/-- The comparison underlying Bernstein–Lapid §8.6 for a finite central covering. For each
regularity threshold for the target parabolic there is a nonempty open set where the Weyl
parameter satisfies that threshold and the continued source Eisenstein series agrees with
the finite combination of target Eisenstein series. -/
def CoverEisensteinFunctionalEquationRegularComparisonStatement : Prop :=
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
      ∀ R : ℝ,
        ∃ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
          (O : Set (Fin n → ℂ)), IsOpen O ∧ O.Nonempty ∧
          ∀ x ∈ O, r'.IsRegularParameter hA' hT' R (weylParameter l c π' (e x)) ∧
            ∀ g : E,
              EP (e x) g = ∑ i, coeff i (e x) *
                eisensteinSeries hK' π σ (ψ i) (weylParameter l c π' (e x)) g

/-- The regular comparison implies the functional equation on the cover. -/
def CoverEisensteinFunctionalEquationRegularComparisonReductionStatement : Prop :=
  CoverEisensteinFunctionalEquationRegularComparisonStatement.{u, v} →
    CoverEisensteinFunctionalEquationStatement.{u, v}

/-- Apply the meromorphic identity theorem at each point of the covering. -/
theorem coverEisensteinFunctionalEquationRegularComparisonReduction :
    CoverEisensteinFunctionalEquationRegularComparisonReductionStatement.{u, v} := by
  classical
  intro compare F _ _ G P M U Q M' V A A' _ _ _ _ _ _
    p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _ hA' hT' π' w c
    hG hU hV hπ' hw E _ _ _ π σ jU jV hcover hσ hjU hjV K hK hK' N d
    rho hsmooth hcalc φ hmax hrho hφ
    EP DP hEP hEPagree k ψ coeff D hψ hcoeff hMagree EQ DQ hEQ hEQagree
  choose R hR using hEQagree
  let T : ℝ := ∑ i, max (R i) 0
  have hbound (i : Fin k) : R i ≤ T :=
    (le_max_left (R i) 0).trans (Finset.single_le_sum (f := fun j => max (R j) 0)
      (fun j _ => le_max_right (R j) 0) (Finset.mem_univ i))
  obtain ⟨n, e, O, hO, hne, hpatch⟩ := compare F G P M U Q M' V A A'
    p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV hπ' hw
    E π σ jU jV hcover hσ hjU hjV K hK hK' rho hsmooth hcalc φ hmax hrho hφ
    EP DP hEP hEPagree k ψ coeff D hψ hcoeff hMagree T
  let : IsIso c := hw.isIso
  obtain ⟨weyl, hweyl⟩ := exists_weylParameter_linearEquiv l l'
    r.isCompatible.levi r'.isCompatible.levi c π' hπ'
  have hparam (lam : ComplexCharacterParameter F P) : weyl lam = weylParameter l c π' lam :=
    LinearMap.congr_fun hweyl lam
  intro lam hlam hlamQ g
  have hagree (s : Fin n → ℂ) (hs : s ∈ O) :
      EP (e s) g = ∑ i, coeff i (e s) * EQ i (weyl (e s)) g := by
    obtain ⟨hreg, heq⟩ := hpatch s hs
    rw [heq g]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : r'.IsRegularParameter hA' hT' (R i) (weylParameter l c π' (e s)) :=
      fun α hα => lt_of_le_of_lt (hbound i) (hreg α hα)
    rw [hparam, hR i _ hi]
  have hlamQ' : weyl lam ∈ DQ := hparam lam ▸ hlamQ
  simpa only [hparam] using
    scalarMeromorphicSumIdentity (ComplexCharacterParameter F P) (ComplexCharacterParameter F Q)
      weyl (fun t => EP t g) DP D DQ k coeff (fun i mu => EQ i mu g) (hEP g) hcoeff
      (fun i => hEQ i g) n e O hO hne hagree lam hlam hlamQ'

end Langlands.Covering.CentralCover
