import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Global.AdelicRootHyperplaneReduction
import Langlands.Global.AdelicPositiveChamberProof

/-! # Root-hyperplane singularities from one continuation on the cover

The regular region depends on the parabolic root data. Agreement there determines the
meromorphic continuation at each point of the covering and transfers the root denominators
from one continuation to every continuation. -/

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

/-- Existence of one finite meromorphic expansion of the covering intertwining integral
whose pointwise values have root-hyperplane singularities, with local denominators uniform
in the point of the covering. -/
def CoverIntertwiningRootHyperplaneContinuationStatement : Prop :=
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
        (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) ∧
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
          intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam g =
            ∑ i, coeff i lam * ψ i g) ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ (S : Finset (characterLattice A)) (m : ℕ) (W : Set (Fin n → ℂ)),
            (S : Set (characterLattice A)) ⊆ r.unipotentRoots ∧ IsOpen W ∧ s₀ ∈ W ∧
            ∀ g : E, ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
              ∀ s ∈ W, e s ∈ D →
                h s = (∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m *
                  ∑ i, coeff i (e s) * ψ i g

/-- Existence of one pointwise meromorphic continuation of the covering Eisenstein series
with root-hyperplane singularities and local denominators uniform in the point of the covering. -/
def CoverEisensteinRootHyperplaneContinuationStatement : Prop :=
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
      ∃ (EP : ComplexCharacterParameter F P → E → ℂ)
        (DP : Set (ComplexCharacterParameter F P)),
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => EP lam g) DP) ∧
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
          EP lam = eisensteinSeries hK π σ φ lam) ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ (S : Finset (characterLattice A)) (m : ℕ) (W : Set (Fin n → ℂ)),
            (S : Set (characterLattice A)) ⊆ r.unipotentRoots ∧ IsOpen W ∧ s₀ ∈ W ∧
            ∀ g : E, ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
              ∀ s ∈ W, e s ∈ DP →
                h s = (∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m * EP (e s) g

/-- The two existence statements for continuations with root-hyperplane singularities. -/
def CoverRootHyperplaneContinuationStatement : Prop :=
  CoverIntertwiningRootHyperplaneContinuationStatement.{u, v} ∧
    CoverEisensteinRootHyperplaneContinuationStatement.{u, v}

/-- Root denominators of one covering intertwining continuation work for any expansion
agreeing with the integral on sufficiently regular parameters. -/
theorem coverIntertwiningRootHyperplane_of_continuation
    (hI : CoverIntertwiningRootHyperplaneContinuationStatement.{u, v}) :
    CoverIntertwiningRootHyperplaneStatement.{u, v} := by
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c
    hG hU hq hV hl' hiso hπ' hw E _ _ _ π σ jU jV hcover hσ hjU hjV
    K hK hK' N d rho hsmooth hcalc φ hKmax hrho hφ
    k ψ coeff D hmero hagree n e s₀
  obtain ⟨k', ψ', coeff', D', hmero', ⟨R', hR'⟩, hroot⟩ :=
    hI F G P M U Q M' V A p iU l a r hA hT q iV l' π' w c hG hU hq hV hl' hiso hπ' hw
      E π σ jU jV hcover hσ hjU hjV K hK hK' rho hsmooth hcalc φ hKmax hrho hφ
  obtain ⟨R, hR⟩ := hagree
  obtain ⟨lam₀, h₀⟩ := positiveChamberNonempty F G P M A p l a r hA hT hG
  obtain ⟨O, hOo, hOne, hOreg⟩ := exists_isOpen_isRegularParameter r hA hT h₀ (max R R') e
  obtain ⟨S, m, W, hS, hWo, hs₀, hW⟩ := hroot n e s₀
  refine ⟨S, m, W, hS, hWo, hs₀, fun g => ?_⟩
  obtain ⟨h, hh, hph⟩ := hW g
  have hp : Continuous
      (fun s : Fin n → ℂ => (∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m) := by
    refine (continuous_finsetProd S fun β _ => ?_).pow m
    have hc : Continuous ((r.rootFunctional hA hT β).comp e.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    have := hc.sub (continuous_const (y := r.rootFunctional hA hT β (e s₀)))
    convert this using 2 with s
    simp [map_sub]
  exact exists_eq_mul_of_eqOn_isOpen
    (isMeromorphicOn_sum_mul_or_eq_zero (fun i => (hmero i).2 n e) (fun i => ψ i g))
    (isMeromorphicOn_sum_mul_or_eq_zero (fun i => (hmero' i).2 n e) (fun i => ψ' i g))
    hOo hOne (fun s hs => by
      have h1 := hR (e s) ((hOreg s hs).mono r hA hT (le_max_left R R')) g
      have h2 := hR' (e s) ((hOreg s hs).mono r hA hT (le_max_right R R')) g
      simp only [Function.comp_apply]
      rw [← h1, ← h2])
    hWo hp hh (fun s hs hs' => hph s hs hs')

/-- Root denominators of one covering Eisenstein continuation work for any pointwise
meromorphic continuation of the same series. -/
theorem coverEisensteinRootHyperplane_of_continuation
    (hE : CoverEisensteinRootHyperplaneContinuationStatement.{u, v}) :
    CoverEisensteinRootHyperplaneStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU
    E _ _ _ π σ jU hcover hσ hjU K hK N d rho hsmooth hcalc φ hKmax hrho hφ EP DP hmero hagree n e s₀
  obtain ⟨EP', DP', hmero', ⟨R', hR'⟩, hroot⟩ :=
    hE F G P M U A p iU l a r hA hT hG hU
      E π σ jU hcover hσ hjU K hK rho hsmooth hcalc φ hKmax hrho hφ
  obtain ⟨R, hR⟩ := hagree
  obtain ⟨lam₀, h₀⟩ := positiveChamberNonempty F G P M A p l a r hA hT hG
  have := hG.smooth
  obtain ⟨O, hOo, hOne, hOreg⟩ := exists_isOpen_isRegularParameter r hA hT h₀ (max R R') e
  obtain ⟨S, m, W, hS, hWo, hs₀, hW⟩ := hroot n e s₀
  refine ⟨S, m, W, hS, hWo, hs₀, fun g => ?_⟩
  obtain ⟨h, hh, hph⟩ := hW g
  have hp : Continuous
      (fun s : Fin n → ℂ => (∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m) := by
    refine (continuous_finsetProd S fun β _ => ?_).pow m
    have hc : Continuous ((r.rootFunctional hA hT β).comp e.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    have := hc.sub (continuous_const (y := r.rootFunctional hA hT β (e s₀)))
    convert this using 2 with s
    simp [map_sub]
  exact exists_eq_mul_of_eqOn_isOpen (f₁ := fun s => EP (e s) g) (f₂ := fun s => EP' (e s) g)
    (Or.inl ((hmero g).2 n e)) (Or.inl ((hmero' g).2 n e))
    hOo hOne (fun s hs => by
      have h1 := hR (e s) ((hOreg s hs).mono r hA hT (le_max_left R R'))
      have h2 := hR' (e s) ((hOreg s hs).mono r hA hT (le_max_right R R'))
      rw [h1, h2])
    hWo hp hh (fun s hs hs' => hph s hs hs')

/-- The covering case of Theorem 2.3 (6) follows from the existence of continuations
with the prescribed root denominators. -/
theorem coverRootHyperplaneReduction (hcont : CoverRootHyperplaneContinuationStatement.{u, v}) :
    CoverRootHyperplaneSingularitiesStatement.{u, v} :=
  ⟨coverIntertwiningRootHyperplane_of_continuation hcont.1,
    coverEisensteinRootHyperplane_of_continuation hcont.2⟩

end Langlands.Covering.CentralCover
