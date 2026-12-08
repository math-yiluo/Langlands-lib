import Langlands.Global.AdelicIntertwiningRootHyperplaneContinuationProof
import Langlands.Global.AdelicIntertwiningRegularHolomorphy
import Langlands.Analysis.Meromorphic.RootHyperplaneLineRestriction
import Langlands.Analysis.Meromorphic.TwistedIntegralContinuation

/-! # Meromorphic continuation of adelic intertwining evaluations along a spectral line -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
open Langlands.Analysis.Meromorphic

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [IsClosedImmersion p.hom.hom.left] in
/-- A spectral line is transverse to the root hyperplanes and eventually regular to
the right if it has nonzero root slopes and enters every regular region on a right
half-plane. -/
def IsTransverseRegularParameterLine (v : ComplexCharacterParameter F P) : Prop :=
  (∀ β ∈ r.unipotentRoots, r.rootFunctional hA hT β v ≠ 0) ∧
    ∀ R : ℝ, ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → r.IsRegularParameter hA hT R (z • v)

set_option maxHeartbeats 800000 in
/-- The value of an adelic intertwining operator at any adelic point admits
meromorphic continuation in the parameter on a transverse, eventually regular line. -/
theorem exists_meromorphic_intertwiningOperator_on_line
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left]
    (iV : V ⟶ Q) (l' : M' ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hl' : IsRationalLeviSubgroup l') (hmul : IsIso (subgroupMultiplication l' iV))
    (hπ : l' ≫ π' = 𝟙 M') (hw : IsWeylConjugation p l q l' w c)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hs)
    (φ : AdelicGroupPoints F G → ℂ) (hKmax : IsMaximalCompactSubgroup F G K)
    (hrho : IsClosedSubgroup rho)
    (hφ : IsAutomorphicFunctionOn F G hs hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    (v : ComplexCharacterParameter F P) (hv : IsTransverseRegularParameterLine r hA hT v) :
    ∃ σ : ℝ, ∀ g : AdelicGroupPoints F G, ∃ Mline : ℂ → ℂ, Meromorphic Mline ∧
      ∀ z : ℂ, σ < z.re →
        Mline z = hK.intertwiningOperator hK' iU l iV c π' w φ (z • v) g := by
  obtain ⟨k, ψ, coeff, D, hcoeff, ⟨R₀, hR₀⟩, hpole⟩ :=
    intertwiningRootHyperplaneContinuation F G P M U Q M' V A p iU l a r hA hT
      q iV l' π' w c hG hU hQ hV hl' hmul hπ hw K hK hK' rho hs hcalc φ hKmax hrho hφ
  obtain ⟨R₁, hR₁⟩ := intertwiningRegularHolomorphy F G P M U Q M' V A p iU l a r hA hT
    q iV l' π' w c hG hU hQ hV hl' hmul hw K hK hK' rho hs hcalc φ hKmax hrho hφ
  let R := max R₀ R₁
  let O : Set (ComplexCharacterParameter F P) := {lam | r.IsRegularParameter hA hT R lam}
  obtain ⟨σ, hσ⟩ := hv.2 R
  refine ⟨σ, fun g => ?_⟩
  let f (lam : ComplexCharacterParameter F P) := ∑ i, coeff i lam * ψ i g
  let I (lam : ComplexCharacterParameter F P) := hK.intertwiningOperator hK' iU l iV c π' w φ lam g
  have hEq : EqOn f I O := fun lam hlam =>
    (hR₀ lam (fun β hβ => (le_max_left R₀ R₁).trans_lt (hlam β hβ)) g).symm
  classical
  rcases isEmpty_or_nonempty (Fin k) with hempty | hnonempty
  · have : IsEmpty (Fin k) := hempty
    refine ⟨fun _ => 0, fun z => analyticAt_const.meromorphicAt, fun z hz => ?_⟩
    change (0 : ℂ) = I (z • v)
    rw [← hEq (hσ z hz)]
    simp [f]
  let i := Classical.choice hnonempty
  have hdim : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hcoeff i).1
  have hD (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) :
      IsOpen (e ⁻¹' D) ∧ Dense (e ⁻¹' D) :=
    ⟨((hcoeff i).2 n e).1, ((hcoeff i).2 n e).2.1⟩
  have hf : IsMeromorphicInCoordinatesOn f D := by
    have hterm (j : Fin k) : IsMeromorphicInCoordinatesOn (fun lam => coeff j lam * ψ j g) D := by
      have hj := (hcoeff j).mul (isMeromorphicInCoordinatesOn_const (ψ j g))
      rw [inter_univ] at hj
      exact hj
    have hsum := IsMeromorphicInCoordinatesOn.sum Finset.univ hD (fun j _ => hterm j)
    have he : (∑ j : Fin k, fun lam => coeff j lam * ψ j g) = f := by
      funext lam
      simp [f, Finset.sum_apply]
    rwa [he] at hsum
  have hp : HasRootHyperplanePoles (r.rootFunctional hA hT) r.unipotentRoots f D := by
    intro n e s₀
    obtain ⟨S, m, W, hS, hW, hsW, hq⟩ := hpole n e s₀
    obtain ⟨H, hH, hEH⟩ := hq g
    exact ⟨S, m, W, hS, hW, hsW, H, hH, hEH⟩
  have hO (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) :
      IsOpen (e ⁻¹' O) := isOpen_setOf_isRegularParameter r hA hT hG R e
  have hfd (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) :
      DifferentiableOn ℂ (f ∘ e) (e ⁻¹' O) := by
    have hsub : e ⁻¹' O ⊆ {z | r.IsRegularParameter hA hT R₁ (e z)} := by
      intro z hz
      change r.IsRegularParameter hA hT R (e z) at hz
      exact fun β hβ => (le_max_right R₀ R₁).trans_lt (hz β hβ)
    exact ((hR₁ n e g).mono hsub).congr (fun z hz => hEq hz)
  have hf' : IsMeromorphicInCoordinatesOn f (D ∪ O) :=
    hf.union_of_differentiableOn hO hfd (fun _ _ => rfl)
  have hp' : HasRootHyperplanePoles (r.rootFunctional hA hT) r.unipotentRoots f (D ∪ O) :=
    hp.of_eqOn_of_isMeromorphicInCoordinatesOn subset_union_left (fun n e => (hD n e).2)
      hf' (fun _ _ => rfl)
  obtain ⟨Mline, hM, hMEq⟩ := exists_meromorphic_smul_line_of_hasRootHyperplanePoles hf' hp' v hv.1
  exact ⟨Mline, hM, fun z hz => (hMEq z (Or.inr (hσ z hz))).trans (hEq (hσ z hz))⟩

end Langlands.Global
