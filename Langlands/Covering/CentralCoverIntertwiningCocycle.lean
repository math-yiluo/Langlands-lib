import Langlands.Covering.CentralCoverEisensteinGenericInjectivity
import Langlands.Covering.CentralCoverEisensteinPointwiseContinuation
import Langlands.Covering.CentralCoverEisensteinRegularComparison
import Langlands.Covering.CentralCoverIntertwiningMeromorphicContinuation
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Global.AdelicWeylSetAssociation
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

/-- The continued covering intertwining operators satisfy the cocycle identity for
composable rational Weyl conjugations. Each of the operators is represented by a
finite meromorphic expansion agreeing with its integral on a regular region. -/
def CoverIntertwiningCocycleStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V Q'' M'' V'' : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    [IsAffine Q''.X.left] [IsAffine V''.X.left]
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
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp) (proj' : Q ⟶ M')
    (q'' : Q'' ⟶ G) [IsClosedImmersion q''.hom.hom.left] (iV'' : V'' ⟶ Q'')
    (l'' : M'' ⟶ Q'') [IsClosedImmersion (iV'' ≫ q'').hom.hom.left] (proj'' : Q'' ⟶ M'')
    (w w' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M) (c' : M'' ⟶ M'),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsParabolicSubgroup q'' → LeviSubgroup.IsGeometricUnipotentRadical iV'' →
    IsRationalLeviSubgroup l'' → IsIso (subgroupMultiplication l'' iV'') →
    l' ≫ proj' = 𝟙 M' → l'' ≫ proj'' = 𝟙 M'' →
    IsWeylConjugation p l q l' w c → IsWeylConjugation q l' q'' l'' w' c' →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
      (jV'' : parabolicUnipotentImage F q'' iV'' →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
      IsUnipotentLift π σ _ jV → IsUnipotentLift π σ _ jV'' →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) (hK'' : IsIwasawaCompact q'' K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∀ (k : ℕ) (ψ : Fin k → E → ℂ)
        (coeff : Fin k → ComplexCharacterParameter F P → ℂ)
        (D : Set (ComplexCharacterParameter F P)),
        (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV l' jV)
          (K.comap (ofInfinite F G).toMonoidHom) rho (ψ i)) →
        (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
          intertwiningOperator hK hK' π σ iU l iV jV c proj' w φ lam g =
            ∑ i, coeff i lam * ψ i g) →
      ∀ (k' : ℕ) (χ : Fin k' → E → ℂ)
        (coeff' : Fin k → Fin k' → ComplexCharacterParameter F Q → ℂ)
        (D' : Set (ComplexCharacterParameter F Q)),
        (∀ i j, IsMeromorphicInCoordinatesOn (coeff' i j) D') →
        (∀ i, ∃ R : ℝ, ∀ mu, r'.IsRegularParameter hA' hT' R mu → ∀ g,
          intertwiningOperator hK' hK'' π σ iV l' iV'' jV'' c' proj'' w' (ψ i) mu g =
            ∑ j, coeff' i j mu * χ j g) →
      ∀ (k'' : ℕ) (χ'' : Fin k'' → E → ℂ)
        (coeff'' : Fin k'' → ComplexCharacterParameter F P → ℂ)
        (D'' : Set (ComplexCharacterParameter F P)),
        (∀ j, IsMeromorphicInCoordinatesOn (coeff'' j) D'') →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
          intertwiningOperator hK hK'' π σ iU l iV'' jV'' (c' ≫ c) proj'' (w' * w) φ lam g =
            ∑ j, coeff'' j lam * χ'' j g) →
      ∀ lam ∈ D ∩ D'', weylParameter l c proj' lam ∈ D' → ∀ g : E,
        ∑ j, coeff'' j lam * χ'' j g =
          ∑ i, coeff i lam * ∑ j, coeff' i j (weylParameter l c proj' lam) * χ j g

private theorem meromorphicFiniteEvaluation {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] {k : ℕ} {a : Fin k → X → ℂ} {D : Set X}
    (ha : ∀ i, IsMeromorphicInCoordinatesOn (a i) D) (b : Fin k → ℂ) :
    IsMeromorphicInCoordinatesOn (fun x => ∑ i, a i x * b i) (⋂ _ : Fin k, D) := by
  have hD := isOpenDenseInCoordinates_iInter (fun i => (ha i).isOpenDenseInCoordinates)
  exact isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun i _ =>
    ((ha i).mul_const' (ha i).isOpenDenseInCoordinates (b i)).mono' hD (iInter_subset _ i)

set_option maxHeartbeats 8500000 in
/-- Compare the Eisenstein series of the terminal sections using two applications
of the functional equation and one application for the composite. Generic
injectivity detects their inducing relation, which continues meromorphically. -/
theorem coverIntertwiningCocycle : CoverIntertwiningCocycleStatement.{u, v} := by
  intro F _ _ G P M U Q M' V Q'' M'' V'' A A' _ _ _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT
    q _ iV l' _ a' r' _ _ _ hA' hT' proj' q'' _ iV'' l'' _ proj'' w w' c c'
    hG hU hV hQ'' hV'' hl'' hmul'' hproj' hproj'' hw hw' E _ _ _ π σ jU jV jV''
    hπ hσ hjU hjV hjV'' K hK hK' hK'' N d rho hsmooth hcalc φ hKmax hN hrho
    hφ k ψ coeff D hψ hcoeff hMw k' χ coeff' D' hcoeff' hMw' k'' χ'' coeff'' D''
    hcoeff'' hMww lam₀ hlam₀ hWlam₀ g₀
  classical
  have : IsIso c := hw.isIso
  have : IsIso c' := hw'.isIso
  have hw'' := hw.comp hw'
  have hl := r.isCompatible.levi
  have hl' := r'.isCompatible.levi
  obtain ⟨We, hWe⟩ := exists_weylParameter_linearEquiv l l' hl hl' c proj' hproj'
  obtain ⟨We'', hWe''⟩ := exists_weylParameter_linearEquiv l l'' hl hl'' (c' ≫ c) proj'' hproj''
  have hWapp : ∀ x, We x = weylParameter l c proj' x := fun x => LinearMap.congr_fun hWe x
  have hW''app : ∀ x, We'' x = weylParameter l (c' ≫ c) proj'' x :=
    fun x => LinearMap.congr_fun hWe'' x
  have hcomp (x : ComplexCharacterParameter F P) :
      weylParameter l' c' proj'' (weylParameter l c proj' x) = weylParameter l (c' ≫ c) proj'' x :=
    LinearMap.congr_fun (weylParameter_comp l c proj' l' c' proj'' hproj') x
  obtain ⟨a'', ha''⟩ : ∃ a'' : A'.toGrp ⟶ M'', IsSplitComponent a'' :=
    ⟨_, r'.isCompatible.splitComponent.comp_iso (asIso c').symm⟩
  obtain ⟨r''⟩ := parabolicRootPresentationExistence F G hG Q'' M'' A' q'' l'' a'' hQ'' hl'' ha''
  have : Mono r''.data.i.hom.hom.left := r''.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Fintype (relativeWeylGroup r''.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup r''.data.i r''.isCompatible.maximalSplit)
  have : Mono (CommGroupScheme.groupHom r''.data.f).hom.hom.left := by
    have := r''.isCompatible.splitComponent.1.isSplitSubtorus.mono
    have := r''.isCompatible.levi.isClosedSubgroup.mono
    have := r''.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a'' ≫ l'' ≫ q'').hom.hom.left := by
      change Mono (a''.hom.hom.left ≫ l''.hom.hom.left ≫ q''.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) r''.isCompatible.factor_comp)
  have hT'' : IsSplitTorus r''.data.T.toGrp := r''.isCompatible.maximalSplit.isSplitSubtorus.1
  obtain ⟨EP, DP, hDP, hEP, hRP⟩ := coverEisensteinPointwiseContinuation r hA hT hK
    π σ jU rho hN hrho hsmooth hcalc hG hU hπ hσ hjU hKmax (fun _ : Unit => φ) (fun _ => hφ)
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hEP () 1).1
  let : FiniteDimensional ℂ (ComplexCharacterParameter F Q) :=
    FiniteDimensional.of_injective We.symm.toLinearMap We.symm.injective
  obtain ⟨EQ, DQ, hDQ, hEQ, hRQ⟩ := coverEisensteinPointwiseContinuation r' hA' hT' hK'
    π σ jV rho hN hrho hsmooth hcalc hG hV hπ hσ hjV hKmax ψ hψ
  obtain ⟨k₁, ψ₁, c₁, D₁, hψ₁, hc₁, R₁, hR₁⟩ :=
    coverIntertwiningMeromorphicContinuation F G P M U Q'' M'' V'' A p iU l a r hA hT q''
      iV'' l'' proj'' (w' * w) (c' ≫ c) hG hU hQ'' hV'' hl'' hmul'' hproj'' hw''
      E π σ jU jV'' hπ hσ hjU hjV'' K hK hK'' rho hsmooth hcalc φ hKmax hrho hφ
  choose k₂ ψ₂ c₂ D₂ hψ₂ hc₂ hR₂ using fun i : Fin k =>
    coverIntertwiningMeromorphicContinuation F G Q M' V Q'' M'' V'' A' q iV l' a' r' hA' hT'
      q'' iV'' l'' proj'' w' c' hG hV hQ'' hV'' hl'' hmul'' hproj'' hw'
      E π σ jV jV'' hπ hσ hjV hjV'' K hK' hK'' rho hsmooth hcalc (ψ i) hKmax hrho (hψ i)
  let Terminal := Fin k₁ ⊕ Σ i : Fin k, Fin (k₂ i)
  let forms : Terminal → E → ℂ := Sum.elim ψ₁ (fun x => ψ₂ x.1 x.2)
  have hforms : ∀ x, IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ iV'' l'' jV'') (K.comap (ofInfinite F G).toMonoidHom) rho (forms x) := by
    rintro (b | ⟨i, b⟩)
    exacts [hψ₁ b, hψ₂ i b]
  obtain ⟨EC, DC, hDC, hEC, hRC⟩ := coverEisensteinPointwiseContinuation r'' hA' hT'' hK''
    π σ jV'' rho hN hrho hsmooth hcalc hG hV'' hπ hσ hjV'' hKmax forms hforms
  let Dmain := ⋂ _ : Fin k, D
  let Dcomp := ⋂ _ : Fin k₁, D₁
  let Dstage (i : Fin k) := ⋂ _ : Fin (k₂ i), D₂ i
  have hDmain : IsOpenDenseInCoordinates Dmain :=
    isOpenDenseInCoordinates_iInter fun i => (hcoeff i).isOpenDenseInCoordinates
  have hDcomp : IsOpenDenseInCoordinates Dcomp :=
    isOpenDenseInCoordinates_iInter fun i => (hc₁ i).isOpenDenseInCoordinates
  have hDstage (i : Fin k) : IsOpenDenseInCoordinates (Dstage i) :=
    isOpenDenseInCoordinates_iInter fun j => (hc₂ i j).isOpenDenseInCoordinates
  have hFEcomp := coverEisensteinFunctionalEquation F G P M U Q'' M'' V'' A A' p iU l a r hA hT
    q'' iV'' l'' a'' r'' hA' hT'' proj'' (w' * w) (c' ≫ c) hG hU hV'' hproj'' hw''
    E π σ jU jV'' hπ hσ hjU hjV'' K hK hK'' rho hsmooth hcalc φ hKmax hrho hφ
    (EP ()) DP (hEP ()) (hRP ()) k₁ ψ₁ c₁ Dcomp hψ₁ (fun j => (hc₁ j).mono' hDcomp (iInter_subset _ j))
    ⟨R₁, hR₁⟩ (fun j => EC (Sum.inl j)) DC (fun j => hEC (Sum.inl j)) (fun j => hRC (Sum.inl j))
  have hFEmain := coverEisensteinFunctionalEquation F G P M U Q M' V A A' p iU l a r hA hT
    q iV l' a' r' hA' hT' proj' w c hG hU hV hproj' hw
    E π σ jU jV hπ hσ hjU hjV K hK hK' rho hsmooth hcalc φ hKmax hrho hφ
    (EP ()) DP (hEP ()) (hRP ()) k ψ coeff Dmain hψ (fun i => (hcoeff i).mono' hDmain (iInter_subset _ i))
    hMw EQ DQ hEQ hRQ
  have hFEstage (i : Fin k) := coverEisensteinFunctionalEquation F G Q M' V Q'' M'' V'' A' A' q iV
    l' a' r' hA' hT' q'' iV'' l'' a'' r'' hA' hT'' proj'' w' c' hG hV hV'' hproj'' hw'
    E π σ jV jV'' hπ hσ hjV hjV'' K hK' hK'' rho hsmooth hcalc (ψ i) hKmax hrho (hψ i)
    (EQ i) DQ (hEQ i) (hRQ i) (k₂ i) (ψ₂ i) (c₂ i) (Dstage i) (hψ₂ i)
    (fun j => (hc₂ i j).mono' (hDstage i) (iInter_subset _ j)) (hR₂ i)
    (fun j => EC (Sum.inr ⟨i, j⟩)) DC (fun j => hEC (Sum.inr ⟨i, j⟩)) (fun j => hRC (Sum.inr ⟨i, j⟩))
  let Θ := ((DP ∩ Dcomp) ∩ Dmain) ∩ We ⁻¹' (DQ ∩ ⋂ i, Dstage i) ∩ We'' ⁻¹' DC
  have hΘ : IsOpenDenseInCoordinates Θ :=
    (((hDP.inter hDcomp).inter hDmain).inter
      ((hDQ.inter (isOpenDenseInCoordinates_iInter hDstage)).preimage_linearEquiv We)).inter
      (hDC.preimage_linearEquiv We'')
  obtain ⟨rank, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  obtain ⟨O, hO, hOd, hInj⟩ := coverEisensteinGenericInjectivity r'' hA' hT'' hK''
    π σ jV'' rho hsmooth hcalc hG hV'' hπ hσ hjV'' forms hforms EC DC hEC hRC _ (e.trans We'')
  have hcore (s) (hsO : s ∈ O) (hsΘ : e s ∈ Θ) (g : E) :
      ∑ b, c₁ b (e s) * ψ₁ b g =
        ∑ i, coeff i (e s) * ∑ b, c₂ i b (We (e s)) * ψ₂ i b g := by
    let lam := e s
    obtain ⟨⟨⟨⟨hP, hC⟩, hM⟩, hQ⟩, hTarget⟩ := hsΘ
    have hQ' : weylParameter l c proj' lam ∈ DQ ∩ ⋂ i, Dstage i := by
      rw [← hWapp]
      exact hQ
    have hTarget' : weylParameter l (c' ≫ c) proj'' lam ∈ DC := by
      rw [← hW''app]
      exact hTarget
    have h1 (g) : EP () lam g = ∑ b, c₁ b lam * EC (Sum.inl b) (We'' lam) g := by
      rw [hW''app]
      exact hFEcomp lam ⟨hP, hC⟩ hTarget' g
    have h2 (g) : EP () lam g = ∑ i, coeff i lam * EQ i (We lam) g := by
      rw [hWapp]
      exact hFEmain lam ⟨hP, hM⟩ hQ'.1 g
    have h3 (i : Fin k) (g) :
        EQ i (We lam) g = ∑ b, c₂ i b (We lam) * EC (Sum.inr ⟨i, b⟩) (We'' lam) g := by
      rw [hWapp, hW''app, ← hcomp]
      exact hFEstage i _ ⟨hQ'.1, mem_iInter.mp hQ'.2 i⟩ (by rw [hcomp]; exact hTarget') g
    let weight : Terminal → ℂ := Sum.elim (fun b => c₁ b lam)
      (fun x => -(coeff x.1 lam * c₂ x.1 x.2 (We lam)))
    have sum_weight (f : Terminal → ℂ) :
        ∑ x, weight x * f x = (∑ b, c₁ b lam * f (Sum.inl b)) -
          ∑ i, coeff i lam * ∑ b, c₂ i b (We lam) * f (Sum.inr ⟨i, b⟩) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [weight, Sum.elim_inr, neg_mul, mul_assoc]
    have hrel (g : E) : ∑ x, weight x * EC x (We'' lam) g = 0 := by
      rw [sum_weight, ← h1 g, h2 g]
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h3 i g]
    have hz := hInj s hsO hTarget weight hrel g
    rw [sum_weight] at hz
    exact sub_eq_zero.mp hz
  let Dleft := ⋂ _ : Fin k'', D''
  let Dright := ⋂ _ : Fin k', D'
  have hLeft := meromorphicFiniteEvaluation hcoeff'' (fun j => χ'' j g₀)
  have hRight (i : Fin k) := meromorphicFiniteEvaluation (hcoeff' i) (fun j => χ j g₀)
  have hMatchLeft : EqOn (fun lam => ∑ j, coeff'' j lam * χ'' j g₀)
      (fun lam => ∑ b, c₁ b lam * ψ₁ b g₀) (Dleft ∩ Dcomp) := by
    obtain ⟨R'', hR''⟩ := hMww
    let R := max R'' R₁
    refine hLeft.eqOn_of_eqOn_open (meromorphicFiniteEvaluation hc₁ (fun b => ψ₁ b g₀)) e
      (r.isOpen_regularParameter_inCoordinates hA hT R e)
      (r.nonempty_regularParameter_inCoordinates hA hT R e) ?_
    intro s hs
    exact (hR'' _ (fun α hα => (le_max_left R'' R₁).trans_lt (hs.1 α hα)) g₀).symm.trans
      (hR₁ _ (fun α hα => (le_max_right R'' R₁).trans_lt (hs.1 α hα)) g₀)
  have hMatchRight (i : Fin k) : EqOn (fun mu => ∑ j, coeff' i j mu * χ j g₀)
      (fun mu => ∑ b, c₂ i b mu * ψ₂ i b g₀) (Dright ∩ Dstage i) := by
    obtain ⟨R', hR'⟩ := hMw' i
    obtain ⟨Rt, hRt⟩ := hR₂ i
    let R := max R' Rt
    let eq := e.trans We
    refine (hRight i).eqOn_of_eqOn_open (meromorphicFiniteEvaluation (hc₂ i) (fun b => ψ₂ i b g₀)) eq
      (r'.isOpen_regularParameter_inCoordinates hA' hT' R eq)
      (r'.nonempty_regularParameter_inCoordinates hA' hT' R eq) ?_
    intro s hs
    exact (hR' _ (fun α hα => (le_max_left R' Rt).trans_lt (hs.1 α hα)) g₀).symm.trans
      (hRt _ (fun α hα => (le_max_right R' Rt).trans_lt (hs.1 α hα)) g₀)
  let Dr := ⋂ _ : Fin k, D ∩ We ⁻¹' Dright
  have hr (i : Fin k) : IsMeromorphicInCoordinatesOn
      (fun lam => coeff i lam * ∑ j, coeff' i j (We lam) * χ j g₀) (D ∩ We ⁻¹' Dright) :=
    (hcoeff i).mul ((hRight i).comp_linearEquiv We)
  have hDr : IsOpenDenseInCoordinates Dr :=
    isOpenDenseInCoordinates_iInter fun i => (hr i).isOpenDenseInCoordinates
  have hSumRight : IsMeromorphicInCoordinatesOn
      (fun lam => ∑ i, coeff i lam * ∑ j, coeff' i j (We lam) * χ j g₀) Dr :=
    isMeromorphicInCoordinatesOn_sum' Finset.univ hDr fun i _ =>
      (hr i).mono' hDr (iInter_subset _ i)
  have hEq := hLeft.eqOn_of_eqOn_open hSumRight e (hO.inter (hΘ _ e).1)
    (hOd.inter_of_isOpen_left (hΘ _ e).2 hO).nonempty (by
      rintro s ⟨⟨hsO, hsΘ⟩, hsLeft, hsRight⟩
      have h := hcore s hsO hsΘ g₀
      refine (hMatchLeft ⟨hsLeft, hsΘ.1.1.1.2⟩).trans (h.trans ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (fun z => coeff i (e s) * z)
        (hMatchRight i ⟨(mem_iInter.mp hsRight i).2, mem_iInter.mp hsΘ.1.2.2 i⟩).symm)
  have h₀ : lam₀ ∈ Dleft ∩ Dr := ⟨mem_iInter.mpr fun _ => hlam₀.2, mem_iInter.mpr fun _ =>
    ⟨hlam₀.1, by rw [mem_preimage, hWapp]; exact mem_iInter.mpr fun _ => hWlam₀⟩⟩
  simpa only [hWapp] using hEq h₀

end Langlands.Covering.CentralCover
