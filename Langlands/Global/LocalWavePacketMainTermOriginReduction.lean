import Langlands.Global.LocalWavePacketMainTermOriginStatement
import Langlands.Global.AdelicIntertwiningImaginaryIsometryReduction
import Langlands.Global.AdelicIntertwiningAdjunctionReduction
import Langlands.Global.AdelicIntertwiningConvergentAdjunctionProof
import Langlands.Global.AdelicIntertwiningReflectedRegionProof
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement
import Langlands.Global.AdelicEisensteinFamilyWeylRepresentative
import Langlands.Global.AdelicWavePacketStandardChamber
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion

/-! # The value at the origin of the `(G, M)`-family of Lapid's main terms, from the expansions

Lapid 2011, §8, p.328, after Arthur 1982, §§1–2: the second clause of
`WavePacketMainTermFamilyStatement` (the proposition `WavePacketMainTermOriginStatement`) follows
from the finite expansion of `M(w, λ)φ` in square-integrable forms
(`IntertwiningSquareIntegrableExpansionStatement`) together with the adjunction of the continued
intertwining operators, which is proved in the Library
(`intertwiningContinuedAdjunction_of_inputs`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Set Filter
open scoped CategoryTheory.MonObj TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

namespace MainTermOrigin

/-! ## Meromorphic functions in coordinates -/

section Meromorphic

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- Two functions meromorphic in coordinates that agree at every point of a predicate `Q`
holding on a nonempty open set of some chart agree on their common domain of holomorphy. -/
theorem eqOn_of_region {f g : X → ℂ} {S T : Set X} (hf : IsMeromorphicInCoordinatesOn f S)
    (hg : IsMeromorphicInCoordinatesOn g T) {Q : X → Prop}
    (hQ : ∃ (m : ℕ) (e₀ : (Fin m → ℂ) ≃ₗ[ℂ] X) (O : Set (Fin m → ℂ)), IsOpen O ∧ O.Nonempty ∧
      ∀ z ∈ O, Q (e₀ z))
    (h : ∀ lam, Q lam → f lam = g lam) : EqOn f g (S ∩ T) := by
  obtain ⟨m, e₀, O, hO, hOne, hOQ⟩ := hQ
  exact hf.eqOn_of_eqOn_open hg e₀ hO hOne fun z hz => h _ (hOQ z hz.1)

/-- A combination `λ ↦ ∑ i, f i λ * c i` with constant coefficients `c i` of functions with
domain `D` is meromorphic with domain `⋂ _ : Fin m, D`. -/
theorem isMeromorphicInCoordinatesOn_sum_mul_const [FiniteDimensional ℂ X] {m : ℕ} {D : Set X}
    {f : Fin m → X → ℂ} (hf : ∀ i, IsMeromorphicInCoordinatesOn (f i) D) (c : Fin m → ℂ) :
    IsMeromorphicInCoordinatesOn (fun lam => ∑ i, f i lam * c i) (⋂ _ : Fin m, D) := by
  obtain ⟨hod, hf'⟩ := isMeromorphicInCoordinatesOn_iInter_fin hf
  exact isMeromorphicInCoordinatesOn_sum' Finset.univ hod fun i _ => (hf' i).mul_const' hod (c i)

/-- A sum `λ ↦ ∑ i, b i λ * c i λ` of products of entire functions `b i` and functions `c i`
with domain `D`, open and dense in coordinates, is meromorphic with domain `D`. -/
theorem isMeromorphicInCoordinatesOn_sum_mul [FiniteDimensional ℂ X] {m : ℕ} {D : Set X}
    (hD : IsOpenDenseInCoordinates D) {b c : Fin m → X → ℂ}
    (hb : ∀ i, IsMeromorphicInCoordinatesOn (b i) univ)
    (hc : ∀ i, IsMeromorphicInCoordinatesOn (c i) D) :
    IsMeromorphicInCoordinatesOn (fun lam => ∑ i, b i lam * c i lam) D :=
  isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun i _ =>
    ((hb i).mul (hc i)).congr_mono hD (fun _ hy => ⟨mem_univ _, hy⟩) fun _ _ => rfl

/-- The coefficients of the concatenation of finitely many expansions, with domains `E l`, are
meromorphic with the common domain `⋂ l, ⋂ _ : Fin (kk l), E l`, which is open and dense in
coordinates. -/
theorem isMeromorphicInCoordinatesOn_combinedCoeff [FiniteDimensional ℂ X] {q : ℕ}
    {kk : Fin q → ℕ} {E : Fin q → Set X} {c : ∀ l, Fin (kk l) → X → ℂ}
    (hc : ∀ l t, IsMeromorphicInCoordinatesOn (c l t) (E l)) :
    IsOpenDenseInCoordinates (⋂ l, ⋂ _ : Fin (kk l), E l) ∧
      ∀ l y, IsMeromorphicInCoordinatesOn (combinedCoeff kk c l y)
        (⋂ l, ⋂ _ : Fin (kk l), E l) := by
  classical
  have hod : IsOpenDenseInCoordinates (⋂ l, ⋂ _ : Fin (kk l), E l) :=
    isOpenDenseInCoordinates_iInter fun l => (isMeromorphicInCoordinatesOn_iInter_fin (hc l)).1
  refine ⟨hod, fun l y => ?_⟩
  by_cases hcy : (finSigmaFinEquiv.symm y).1 = l
  · have h := ((isMeromorphicInCoordinatesOn_iInter_fin
      (hc (finSigmaFinEquiv.symm y).1)).2 (finSigmaFinEquiv.symm y).2).congr_mono hod
      (iInter_subset (fun l => ⋂ _ : Fin (kk l), E l) _) (fun _ _ => rfl)
    convert h using 1
    funext z
    simp [combinedCoeff, hcy]
  · convert isMeromorphicInCoordinatesOn_zero hod using 1
    funext z
    simp [combinedCoeff, hcy]

end Meromorphic

/-- Each of finitely many real numbers is at most the sum of their absolute values. -/
theorem le_sum_abs {q : ℕ} (R : Fin q → ℝ) (i : Fin q) : R i ≤ ∑ j, |R j| :=
  (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) (Finset.mem_univ i))

/-! ## Finite linear combinations in `(·,·)_P` -/

section Sesquilinear

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

private theorem mul_sum_mul_conj_sum {a b : ℕ} (C : ℂ) (x u : Fin a → ℂ) (y v : Fin b → ℂ) :
    C * (∑ i, x i * u i) * (starRingEnd ℂ) (∑ j, y j * v j) =
      ∑ i, ∑ j, x i * (starRingEnd ℂ) (y j) * (C * u i * (starRingEnd ℂ) (v j)) := by
  have h1 : C * (∑ i, x i * u i) = ∑ i, C * (x i * u i) := Finset.mul_sum _ _ _
  rw [h1, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

omit [LocallyOfFiniteType G.X.hom] in
/-- The integrand of `(·,·)_P` for finite combinations is integrable when the integrands of the
pairs of summands are. -/
theorem integrable_inducedInnerProductIntegrand_sum_sum (K : Subgroup (AdelicGroupPoints F G))
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G))) (p : P ⟶ G) (l : M ⟶ P)
    (μM : Measure (AdelicGroupPoints F M)) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ) {a b : ℕ}
    (f : Fin a → AdelicGroupPoints F G → ℂ) (h : Fin b → AdelicGroupPoints F G → ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ)
    (hint : ∀ i j, Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β (f i) (h j))
      ((compactHaarProbability F G K hKc).prod
        (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
          (isDiscrete_rationalSubgroup F M) μM))) :
    Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β
        (fun g => ∑ i, x i * f i g) (fun g => ∑ j, y j * h j g))
      ((compactHaarProbability F G K hKc).prod
        (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
          (isDiscrete_rationalSubgroup F M) μM)) := by
  have hpt : ∀ z : K × RationalQuotient F M,
      AdelicGroupPoints.inducedInnerProductIntegrand K p l e β (fun g => ∑ i, x i * f i g)
      (fun g => ∑ j, y j * h j g) z = ∑ i, ∑ j, x i * (starRingEnd ℂ) (y j) *
        AdelicGroupPoints.inducedInnerProductIntegrand K p l e β (f i) (h j) z := by
    intro z
    exact mul_sum_mul_conj_sum _ _ _ _ _
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _).congr (Eventually.of_forall fun z => (hpt z).symm)

omit [LocallyOfFiniteType G.X.hom] in
/-- The integrand of `(f, ∑ j, y j h j)_P` is integrable when those of `(f, h j)_P` are. -/
theorem integrable_inducedInnerProductIntegrand_sum_right (K : Subgroup (AdelicGroupPoints F G))
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G))) (p : P ⟶ G) (l : M ⟶ P)
    (μM : Measure (AdelicGroupPoints F M)) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ) {b : ℕ}
    (f : AdelicGroupPoints F G → ℂ) (h : Fin b → AdelicGroupPoints F G → ℂ) (y : Fin b → ℂ)
    (hint : ∀ j, Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β f (h j))
      ((compactHaarProbability F G K hKc).prod
        (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
          (isDiscrete_rationalSubgroup F M) μM))) :
    Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β f
        (fun g => ∑ j, y j * h j g))
      ((compactHaarProbability F G K hKc).prod
        (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
          (isDiscrete_rationalSubgroup F M) μM)) := by
  have hf : (fun g => ∑ _i : Fin 1, (1 : ℂ) * f g) = f := by
    funext g
    simp
  have h1 := integrable_inducedInnerProductIntegrand_sum_sum K hKc p l μM e β
    (fun _ : Fin 1 => f) h (fun _ => 1) y fun _ j => hint j
  rwa [hf] at h1

omit [LocallyOfFiniteType G.X.hom] in
/-- `(·,·)_P` is linear in its first argument on finite combinations whose integrands are
integrable. -/
theorem inducedInnerProduct_sum_left (K : Subgroup (AdelicGroupPoints F G))
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G))) (p : P ⟶ G) (l : M ⟶ P)
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ) {a : ℕ}
    (f : Fin a → AdelicGroupPoints F G → ℂ) (h : AdelicGroupPoints F G → ℂ) (x : Fin a → ℂ)
    (hint : ∀ i, Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β (f i) h)
      ((compactHaarProbability F G K hKc).prod
        (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
          (isDiscrete_rationalSubgroup F M) μM))) :
    inducedInnerProduct K hKc p l μM e β (fun g => ∑ i, x i * f i g) h =
      ∑ i, x i * inducedInnerProduct K hKc p l μM e β (f i) h := by
  have hh : (fun g => ∑ _j : Fin 1, (1 : ℂ) * h g) = h := by
    funext g
    simp
  have h1 := inducedInnerProduct_sum_sum K hKc p l μM e β f (fun _ : Fin 1 => h) x (fun _ => 1)
    fun i _ => hint i
  rw [hh] at h1
  rw [h1]
  simp

end Sesquilinear

/-! ## The identity at imaginary points -/

/-- **The value at the origin, for general parabolics.** Let `M(w, λ)Φ(λ) = ∑ coeff ψ` with
`Φ(λ) = ∑ l₀, b l₀ λ • v l₀`, `M(t₀, λ)Φ(λ) = ∑ coeffS ψS` for `t₀` presenting the identity of
`W(P, P)` and `M(t', ν)Φ'(ν) = ∑ coeffS' ψS'` with `Φ'(ν) = ∑ l₁, b' l₁ ν • v' l₁` for `t'`
presenting the inverse of `w`, each for parameters in the region `Reg R` (resp. `Reg' R`), which
contains, together with any `r`-regular (resp. `r'`-regular) bound, a nonempty open set of some
chart. Then at every imaginary `λ = i x` with `λ ∈ DM`, `λ ∈ DMS` and `wλ ∈ DMS'`,
`∑_{a,a'} coeffS a λ conj(coeffS' a' (wλ)) (ψS a, ψS' a')_P =
∑_a ∑_{l₁} coeff a λ conj(b' l₁ (wλ)) (ψ a, v' l₁)_{P'}`. -/
theorem inner_eq_of_expansion (hExp : IntertwiningSquareIntegrableExpansionStatement)
    {F : Type} [Field F] [NumberField F]
    {G P M U P' M' U' : GroupScheme (Spec (CommRingCat.of F))}
    {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
    [IsAffine P'.X.left] [LocallyOfFiniteType P'.X.hom] [IsAffine M'.X.left]
    [LocallyOfFiniteType M'.X.hom] [IsAffine U'.X.left]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
    [IsClosedImmersion (iU ≫ p).hom.hom.left]
    {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp) {π : P ⟶ M}
    {p' : P' ⟶ G} [IsClosedImmersion p'.hom.hom.left] {iU' : U' ⟶ P'} {l' : M' ⟶ P'}
    [IsClosedImmersion (iU' ≫ p').hom.hom.left]
    {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation p' l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp) {π' : P' ⟶ M'}
    (hG : IsConnectedReductive G) (hiU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hiU' : LeviSubgroup.IsGeometricUnipotentRadical iU')
    (hπ : l ≫ π = 𝟙 M) (hπ' : l' ≫ π' = 𝟙 M')
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {cw : M' ⟶ M}
    (hW : IsWeylConjugation p l p' l' w cw)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact p' K) {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    {hcalc : AdelicDifferentialCommutator F G hsmooth}
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    {μM : Measure (AdelicGroupPoints F M)} [μM.IsHaarMeasure]
    {μM' : Measure (AdelicGroupPoints F M')} [μM'.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
    (hμM' : IsIwasawaCompatibleMeasure K hK'.isCompact p' iU' l' μM')
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (e₂ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P')
    (hee₂ : ∀ y, e₂ y = realWeylParameter l cw π' (e y))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β)
    (hβ1 : ∫ y, β y = 1)
    {Reg : ℝ → ComplexCharacterParameter F P → Prop}
    {Reg' : ℝ → ComplexCharacterParameter F P' → Prop}
    (hReg : ∀ R₀ R₁ : ℝ, ∃ (m : ℕ) (e₀ : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (O : Set (Fin m → ℂ)), IsOpen O ∧ O.Nonempty ∧
        ∀ z ∈ O, Reg R₀ (e₀ z) ∧ r.IsRegularParameter hA hT R₁ (e₀ z))
    (hReg' : ∀ R₀ R₁ : ℝ, ∃ (m : ℕ) (e₀ : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P')
      (O : Set (Fin m → ℂ)), IsOpen O ∧ O.Nonempty ∧
        ∀ z ∈ O, Reg' R₀ (e₀ z) ∧ r'.IsRegularParameter hA' hT' R₁ (e₀ z))
    {q : ℕ} {v : Fin q → AdelicGroupPoints F G → ℂ}
    {b : Fin q → ComplexCharacterParameter F P → ℂ}
    (hv : ∀ l₀, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l (v l₀))
    (hb : ∀ l₀, IsMeromorphicInCoordinatesOn (b l₀) univ)
    {q' : ℕ} {v' : Fin q' → AdelicGroupPoints F G → ℂ}
    {b' : Fin q' → ComplexCharacterParameter F P' → ℂ}
    (hv' : ∀ l₁, IsSquareIntegrableInducedForm K hK'.isCompact rho hsmooth hcalc p' iU' l'
      (v' l₁))
    (hb' : ∀ l₁, IsMeromorphicInCoordinatesOn (b' l₁) univ)
    {mψ : ℕ} {ψ : Fin mψ → AdelicGroupPoints F G → ℂ}
    {coeff : Fin mψ → ComplexCharacterParameter F P → ℂ}
    {DM : Set (ComplexCharacterParameter F P)}
    (hψ : ∀ a₀, IsSquareIntegrableInducedForm K hK'.isCompact rho hsmooth hcalc p' iU' l' (ψ a₀))
    (hcoeff : ∀ a₀, IsMeromorphicInCoordinatesOn (coeff a₀) DM)
    (hexp : ∃ R : ℝ, ∀ lam, Reg R lam → ∀ g,
      ∑ l₀, b l₀ lam * hK.intertwiningOperator hK' iU l iU' cw π' w (v l₀) lam g =
        ∑ a₀, coeff a₀ lam * ψ a₀ g)
    {w₀ : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c₀ : M ⟶ M}
    (hw₀ : IsWeylConjugation p l p l w₀ c₀) (hc₀ : weylParameter l c₀ π = LinearMap.id)
    {mS : ℕ} {ψS : Fin mS → AdelicGroupPoints F G → ℂ}
    {coeffS : Fin mS → ComplexCharacterParameter F P → ℂ}
    {DMS : Set (ComplexCharacterParameter F P)}
    (hψS : ∀ a₀, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l (ψS a₀))
    (hcoeffS : ∀ a₀, IsMeromorphicInCoordinatesOn (coeffS a₀) DMS)
    (hexpS : ∃ R : ℝ, ∀ lam, Reg R lam → ∀ g,
      ∑ l₀, b l₀ lam * hK.intertwiningOperator hK iU l iU c₀ π w₀ (v l₀) lam g =
        ∑ a₀, coeffS a₀ lam * ψS a₀ g)
    {w₁ : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c₁ : M ⟶ M'}
    (hw₁ : IsWeylConjugation p' l' p l w₁ c₁)
    (hc₁ : weylParameter l' c₁ π ∘ₗ weylParameter l cw π' = LinearMap.id)
    {mS' : ℕ} {ψS' : Fin mS' → AdelicGroupPoints F G → ℂ}
    {coeffS' : Fin mS' → ComplexCharacterParameter F P' → ℂ}
    {DMS' : Set (ComplexCharacterParameter F P')}
    (hψS' : ∀ a₁, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l (ψS' a₁))
    (hcoeffS' : ∀ a₁, IsMeromorphicInCoordinatesOn (coeffS' a₁) DMS')
    (hexpS' : ∃ R : ℝ, ∀ nu, Reg' R nu → ∀ g,
      ∑ l₁, b' l₁ nu * hK'.intertwiningOperator hK iU' l' iU c₁ π w₁ (v' l₁) nu g =
        ∑ a₁, coeffS' a₁ nu * ψS' a₁ g)
    (x : RealCharacterParameter F P) (hxM : imaginaryParameter F P x ∈ DM)
    (hxS : imaginaryParameter F P x ∈ DMS)
    (hxS' : weylParameter l cw π' (imaginaryParameter F P x) ∈ DMS') :
    ∑ a₀, ∑ a₁, coeffS a₀ (imaginaryParameter F P x) *
        (starRingEnd ℂ) (coeffS' a₁ (weylParameter l cw π' (imaginaryParameter F P x))) *
        inducedInnerProduct K hK.isCompact p l μM e β (ψS a₀) (ψS' a₁) =
      ∑ a₀, ∑ l₁, coeff a₀ (imaginaryParameter F P x) *
        (starRingEnd ℂ) (b' l₁ (weylParameter l cw π' (imaginaryParameter F P x))) *
        inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β (ψ a₀) (v' l₁) := by
  classical
  have : Smooth G.X.hom := hG.smooth
  have hl : IsRationalLeviSubgroup l := r.isCompatible.levi
  have hl' : IsRationalLeviSubgroup l' := r'.isCompatible.levi
  have hmul : IsIso (subgroupMultiplication l iU) := r.isIso_subgroupMultiplication_of_radical hiU
  have hmul' : IsIso (subgroupMultiplication l' iU') :=
    r'.isIso_subgroupMultiplication_of_radical hiU'
  have : IsIso cw := hW.isIso
  have hW' : IsWeylConjugation p' l' p l w⁻¹ (inv cw) := hW.inv
  have : Mono p := by
    let : Mono p.hom.hom.left := r.isCompatible.parabolic.isClosedSubgroup.mono
    have hpOver : Mono p.hom.hom := Over.mono_of_mono_left _
    exact (Grp.forget _).mono_of_mono_map (f := p) hpOver
  obtain ⟨We, hWe⟩ := AdelicGroupPoints.exists_weylParameter_linearEquiv l l' hl hl' cw π' hπ'
  have hWapp : ∀ y, We y = weylParameter l cw π' y := fun y => LinearMap.congr_fun hWe y
  have : FiniteDimensional ℂ (ComplexCharacterParameter F P) :=
    LinearEquiv.finiteDimensional (realChart e)
  have : FiniteDimensional ℂ (ComplexCharacterParameter F P') :=
    LinearEquiv.finiteDimensional We
  -- `M(t₀, λ)` is the identity.
  have hid : ∀ l₀ lam g, hK.intertwiningOperator hK iU l iU c₀ π w₀ (v l₀) lam g = v l₀ g := by
    intro l₀ lam g
    rw [hK.intertwiningOperator_eq_of_weylParameter_eq hG r.isCompatible.parabolic hiU hl hπ hw₀
      isWeylConjugation_one (by rw [hc₀, weylParameter_one_self r π hπ]) hK (hv l₀).1.1 lam g]
    exact hK.intertwiningOperator_one_self iU r π hπ hiU (v l₀)
      (fun y hy g => (hv l₀).1.1 y (Subgroup.mem_sup_left hy) g) lam g
  -- `M(t', ν) = M(w⁻¹, ν)`.
  have hpar₁ : weylParameter l' c₁ π = weylParameter l' (inv cw) π := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := We.surjective z
    rw [hWapp]
    have h1 := LinearMap.congr_fun hc₁ y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, weylParameter_weylParameter_of_inv r hπ hπ' hW hW' y]
  have hinv : ∀ l₁ nu g, hK'.intertwiningOperator hK iU' l' iU c₁ π w₁ (v' l₁) nu g =
      hK'.intertwiningOperator hK iU' l' iU (inv cw) π w⁻¹ (v' l₁) nu g := fun l₁ nu g =>
    hK'.intertwiningOperator_eq_of_weylParameter_eq hG r'.isCompatible.parabolic hiU' hl' hπ
      hw₁ hW' hpar₁ hK (hv' l₁).1.1 nu g
  -- Forward expansions `M(w, λ)(v l₀) = ∑ y, cF l₀ y λ • ψF y`, combined into one family.
  have hfwdex := fun l₀ => hExp F G P M U P' M' U' A A' p iU l a r hA hT p' iU' l' a' r' π' w cw
    hG hiU hiU' hmul' hπ' hW K hK hK' rho hsmooth hcalc (v l₀) hKmax hrho (hv l₀)
  choose kk χ cf E hχ _hχr hcf R₀ hR₀ using hfwdex
  obtain ⟨hDF_od, hcF_mero⟩ := isMeromorphicInCoordinatesOn_combinedCoeff hcf
  set DF : Set (ComplexCharacterParameter F P) := ⋂ l₀, ⋂ _ : Fin (kk l₀), E l₀ with hDF
  set ψF := combinedFamily kk χ with hψF
  set cF := combinedCoeff kk cf with hcF
  have hψF_sq : ∀ y, IsSquareIntegrableInducedForm K hK'.isCompact rho hsmooth hcalc p' iU' l'
      (ψF y) := fun y => hχ _ _
  have hfwd : ∀ l₀ lam, r.IsRegularParameter hA hT (R₀ l₀) lam → ∀ g,
      hK.intertwiningOperator hK' iU l iU' cw π' w (v l₀) lam g = ∑ y, cF l₀ y lam * ψF y g := by
    intro l₀ lam hlam g
    rw [hR₀ l₀ lam hlam g, hcF, hψF, sum_combinedCoeff_mul]
  -- Backward expansions `M(w⁻¹, ν)(v' l₁) = ∑ y, cB l₁ y ν • χB y`, combined into one family.
  have hrevex := fun l₁ => hExp F G P' M' U' P M U A' A p' iU' l' a' r' hA' hT' p iU l a r π
    w⁻¹ (inv cw) hG hiU' hiU hmul hπ hW' K hK' hK rho hsmooth hcalc (v' l₁) hKmax hrho (hv' l₁)
  choose kkB χB0 cb EB hχB0 _hχBr hcb RB hRB using hrevex
  obtain ⟨hEc_od, hcB_mero⟩ := isMeromorphicInCoordinatesOn_combinedCoeff hcb
  set Ec : Set (ComplexCharacterParameter F P') := ⋂ l₁, ⋂ _ : Fin (kkB l₁), EB l₁ with hEc
  set χB := combinedFamily kkB χB0 with hχB
  set cB := combinedCoeff kkB cb with hcB
  have hχB_sq : ∀ y, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l
      (χB y) := fun y => hχB0 _ _
  have hrev : ∀ l₁ nu, r'.IsRegularParameter hA' hT' (RB l₁) nu → ∀ g,
      hK'.intertwiningOperator hK iU' l' iU (inv cw) π w⁻¹ (v' l₁) nu g =
        ∑ y, cB l₁ y nu * χB y g := by
    intro l₁ nu hnu g
    rw [hRB l₁ nu hnu g, hcB, hχB, sum_combinedCoeff_mul]
  -- The continued adjunction, for each `v l₀`.
  have hAdj := intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
    intertwiningReflectedRegionAgreement
  choose S₀ hS₀o hS₀d hS₀ using fun l₀ => hAdj F G P M U P' M' U' A A' p iU l a r hA hT π
    p' iU' l' a' r' hA' hT' π' w cw (inv cw) hG hiU hiU' hπ hπ' hW hW' K hK hK' rho hsmooth
    hcalc hKmax hrho μM μM' hμM hμM' e e₂ hee₂ β β hβc hβs hβ1 hβc hβs hβ1 (v l₀)
    (∑ l, kk l) ψF (cF l₀) DF (hv l₀) hψF_sq (hcF_mero l₀) ⟨R₀ l₀, hfwd l₀⟩ q' v'
    (∑ l, kkB l) χB cB Ec hv' (fun y => (hχB_sq y).1) hcB_mero
    (fun l₁ => ⟨RB l₁, hrev l₁⟩)
  -- The domains of the coefficients, with empty families allowed.
  have hDMSt := (isMeromorphicInCoordinatesOn_iInter_fin hcoeffS).1
  have hDMt := (isMeromorphicInCoordinatesOn_iInter_fin hcoeff).1
  have hDMS't := (isMeromorphicInCoordinatesOn_iInter_fin hcoeffS').1
  -- (I) `∑ coeffS ψS = Φ(λ)`, from `M(t₀, λ) = 1`.
  obtain ⟨RS, hRS⟩ := hexpS
  have hI : ∀ lam ∈ ⋂ _ : Fin mS, DMS, ∀ g,
      ∑ a₀, coeffS a₀ lam * ψS a₀ g = ∑ l₀, b l₀ lam * v l₀ g := by
    intro lam hlam g
    obtain ⟨m, e₀, O, hO, hOne, hOQ⟩ := hReg RS 0
    refine eqOn_of_region (Q := Reg RS)
      (isMeromorphicInCoordinatesOn_sum_mul_const hcoeffS fun a₀ => ψS a₀ g)
      (isMeromorphicInCoordinatesOn_sum_mul_const hb fun l₀ => v l₀ g)
      ⟨m, e₀, O, hO, hOne, fun z hz => (hOQ z hz).1⟩ (fun lam' hlam' => ?_)
      ⟨hlam, mem_iInter.2 fun _ => mem_univ _⟩
    show ∑ a₀, coeffS a₀ lam' * ψS a₀ g = ∑ l₀, b l₀ lam' * v l₀ g
    have h := hRS lam' hlam' g
    simp only [hid] at h
    exact h.symm
  -- (II) `∑ coeffS' ψS' = M(w⁻¹, ν)Φ'(ν)`, expanded in the family `χB`.
  obtain ⟨RS', hRS'⟩ := hexpS'
  have hII : ∀ nu ∈ (⋂ _ : Fin mS', DMS') ∩ Ec, ∀ g,
      ∑ a₁, coeffS' a₁ nu * ψS' a₁ g = ∑ y, (∑ l₁, b' l₁ nu * cB l₁ y nu) * χB y g := by
    intro nu hnu g
    obtain ⟨m, e₀, O, hO, hOne, hOQ⟩ := hReg' RS' (∑ l₁, |RB l₁|)
    refine eqOn_of_region (Q := fun nu => Reg' RS' nu ∧
        r'.IsRegularParameter hA' hT' (∑ l₁, |RB l₁|) nu)
      (isMeromorphicInCoordinatesOn_sum_mul_const hcoeffS' fun a₁ => ψS' a₁ g)
      (isMeromorphicInCoordinatesOn_sum_mul_const
        (fun y => isMeromorphicInCoordinatesOn_sum_mul hEc_od hb' fun l₁ => hcB_mero l₁ y)
        fun y => χB y g)
      ⟨m, e₀, O, hO, hOne, hOQ⟩ (fun nu' hnu' => ?_) ⟨hnu.1, mem_iInter.2 fun _ => hnu.2⟩
    show ∑ a₁, coeffS' a₁ nu' * ψS' a₁ g = ∑ y, (∑ l₁, b' l₁ nu' * cB l₁ y nu') * χB y g
    have h := hRS' nu' hnu'.1 g
    simp only [hinv] at h
    rw [← h]
    have hrw : ∀ l₁, hK'.intertwiningOperator hK iU' l' iU (inv cw) π w⁻¹ (v' l₁) nu' g =
        ∑ y, cB l₁ y nu' * χB y g := fun l₁ =>
      hrev l₁ nu' (fun α hα => (le_sum_abs RB l₁).trans_lt (hnu'.2 α hα)) g
    simp only [hrw, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  -- (III) `∑ coeff ψ = M(w, λ)Φ(λ)`, expanded in the family `ψF`.
  obtain ⟨RM, hRM⟩ := hexp
  have hIII : ∀ lam ∈ (⋂ _ : Fin mψ, DM) ∩ DF, ∀ g,
      ∑ a₀, coeff a₀ lam * ψ a₀ g = ∑ y, (∑ l₀, b l₀ lam * cF l₀ y lam) * ψF y g := by
    intro lam hlam g
    obtain ⟨m, e₀, O, hO, hOne, hOQ⟩ := hReg RM (∑ l₀, |R₀ l₀|)
    refine eqOn_of_region (Q := fun lam => Reg RM lam ∧
        r.IsRegularParameter hA hT (∑ l₀, |R₀ l₀|) lam)
      (isMeromorphicInCoordinatesOn_sum_mul_const hcoeff fun a₀ => ψ a₀ g)
      (isMeromorphicInCoordinatesOn_sum_mul_const
        (fun y => isMeromorphicInCoordinatesOn_sum_mul hDF_od hb fun l₀ => hcF_mero l₀ y)
        fun y => ψF y g)
      ⟨m, e₀, O, hO, hOne, hOQ⟩ (fun lam' hlam' => ?_) ⟨hlam.1, mem_iInter.2 fun _ => hlam.2⟩
    show ∑ a₀, coeff a₀ lam' * ψ a₀ g = ∑ y, (∑ l₀, b l₀ lam' * cF l₀ y lam') * ψF y g
    rw [← hRM lam' hlam'.1 g]
    have hrw : ∀ l₀, hK.intertwiningOperator hK' iU l iU' cw π' w (v l₀) lam' g =
        ∑ y, cF l₀ y lam' * ψF y g := fun l₀ =>
      hfwd l₀ lam' (fun α hα => (le_sum_abs R₀ l₀).trans_lt (hlam'.2 α hα)) g
    simp only [hrw, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  -- Integrability of `(·,·)_P` and `(·,·)_{P'}` on square-integrable forms.
  have hintP : ∀ {f h : AdelicGroupPoints F G → ℂ},
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l f →
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l h →
      Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β f h)
        ((compactHaarProbability F G K hK.isCompact).prod
          (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
            (isDiscrete_rationalSubgroup F M) μM)) :=
    fun hf hh => InducedInnerProductIntegrable.integrable_inducedInnerProduct_integrand e
      hl.isConnectedReductive r.isCompatible.splitComponent hA hπ μM hβc hβs hf hh
  have hintP' : ∀ {f h : AdelicGroupPoints F G → ℂ},
      IsSquareIntegrableInducedForm K hK'.isCompact rho hsmooth hcalc p' iU' l' f →
      IsSquareIntegrableInducedForm K hK'.isCompact rho hsmooth hcalc p' iU' l' h →
      Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p' l' e₂ β f h)
        ((compactHaarProbability F G K hK'.isCompact).prod
          (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M')
            (isDiscrete_rationalSubgroup F M') μM')) :=
    fun hf hh => InducedInnerProductIntegrable.integrable_inducedInnerProduct_integrand e₂
      hl'.isConnectedReductive r'.isCompatible.splitComponent hA' hπ' μM' hβc hβs hf hh
  -- The identity at parameters where all expansions and the adjunction hold.
  have key : ∀ (lam : ComplexCharacterParameter F P) (nu : ComplexCharacterParameter F P'),
      lam ∈ (⋂ _ : Fin mS, DMS) ∩ (⋂ _ : Fin mψ, DM) ∩ DF →
      nu ∈ (⋂ _ : Fin mS', DMS') ∩ Ec →
      (∀ l₀ (c : Fin q' → ℂ),
        Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β (v l₀)
            (fun g => ∑ y, (∑ l₁, c l₁ * cB l₁ y nu) * χB y g))
          ((compactHaarProbability F G K hK.isCompact).prod
            (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
              (isDiscrete_rationalSubgroup F M) μM)) →
        inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β
            (fun g => ∑ y, cF l₀ y lam * ψF y g) (fun g => ∑ l₁, c l₁ * v' l₁ g) =
          inducedInnerProduct K hK.isCompact p l μM e β (v l₀)
            (fun g => ∑ y, (∑ l₁, c l₁ * cB l₁ y nu) * χB y g)) →
      ∑ a₀, ∑ a₁, coeffS a₀ lam * (starRingEnd ℂ) (coeffS' a₁ nu) *
          inducedInnerProduct K hK.isCompact p l μM e β (ψS a₀) (ψS' a₁) =
        ∑ a₀, ∑ l₁, coeff a₀ lam * (starRingEnd ℂ) (b' l₁ nu) *
          inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β (ψ a₀) (v' l₁) := by
    intro lam nu hlam hnu hadj
    have hfI : (fun g => ∑ a₀, coeffS a₀ lam * ψS a₀ g) = fun g => ∑ l₀, b l₀ lam * v l₀ g :=
      funext (hI lam hlam.1.1)
    have hfII : (fun g => ∑ a₁, coeffS' a₁ nu * ψS' a₁ g) =
        fun g => ∑ y, (∑ l₁, b' l₁ nu * cB l₁ y nu) * χB y g := funext (hII nu hnu)
    have hfIII : (fun g => ∑ a₀, coeff a₀ lam * ψ a₀ g) =
        fun g => ∑ l₀, b l₀ lam * ∑ y, cF l₀ y lam * ψF y g := by
      funext g
      rw [hIII lam ⟨hlam.1.2, hlam.2⟩ g]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hintB : ∀ l₀, Integrable (AdelicGroupPoints.inducedInnerProductIntegrand K p l e β
        (v l₀) (fun g => ∑ y, (∑ l₁, b' l₁ nu * cB l₁ y nu) * χB y g))
        ((compactHaarProbability F G K hK.isCompact).prod
          (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
            (isDiscrete_rationalSubgroup F M) μM)) := by
      intro l₀
      rw [← hfII]
      exact integrable_inducedInnerProductIntegrand_sum_right K hK.isCompact p l μM e β (v l₀)
        ψS' (fun a₁ => coeffS' a₁ nu) fun a₁ => hintP (hv l₀) (hψS' a₁)
    calc ∑ a₀, ∑ a₁, coeffS a₀ lam * (starRingEnd ℂ) (coeffS' a₁ nu) *
          inducedInnerProduct K hK.isCompact p l μM e β (ψS a₀) (ψS' a₁)
        = inducedInnerProduct K hK.isCompact p l μM e β
            (fun g => ∑ a₀, coeffS a₀ lam * ψS a₀ g)
            (fun g => ∑ a₁, coeffS' a₁ nu * ψS' a₁ g) :=
          (inducedInnerProduct_sum_sum K hK.isCompact p l μM e β ψS ψS'
            (fun a₀ => coeffS a₀ lam) (fun a₁ => coeffS' a₁ nu)
            fun a₀ a₁ => hintP (hψS a₀) (hψS' a₁)).symm
      _ = inducedInnerProduct K hK.isCompact p l μM e β (fun g => ∑ l₀, b l₀ lam * v l₀ g)
            (fun g => ∑ y, (∑ l₁, b' l₁ nu * cB l₁ y nu) * χB y g) := by rw [hfI, hfII]
      _ = ∑ l₀, b l₀ lam * inducedInnerProduct K hK.isCompact p l μM e β (v l₀)
            (fun g => ∑ y, (∑ l₁, b' l₁ nu * cB l₁ y nu) * χB y g) :=
          inducedInnerProduct_sum_left K hK.isCompact p l μM e β v _ (fun l₀ => b l₀ lam) hintB
      _ = ∑ l₀, b l₀ lam * inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β
            (fun g => ∑ y, cF l₀ y lam * ψF y g) (fun g => ∑ l₁, b' l₁ nu * v' l₁ g) :=
          Finset.sum_congr rfl fun l₀ _ => by
            have h := hadj l₀ (fun l₁ => b' l₁ nu) (hintB l₀)
            beta_reduce at h
            rw [h]
      _ = inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β
            (fun g => ∑ l₀, b l₀ lam * ∑ y, cF l₀ y lam * ψF y g)
            (fun g => ∑ l₁, b' l₁ nu * v' l₁ g) :=
          (inducedInnerProduct_sum_left K hK'.isCompact p' l' μM' e₂ β
            (fun l₀ g => ∑ y, cF l₀ y lam * ψF y g) _ (fun l₀ => b l₀ lam) fun l₀ =>
              integrable_inducedInnerProductIntegrand_sum_sum K hK'.isCompact p' l' μM' e₂ β
                ψF v' (fun y => cF l₀ y lam) (fun l₁ => b' l₁ nu)
                fun y l₁ => hintP' (hψF_sq y) (hv' l₁)).symm
      _ = inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β
            (fun g => ∑ a₀, coeff a₀ lam * ψ a₀ g) (fun g => ∑ l₁, b' l₁ nu * v' l₁ g) := by
          rw [hfIII]
      _ = ∑ a₀, ∑ l₁, coeff a₀ lam * (starRingEnd ℂ) (b' l₁ nu) *
            inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β (ψ a₀) (v' l₁) :=
          inducedInnerProduct_sum_sum K hK'.isCompact p' l' μM' e₂ β ψ v'
            (fun a₀ => coeff a₀ lam) (fun l₁ => b' l₁ nu) fun a₀ l₁ => hintP' (hψ a₀) (hv' l₁)
  -- An open dense set of chart points where `key` applies.
  have hinter : ∀ {T T' : Set (Fin n → ℂ)}, IsOpen T ∧ Dense T → IsOpen T' ∧ Dense T' →
      IsOpen (T ∩ T') ∧ Dense (T ∩ T') :=
    fun h h' => ⟨h.1.inter h'.1, h.2.inter_of_isOpen_left h'.2 h.1⟩
  have hA1 := ((hDMSt.inter hDMt).inter hDF_od) n (realChart e)
  have hA2 := (hDMS't.inter hEc_od) n ((realChart e).trans We)
  have hA2' : IsOpen (negConjHomeomorph n ⁻¹'
        ((realChart e).trans We ⁻¹' ((⋂ _ : Fin mS', DMS') ∩ Ec))) ∧
      Dense (negConjHomeomorph n ⁻¹'
        ((realChart e).trans We ⁻¹' ((⋂ _ : Fin mS', DMS') ∩ Ec))) :=
    ⟨hA2.1.preimage (negConjHomeomorph n).continuous,
      hA2.2.preimage (negConjHomeomorph n).isOpenMap⟩
  have hA3 : IsOpen (⋂ l₀, S₀ l₀) ∧ Dense (⋂ l₀, S₀ l₀) :=
    ⟨isOpen_iInter_of_finite hS₀o, dense_iInter_of_isOpen hS₀o hS₀d⟩
  set S : Set (Fin n → ℂ) :=
    realChart e ⁻¹' ((⋂ _ : Fin mS, DMS) ∩ (⋂ _ : Fin mψ, DM) ∩ DF) ∩
      negConjHomeomorph n ⁻¹' ((realChart e).trans We ⁻¹' ((⋂ _ : Fin mS', DMS') ∩ Ec)) ∩
      ⋂ l₀, S₀ l₀ with hS
  have hSd : Dense S := (hinter (hinter hA1 hA2') hA3).2
  -- Both sides as functions of the chart point `s`, with `λ = realChart e s`, `ν = w(-λ̄)`.
  set Lf : (Fin n → ℂ) → ℂ := fun s => ∑ a₀, ∑ a₁, coeffS a₀ (realChart e s) *
    (starRingEnd ℂ) (coeffS' a₁
      (weylParameter l cw π' (realChart e (fun t => -(starRingEnd ℂ) (s t))))) *
      inducedInnerProduct K hK.isCompact p l μM e β (ψS a₀) (ψS' a₁) with hLf
  set Rf : (Fin n → ℂ) → ℂ := fun s => ∑ a₀, ∑ l₁, coeff a₀ (realChart e s) *
    (starRingEnd ℂ) (b' l₁
      (weylParameter l cw π' (realChart e (fun t => -(starRingEnd ℂ) (s t))))) *
      inducedInnerProduct K hK'.isCompact p' l' μM' e₂ β (ψ a₀) (v' l₁) with hRf
  have hval : ∀ s ∈ S, Lf s - Rf s = 0 := by
    rintro s ⟨⟨hs1, hs2⟩, hs3⟩
    have hs1' : realChart e s ∈ (⋂ _ : Fin mS, DMS) ∩ (⋂ _ : Fin mψ, DM) ∩ DF := hs1
    have hν : weylParameter l cw π' (realChart e (fun t => -(starRingEnd ℂ) (s t))) ∈
        (⋂ _ : Fin mS', DMS') ∩ Ec := by
      rw [← hWapp]
      exact hs2
    rw [sub_eq_zero]
    exact key _ _ hs1' hν fun l₀ => hS₀ l₀ s (mem_iInter.1 hs3 l₀) hs1'.2 hν.2
  -- Continuity at the imaginary point `s₀`, where `-s̄₀ = s₀`.
  set s₀ : Fin n → ℂ := (realChart e).symm (imaginaryParameter F P x) with hs₀
  have hlam₀ : realChart e s₀ = imaginaryParameter F P x := LinearEquiv.apply_symm_apply _ _
  have hρs₀ : (fun t => -(starRingEnd ℂ) (s₀ t)) = s₀ := by
    funext t
    have hre := realChart_symm_imaginary_re e x t
    rw [← hs₀] at hre
    apply Complex.ext <;> simp [hre]
  have hcl : ∀ {f : ComplexCharacterParameter F P → ℂ} {D : Set (ComplexCharacterParameter F P)},
      IsMeromorphicInCoordinatesOn f D → imaginaryParameter F P x ∈ D →
        ContinuousAt (fun s => f (realChart e s)) s₀ :=
    fun hf hD => hf.continuousAt_comp (realChart e) (by rw [hlam₀]; exact hD)
  have hcν : ∀ {f : ComplexCharacterParameter F P' → ℂ}
      {D : Set (ComplexCharacterParameter F P')},
      IsMeromorphicInCoordinatesOn f D → weylParameter l cw π' (imaginaryParameter F P x) ∈ D →
        ContinuousAt (fun s => f (weylParameter l cw π'
          (realChart e (fun t => -(starRingEnd ℂ) (s t))))) s₀ := by
    intro f D hf hD
    have h1 : ContinuousAt (f ∘ ((realChart e).trans We)) s₀ :=
      hf.continuousAt_comp ((realChart e).trans We) (by
        rw [LinearEquiv.trans_apply, hWapp, hlam₀]
        exact hD)
    have h2 := h1.comp_of_eq (negConjHomeomorph n).continuous.continuousAt hρs₀
    convert h2 using 1
    funext s
    simp only [Function.comp_apply, LinearEquiv.trans_apply, hWapp, negConjHomeomorph_apply]
  have hcontL : ContinuousAt Lf s₀ :=
    tendsto_finsetSum _ fun a₀ _ => tendsto_finsetSum _ fun a₁ _ =>
      ((hcl (hcoeffS a₀) hxS).mul (Complex.continuous_conj.continuousAt.comp
        (hcν (hcoeffS' a₁) hxS'))).mul continuousAt_const
  have hcontR : ContinuousAt Rf s₀ :=
    tendsto_finsetSum _ fun a₀ _ => tendsto_finsetSum _ fun l₁ _ =>
      ((hcl (hcoeff a₀) hxM).mul (Complex.continuous_conj.continuousAt.comp
        (hcν (hb' l₁) (mem_univ _)))).mul continuousAt_const
  have hfinal : Lf s₀ - Rf s₀ = 0 :=
    eq_of_continuousAt_of_dense hSd (hcontL.sub hcontR) hval
  simp only [hLf, hRf, hρs₀, hlam₀] at hfinal
  exact sub_eq_zero.mp hfinal


end MainTermOrigin

/-- **Reduction of the value at the origin to the expansions of intertwined forms.** The second
clause of `WavePacketMainTermFamilyStatement` (`WavePacketMainTermOriginStatement`) follows from
the finite expansion of `M(w, λ)φ` in square-integrable forms. -/
def WavePacketMainTermOriginReductionStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement → WavePacketMainTermOriginStatement

set_option maxHeartbeats 1000000 in
/-- The value at the origin for standard parabolics: `MainTermOrigin.inner_eq_of_expansion` for
the root presentations of the standard parabolic family of `(i, ν)`, with the standard regular
parameters as regions. -/
theorem wavePacketMainTermOrigin_of_expansion
    (hExp : IntertwiningSquareIntegrableExpansionStatement) :
    WavePacketMainTermOriginStatement := by
  classical
  intro F _ _ G _ _ _ T i _ ν hG hi hν K hKmax hK D N d rho hsmooth hcalc hrho π hπ μM hμM
    J J' π' hπ' μM' _ hμM' k q v b hv hb k' q' v' b' hv' hb' Ω _ w cw hw mψ ψ coeff DM hψ
    hcoeff hexp ΩS _ wS cwS hwS mS ψS coeffS DMS hψS hcoeffS hexpS ΩS' _ wS' cwS' hwS' mS' ψS'
    coeffS' DMS' hψS' hcoeffS' hexpS' innerS t₀ tw t' ht₀ ht' x hxDM hxDMS hxDMS' j j' n e e₂
    hee₂ β hβc hβs hβ1
  have hJs (S : ArthurTruncation.StandardIndex hG hi ν) : S.roots ⊆ simpleRelativeRoots i ν :=
    fun α hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)
  -- The standard parabolic family of `(i, ν)` and its root presentations.
  let fam : StandardParabolicFamily F G :=
    StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let idx (S : ArthurTruncation.StandardIndex hG hi ν) :
      Langlands.Global.StandardIndex F G fam.i fam.ν := ⟨S.roots, hJs S⟩
  have : Fintype (relativeWeylGroup fam.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have hmonoF : ∀ I, Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := by
    intro I
    let := (fam.isCompatible I).splitComponent.1.isSplitSubtorus.mono
    let := (fam.isCompatible I).levi.isClosedSubgroup.mono
    let := (fam.isCompatible I).parabolic.isClosedSubgroup.mono
    have : Mono (fam.a I ≫ fam.l I ≫ fam.p I).hom.hom.left := by
      change Mono ((fam.a I).hom.hom.left ≫ (fam.l I).hom.hom.left ≫ (fam.p I).hom.hom.left)
      infer_instance
    exact mono_of_mono_fac
      (congrArg (fun z => z.hom.hom.left) (fam.isCompatible I).factor_comp)
  have hT : IsSplitTorus fam.T.toGrp := hi.isSplitSubtorus.1
  have hAfam (I : Langlands.Global.StandardIndex F G fam.i fam.ν) :
      IsSplitTorus (fam.A I).toGrp :=
    (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  have htorus (I : Langlands.Global.StandardIndex F G fam.i fam.ν) :
      restrictToTorus F fam.i fam.ν I.val = fam.torusRestrictReal I := by
    have h : torusToParabolic F fam.i fam.ν I.val = fam.torus I ≫ fam.l I := by
      have : Mono (fam.p I) := by
        let : Mono (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup.mono
        have hpOver : Mono (fam.p I).hom.hom := Over.mono_of_mono_left _
        exact (Grp.forget _).mono_of_mono_map (f := fam.p I) hpOver
      apply (cancel_mono (fam.p I)).mp
      exact (torusToParabolic_comp F fam.i fam.ν I.val).trans (by
        rw [Category.assoc]
        exact (fam.torus_comp I).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
    rfl
  -- Standard regular parameters fill a nonempty open set of a chart on which they are regular
  -- for the root presentation.
  have hRegion (S : ArthurTruncation.StandardIndex hG hi ν)
      (π₀ : Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)
      (hπ₀ : Standard.leviToParabolic i ν S.roots ≫ π₀ = 𝟙 (Standard.leviScheme i ν S.roots))
      (R₀ R₁ : ℝ) : ∃ (m : ℕ)
        (e₀ : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots))
        (O : Set (Fin m → ℂ)), IsOpen O ∧ O.Nonempty ∧ ∀ z ∈ O,
          IsStandardRegularParameter D S.roots R₀ (e₀ z) ∧
          (fam.rootPresentation (idx S)).IsRegularParameter (hAfam (idx S)) hT R₁ (e₀ z) := by
    obtain ⟨R₂, hR₂⟩ := fam.exists_isRegularParameter_of_coroot_lt D (idx S) (hAfam (idx S)) hT R₁
    have : FiniteDimensional ℂ
        (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)) :=
      finiteDimensional_complexCharacterParameter (fam.rootPresentation (idx S)) hG
    let e₀ := (Module.finBasis ℂ
      (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots))).equivFun.symm
    obtain ⟨hO, hne⟩ :=
      standardRegularRegion hG hi hν D S.roots (hJs S) π₀ hπ₀ (max R₀ R₂) e₀
    refine ⟨_, e₀, _, hO, hne, fun z hz => ⟨fun α hα hαJ =>
      (le_max_left _ _).trans_lt (hz α hα hαJ), hR₂ _ fun α hα hαJ => ?_⟩⟩
    rw [← htorus (idx S)]
    exact (le_max_right _ _).trans_lt (hz α hα hαJ)
  have : (μM J).IsHaarMeasure := (hμM J).1
  exact MainTermOrigin.inner_eq_of_expansion hExp
    (P := Standard.parabolicScheme i ν J.roots) (M := Standard.leviScheme i ν J.roots)
    (U := Standard.unipotentScheme i ν J.roots)
    (P' := Standard.parabolicScheme i ν J'.roots) (M' := Standard.leviScheme i ν J'.roots)
    (U' := Standard.unipotentScheme i ν J'.roots)
    (p := Standard.parabolicHom i ν J.roots) (iU := Standard.unipotentToParabolic i ν J.roots)
    (l := Standard.leviToParabolic i ν J.roots)
    (p' := Standard.parabolicHom i ν J'.roots) (iU' := Standard.unipotentToParabolic i ν J'.roots)
    (l' := Standard.leviToParabolic i ν J'.roots)
    (fam.rootPresentation (idx J)) (hAfam (idx J)) hT
    (fam.rootPresentation (idx J')) (hAfam (idx J')) hT
    hG (fam.isUnipotentRadical (idx J)) (fam.isUnipotentRadical (idx J')) (hπ J) hπ' (hw tw)
    (hK J) (hK J') hKmax hrho (hμM J).2 hμM' e e₂ hee₂ hβc hβs hβ1
    (Reg := IsStandardRegularParameter D J.roots) (Reg' := IsStandardRegularParameter D J'.roots)
    (hRegion J (π J) (hπ J)) (hRegion J' π' hπ')
    (hv j) (hb j) (hv' j') (hb' j') (hψ tw j) (hcoeff tw j) (hexp tw j)
    (hwS J t₀) ht₀ (hψS J t₀ j) (hcoeffS J t₀ j) (hexpS J t₀ j)
    (hwS' J t') ht' (hψS' J t' j') (hcoeffS' J t' j') (hexpS' J t' j')
    x hxDM hxDMS hxDMS'

/-- **Reduction of the value at the origin of the `(G, M)`-family of Lapid's main terms.** -/
theorem wavePacketMainTermOriginReduction : WavePacketMainTermOriginReductionStatement :=
  wavePacketMainTermOrigin_of_expansion

end Langlands.Global
