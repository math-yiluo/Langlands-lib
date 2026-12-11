import Langlands.Covering.CentralCoverIntertwiningRightLevi
import Langlands.Global.AdelicIntertwiningIdentity
import Langlands.Global.AdelicStandardWeylSteps

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

section Comparison

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (jV : parabolicUnipotentImage F q iV →* E)
  (c : M' ⟶ M) (proj : Q ⟶ M')
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

/-- At a fixed evaluation point, one function on the linear group reproduces
the covering intertwining integral for every parameter. Its values on the
orbit of the target radical are obtained from the specified lifts. -/
theorem exists_linearFunction_intertwiningOperator
    (hσ : IsRationalLift π σ) (hjV : IsUnipotentLift π σ _ jV)
    (φ : E → ℂ) (e : E) :
    ∃ ψ : AdelicGroupPoints F G → ℂ, ∀ lam,
      intertwiningOperator hK hQ π σ iU l iV jV c proj w φ lam e =
        hK.intertwiningOperator hQ iU l iV c proj w ψ lam (π e) := by
  let Vadel := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  let orbit (x : Vadel) := (innerAdelicPoint F G w)⁻¹ * (x : AdelicGroupPoints F G) * π e
  let liftOrbit (x : Vadel) := (σ (rationalInnerPoint F G w))⁻¹ * jV (incl x) * e
  have hInj : Function.Injective orbit := fun _ _ h => Subtype.ext (mul_left_cancel (mul_right_cancel h))
  have hproj (x : Vadel) : π (liftOrbit x) = orbit x := by
    simp only [liftOrbit, map_mul, map_inv, hσ (rationalInnerPoint F G w), hjV.lift]
    rfl
  let ψ := Function.extend orbit (φ ∘ liftOrbit) fun _ => 0
  refine ⟨ψ, fun lam => ?_⟩
  unfold intertwiningOperator IsIwasawaCompact.intertwiningOperator intertwiningIntegral
    IsIwasawaCompact.intertwiningIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change φ (liftOrbit (Quotient.out x)) * hK.heightPower lam (π (liftOrbit (Quotient.out x))) =
    ψ (orbit (Quotient.out x)) * hK.heightPower lam (orbit (Quotient.out x))
  have hψ (y : Vadel) : ψ (orbit y) = φ (liftOrbit y) :=
    hInj.extend_apply (φ ∘ liftOrbit) (fun _ => 0) y
  rw [hproj, hψ]

end Comparison

section Identity

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine U.X.left] {p : P ⟶ G}
  [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} [IsClosedImmersion (iU ≫ p).hom.hom.left]
  {l : M ⟶ P} {a : A.toGrp ⟶ M} {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}

/-- The identity covering intertwiner acts as the identity on the space of
sections invariant under the lifted unipotent radical. -/
theorem coverIntertwiningOperator_one_self (hK : IsIwasawaCompact p K)
    (r : ParabolicRootPresentation p l a) (proj : P ⟶ M) (hproj : l ≫ proj = 𝟙 M)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hjU : IsUnipotentLift π σ _ jU)
    {φ : E → ℂ} (hφ : ∀ u g, φ (jU u * g) = φ g)
    (lam : ComplexCharacterParameter F P) (g : E) :
    intertwiningOperator hK hK π σ iU l iU jU (𝟙 M) proj 1 φ lam g = φ g := by
  have hOne : innerAdelicPoint F G (1 : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) = 1 := by
    unfold innerAdelicPoint GroupScheme.constantPoint
    rw [MonObj.comp_one]
  have hRat : rationalInnerPoint F G (1 : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) = 1 :=
    Subtype.ext hOne
  unfold intertwiningOperator intertwiningIntegral
  rw [weylParameter_one_self r proj hproj, LinearMap.id_apply]
  let Vadel := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F p iU)
  have hI (x : LeftCosetSpace (intertwiningRationalSubgroup F p iU (iU ≫ p)
      (innerAdelicPoint F G 1))) :
      intertwiningIntegrand hK π σ iU (iU ≫ p) (jU.comp incl) 1 φ lam g x =
        parameterTwist hK π φ lam g := by
    let v : Vadel := Quotient.out x
    obtain ⟨u, hu⟩ := v.property
    have hv : (v : AdelicGroupPoints F G) = map F U G (iU ≫ p) u := hu.symm
    unfold intertwiningIntegrand parameterTwist
    rw [hRat, map_one, inv_one, one_mul, MonoidHom.comp_apply, hφ, map_mul, hjU.lift]
    change φ g * hK.heightPower lam ((v : AdelicGroupPoints F G) * π g) = _
    rw [hv, hK.heightPower_unipotent_mul hU.1.isUnipotent]
  have hmass : intertwiningMeasure F p iU (iU ≫ p) (innerAdelicPoint F G 1) univ = 1 := by
    rw [hOne]
    let : IsProbabilityMeasure (intertwiningMeasure F p iU (iU ≫ p) 1) :=
      intertwiningMeasure_one_isProbabilityMeasure iU hU
    exact measure_univ
  change hK.heightPower (-lam) (π g) *
    (∫ x, intertwiningIntegrand hK π σ iU (iU ≫ p) (jU.comp incl) 1 φ lam g x
      ∂intertwiningMeasure F p iU (iU ≫ p) (innerAdelicPoint F G 1)) = φ g
  simp only [hI, integral_const, Measure.real_def, hmass, ENNReal.toReal_one, one_smul, parameterTwist]
  rw [mul_left_comm _ (φ g), hK.heightPower_neg_mul_self, mul_one]

end Identity

section Family

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [∀ J, IsClosedImmersion (fam.p J).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (j : ∀ J, parabolicUnipotentImage F (fam.p J) (fam.iU J) →* E)

/-- Changing the representative by right multiplication by a rational
source-Levi point preserves the covering operator on invariant sections. -/
theorem coverIntertwiningOperator_eq_of_eq_mul_levi
    {I Q Q' : StandardIndex F G fam.i fam.ν} (hQ : Q = Q')
    {w w' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : fam.M Q ⟶ fam.M I} {c' : fam.M Q' ⟶ fam.M I}
    {proj : fam.P Q ⟶ fam.M Q} {proj' : fam.P Q' ⟶ fam.M Q'}
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p Q) (fam.l Q) w c)
    (hw' : IsWeylConjugation (fam.p I) (fam.l I) (fam.p Q') (fam.l Q') w' c')
    (hproj : fam.l Q ≫ proj = 𝟙 _) (hproj' : fam.l Q' ≫ proj' = 𝟙 _)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (fam.M I).X)
    (hz : w' = w * (z ≫ (fam.l I ≫ fam.p I).hom.hom))
    (hσ : IsRationalLift π σ) (hj : IsUnipotentLift π σ _ (j I))
    {φ : E → ℂ} (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) (j I)) φ)
    (lam : ComplexCharacterParameter F (fam.P I)) (g : E) :
    intertwiningOperator (hK I) (hK Q) π σ (fam.iU I) (fam.l I) (fam.iU Q) (j Q) c proj w φ lam g =
      intertwiningOperator (hK I) (hK Q') π σ (fam.iU I) (fam.l I) (fam.iU Q') (j Q') c' proj' w' φ lam g := by
  subst hQ
  have := fam.mono_levi_comp_grp I
  have hc' : c' = c ≫ ((fam.M I).innerIso z).inv := by
    rw [← cancel_mono (fam.l I ≫ fam.p I), hw'.comp_eq, hz, (hw.mul_right_levi z).comp_eq]
  obtain ⟨-, -, hop⟩ := coverIntertwiningRightLeviRepresentative F G (fam.P I) (fam.M I)
    (fam.U I) (fam.P Q) (fam.M Q) (fam.U Q) (fam.p I) (fam.iU I) (fam.l I) (fam.p Q) (fam.iU Q)
    (fam.l Q) proj' w c z hw (fam.isCompatible I).levi (fam.isUnipotentRadical I) E π σ
    (j I) (j Q) hσ hj K (hK I) (hK Q) φ hφ
  rw [hc', hz, hop lam g]
  unfold intertwiningOperator
  rw [weylParameter_retraction_eq (fam.l I) c (fam.isCompatible Q).levi hproj hproj']

variable [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]

/-- An elementary covering intertwiner is invariant under translation by
the kernel of its simple root form. -/
def CoverIntertwiningElementaryStepStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›
  have := ‹∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  IsRationalLift π σ → (∀ J, IsUnipotentLift π σ _ (j J)) →
  ∀ {L L' S : StandardIndex F G fam.i fam.ν} {a : characterLattice fam.T},
    a ∈ simpleRelativeRoots fam.i fam.ν → S.val = insert a L.val → L'.val ⊆ S.val →
    ∀ {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X},
      w ∈ standardLeviPoints fam.i fam.ν S.val →
      ∀ {c : fam.M L' ⟶ fam.M L},
        IsWeylConjugation (fam.p L) (fam.l L) (fam.p L') (fam.l L') w c →
        ∀ {proj : fam.P L' ⟶ fam.M L'}, fam.l L' ≫ proj = 𝟙 _ →
          ∀ (φ : E → ℂ) (mu nu : ComplexCharacterParameter F (fam.P L)),
            (fam.rootPresentation L).rootFunctional
              (fam.isCompatible L).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 (fam.f L ≫ a) nu = 0 →
            ∀ g,
              intertwiningOperator (hK L) (hK L') π σ (fam.iU L) (fam.l L) (fam.iU L')
                (j L') c proj w φ (mu + nu) g =
              intertwiningOperator (hK L) (hK L') π σ (fam.iU L) (fam.l L) (fam.iU L')
                (j L') c proj w φ mu g

theorem coverIntertwiningElementaryStep :
    CoverIntertwiningElementaryStepStatement.{u, v} fam hK (π := π) (σ := σ) j := by
  intro hσ hj L L' S a ha hS hL'S w hw c hc proj hproj φ mu nu hnu g
  obtain ⟨ψ, hψ⟩ := exists_linearFunction_intertwiningOperator (iU := fam.iU L)
    (l := fam.l L) (hK L) (hK L') (j L') c proj w hσ (hj L') φ g
  simp only [hψ]
  exact fam.intertwiningOperator_add_of_rootFunctional_eq_zero hK ha hS hL'S hw hc hproj ψ
    mu nu hnu (π g)

end Family

end Langlands.Covering.CentralCover
