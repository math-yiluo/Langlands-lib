import Langlands.Covering.CentralCoverConstantTermOrbitBound
import Langlands.Covering.CentralCoverGeometricUnfolding

/-! # The constant-term formula for covering Eisenstein series

In the region of absolute convergence, Bruhat unfolding and the
geometric-lemma integral identity give the covering constant term. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

/-- The constant term of a covering Eisenstein series along a target radical is the
sum over Bruhat representatives and outer rational cosets of the intertwining
integrals of the inner constant terms, for sufficiently regular parameters. -/
def CoverEisensteinConstantTermStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q V : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (I : Type u) [Fintype I] (w : I → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (P' U' Q' V' : I → GroupScheme (Spec (CommRingCat.of F)))
    [∀ i, IsAffine (P' i).X.left] [∀ i, IsAffine (U' i).X.left] [∀ i, IsAffine (V' i).X.left]
    (f : ∀ i, P' i ⟶ P) (iU' : ∀ i, U' i ⟶ P' i) (g' : ∀ i, Q' i ⟶ Q)
    (iV' : ∀ i, V' i ⟶ Q' i)
    [∀ i, IsClosedImmersion (f i ≫ p).hom.hom.left]
    [∀ i, IsClosedImmersion (iU' i ≫ f i ≫ p).hom.hom.left]
    [∀ i, IsClosedImmersion (iV' i ≫ g' i ≫ q).hom.hom.left],
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsDoubleCosetRepresentatives F q p w →
    (∀ i, IsParabolicSubgroup (f i ≫ p)) →
    (∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU' i)) →
    (∀ i, IsParabolicSubgroup (g' i ≫ q)) →
    (∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iV' i)) →
    (∀ i, IsGeometricLemmaDatum p iU q iV (f i) (g' i) (w i)) →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    let Ua' := fun i => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU' i ≫ f i ≫ p))
    let Va' := fun i => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV' i ≫ g' i ≫ q))
    ∀ (jU : Ua →* E) (jV : Va →* E) (jU' : ∀ i, Ua' i →* E) (jV' : ∀ i, Va' i →* E),
      IsUnipotentLift π σ Ua jU → IsUnipotentLift π σ Va jV →
      (∀ i, IsUnipotentLift π σ (Ua' i) (jU' i)) → (∀ i, IsUnipotentLift π σ (Va' i) (jV' i)) →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : ∀ i, IsIwasawaCompact (f i ≫ p) K) {N : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (φ : E → ℂ),
      Continuous φ → IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
      HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R lam →
      ∀ e : E,
      let integrand := fun i (c : RelativeRationalCosets F (g' i ≫ q) q) =>
        intertwiningIntegrand (hK' i) π σ (iU' i) (iV' i ≫ g' i ≫ q) (jV' i) (w i)
          (coverSubgroupConstantTerm (iU' i ≫ f i ≫ p) (jU' i) φ) (parameterRestrict (f i) lam)
          (rationalImageLift q σ c.out * e)
      let measure := fun i => intertwiningMeasure F (f i ≫ p) (iU' i) (iV' i ≫ g' i ≫ q)
        (innerAdelicPoint F G (w i))
      (∀ i c, Integrable (integrand i c) (measure i)) ∧
      (∀ i, Summable fun c => ∫ x, integrand i c x ∂measure i) ∧
      coverSubgroupConstantTerm (iV ≫ q) jV (eisensteinSeries hK π σ φ lam) e =
        ∑ i, ∑' c : RelativeRationalCosets F (g' i ≫ q) q, ∫ x, integrand i c x ∂measure i

theorem coverEisensteinConstantTerm : CoverEisensteinConstantTermStatement.{u, v} := by
  intro F _ _ G P M U Q V A _ _ _ _ _ p _ iU l a r _ _ _ hA hT q iV _ I _ w P' U' Q' V' _ _ _
    f iU' g' iV' _ _ _ hG hU hQ hV hw hP' hU' hQ' hV' hdat E _ _ _ π σ hπ hσ Ua Va Ua' Va'
    jU jV jU' jV' hjU hjV hjU' hjV' K hK hK' N rho φ hφc hφinv hφgrowth
  classical
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
      (SubgroupFunctor.range (iV ≫ q))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q)
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  obtain ⟨R, hR⟩ := coverConstantTermOrbitBound F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφinv hφgrowth
  refine ⟨R, fun lam hlam e => ?_⟩
  intro integrand measure
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ :=
    hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦP (z : rationalSubgroup F G) (hz : z.val ∈ rationalImage F p) (x : E) :
      Φ (σ z * x) = Φ x :=
    parameterTwist_rational_mul hK hσ hjU hφinv r.isCompatible.levi hU lam z hz x
  have hΦU (n : Ua) (x : E) : Φ (jU n * x) = Φ x :=
    parameterTwist_unipotent_mul hK hjU hφinv hU.1.isUnipotent lam n x
  have hΦR (i : I) (z : Ua' i) (hz : z.val ∈ rationalSubgroup F G) (x : E) :
      Φ (σ ⟨z.val, hz⟩ * x) = Φ x := by
    apply hΦP
    have h : z ∈ AdelicSubgroupPoints.rationalSubgroup F G
        (SubgroupFunctor.range (iU' i ≫ f i ≫ p)) := by
      rw [rationalSubgroup_range_eq_latticeOf _ (inferInstance :
        IsClosedImmersion (iU' i ≫ f i ≫ p).hom.hom.left)]
      exact hz
    have hp := (mem_rationalSubgroup_range_iff _ _).mp h
    exact rationalImage_comp_le (iU' i ≫ f i) p (by simpa only [Category.assoc] using hp)
  obtain ⟨B, hB, hsum⟩ := hR lam hlam V (iV ≫ q) jV hjV e
  obtain ⟨hfin, hsumI, hCT⟩ := coverConstantTermBruhat F G P Q V p q iV hV I w hw
    (fun i => rationalImage F (g' i ≫ q)) (fun i => (hdat i).rationalImage_right)
    E π σ hπ hσ jV hjV Φ hΦc hΦP e B hB hsum
  have hfactor (i : I) (x : E) :
      coverSubgroupConstantTerm (iU' i ≫ f i ≫ p) (jU' i) Φ x =
        coverSubgroupConstantTerm (iU' i ≫ f i ≫ p) (jU' i) φ x * hK.heightPower lam (π x) := by
    unfold coverSubgroupConstantTerm
    rw [← integral_mul_const]
    congr 1
    funext y
    let n : Ua' i := Quotient.out y
    change Φ (jU' i n * x) = φ (jU' i n * x) * hK.heightPower lam (π x)
    simp only [Φ, parameterTwist, map_mul, (hjU' i).lift n]
    obtain ⟨z, hz⟩ := n.property
    change map F (U' i) G (iU' i ≫ f i ≫ p) z = n.val at hz
    have hpower := hK.heightPower_unipotent_mul (hU' i).1.isUnipotent (iU' i ≫ f i) lam z (π x)
    rw [Category.assoc] at hpower
    rw [← hz, hpower]
  have htwist (i : I) (c : RelativeRationalCosets F (g' i ≫ q) q) :
      integrand i c = fun x =>
        coverSubgroupConstantTerm (iU' i ≫ f i ≫ p) (jU' i) Φ
          ((σ (rationalInnerPoint F G (w i)))⁻¹ * jV' i (Quotient.out x) *
            (rationalImageLift q σ c.out * e)) := by
    funext x
    simp only [integrand, intertwiningIntegrand, parameterTwist, hfactor, hK.heightPower_restrict]
    rfl
  have hident (i : I) (c : RelativeRationalCosets F (g' i ≫ q) q) :
      Integrable (integrand i c) (measure i) ∧
      ∫ x, integrand i c x ∂measure i =
        ∫ x, coverStabilizerIntegrand p (iV ≫ q) σ jV (w i) Φ (rationalImageLift q σ c.out * e) x
          ∂stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G (w i)) := by
    rw [htwist]
    have hS := unfoldingSubgroupStructure_of_datum F p iU q iV (w i) (f i) (iU' i) (g' i) (iV' i)
      hG r.isCompatible.parabolic hU hQ hV (hP' i) (hU' i) (hQ' i) (hV' i) (hdat i)
    exact coverGeometricUnfolding F G P U Q V (P' i) (U' i) (Q' i) (V' i) p iU q iV
      (w i) (f i) (iU' i) (g' i) (iV' i) hU hV (hU' i) (hV' i) hS E π σ hπ hσ
      jU jV (jU' i) (jV' i) hjU hjV (hjU' i) (hjV' i) Φ hΦc hΦU (hΦR i)
      (rationalImageLift q σ c.out * e) (hfin i c)
  have heq (i : I) (c : RelativeRationalCosets F (g' i ≫ q) q) := (hident i c).2
  refine ⟨fun i c => (hident i c).1, fun i => ?_, ?_⟩
  · simp only [heq]
    exact hsumI i
  · simp only [heq]
    exact hCT

end Langlands.Covering.CentralCover
