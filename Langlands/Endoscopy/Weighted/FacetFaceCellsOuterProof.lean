import Langlands.Endoscopy.Weighted.FacetLowerSum
import Langlands.Endoscopy.Weighted.FacetFaceCellsOuter
import Langlands.Endoscopy.Weighted.FacetDoubleCosets
import Langlands.Endoscopy.Weighted.FacetTranslatedLaw
import Langlands.Endoscopy.Weighted.FacetLeviFixes
import Langlands.Endoscopy.Weighted.FacetFaceLevi
import Langlands.Endoscopy.Weighted.FacetLeviSlice
import Langlands.Endoscopy.Weighted.FacetPairedReduction
import Langlands.Endoscopy.Weighted.FacetLeviMass
import Langlands.Endoscopy.Weighted.LeadingFaceProjection
import Langlands.Endoscopy.Weighted.FacetRadicalIntegralProof

/-! # The cell decomposition of the inner face terms, from the cell data

`FaceCellsOuterStatement` follows from the statements on the double cosets, the translated law,
the Levi fixers, the faces in the Levi, the common reductions, the radical measures, the Levi masses,
the height laws, the nested parabolics and the slices in the Levi. See
`FacetFaceCellsOuterProof.md`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

private theorem map_comp_point {F : Type u} [Field F] {G H K : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ K) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- **The cell decomposition of the inner face terms** (Waldspurger 2009, §5.3, proof of
Lemme 5.1, steps (3)–(9)), from the statements it uses: the paired double cosets
(`DoubleCosetsStatement`), the translated law (`TranslatedLawStatement`), the Levi fixers
(`LeviFixesStatement`), the faces in the Levi (`FaceLeviStatement`), the common reductions
(`CommonReductionStatement`), the radical measures (`RadicalMeasureStatement`), the Levi masses
(`LeviMassStatement`), the height laws (`HeightLawStatement`), the nested parabolics
(`NestedParabolicStatement`) and, for the slices in the Levi, `LeviParabolicsStatement`,
`LeviBaseStatement`, `SubsystemTransportStatement` and `SubsystemLatticeStatement`. -/
theorem faceCells_of_reductions (hD : DoubleCosetsStatement.{i,x,y,r,u,u',w})
    (hTL : TranslatedLawStatement.{i,x,y,r,u,u',w})
    (hF : LeviFixesStatement.{i,x,y,r,u,w}) (hF' : LeviFixesStatement.{i,x,y,r,u',w})
    (hFL : FaceLeviStatement.{i,x,y,r,u,w}) (hFL' : FaceLeviStatement.{i,x,y,r,u',w})
    (hR : CommonReductionStatement.{i,x,y,r,u,u'})
    (hRM : RadicalMeasureStatement.{i,x,y,r,u,u',w})
    (hLM : LeviMassStatement.{i,x,y,r,u,u',w}) (hH : HeightLawStatement.{i,x,y,r,u,u',w})
    (hN : NestedParabolicStatement.{i,x,y,r,u,w}) (hN' : NestedParabolicStatement.{i,x,y,r,u',w})
    (hP : LeviParabolicsStatement.{i,x,y,r,u,w}) (hP' : LeviParabolicsStatement.{i,x,y,r,u',w})
    (hB : LeviBaseStatement.{i,x,y,r,u}) (hB' : LeviBaseStatement.{i,x,y,r,u'})
    (hT : SubsystemTransportStatement.{i,x,y,r,u})
    (hT' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hL : SubsystemLatticeStatement.{i,x,y,r,u})
    (hL' : SubsystemLatticeStatement.{i,x,y,r,u'}) :
    FaceCellsOuterStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t s v₀ v d N
    hgood hrank he₀ h₀₀ hv₀ hfin₀ he h₀ hv hfin hfins Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' J J' L L' U U' i i'
    ψ b a Q Q' hS hS' j
  classical
  -- the transport of the Levi
  have hsI : s.Invariant e := L.restriction.invariant he
  have hs₀ : s.Position v₀ := L.restriction.position h₀
  have hsv : s.Position v := L.restriction.position hv
  have hTsub : (a j).levi ⊆ T := (a j).proper.subset
  -- a common compact of the Levi
  obtain ⟨Z₁, ⟨U₁⟩, ⟨U₁'⟩⟩ := L.exists_paired_at_of_reductions L' hR hgood hrank hv
  -- the parabolic `Q j ∩ L` of the Levi
  obtain ⟨-, hFL2, -⟩ := hFL hgood hrank he h₀ L
  obtain ⟨J₂, hw, hv2, hq3⟩ := hFL2 (Q j) hTsub
  obtain ⟨-, hFL2', -⟩ := hFL' hgood hrank he h₀ L'
  obtain ⟨J₂', hw', hv2', hq3'⟩ := hFL2' (Q' j) hTsub
  -- the inclusions of the Levi compact
  let j₁ : U₁.Inclusion U := L.inclusion U U₁ fun x => (hF hgood hrank he h₀ hv J x).mp
  let j₁' : U₁'.Inclusion U' := L'.inclusion U' U₁' fun x => (hF' hgood hrank he h₀ hv J' x).mp
  -- the cells
  obtain ⟨-, -, nc, a', r, r', hC, hC'⟩ := hD hgood hrank he₀ h₀₀ hv₀ hsI hs₀ hsv J₂ J₂' U₁ U₁'
    (j₁.trans i) (j₁'.trans i')
  -- the slices of `J₂` at the targets
  have hsl := fun c => Inherited.Parabolic.exists_paired_slices hP hP' hB hB' hT hT' hL hL' hgood
    hrank hsI hs₀ (a' c).position J₂ J₂' d
  choose s₂ hsl using hsl
  have : ∀ c q, Finite (s.grade (a' c).target q) := fun c q => finiteGrade s _ q
  have : ∀ c, Finite ((s₂ c).grade (a' c).target d) := fun c => finiteGrade _ _ d
  -- the radical measures
  have hrm := fun c => hRM (d := d) hgood hrank hsI hs₀ (a' c).position (r c).moved (r' c).moved
    J₂ J₂'
  choose w cc hw0 hrest using hrm
  have hw₀ : ∀ c, ∀ x : (a j).levi, w c (D.datum.root x) = 0 :=
    fun c x => (hw0 c ⟨x.val, hTsub x.property⟩).mpr x.property
  -- the heights
  have hq : ∀ p ∈ (rationalPoints.map J₂.Q.p).range, ∀ g g' : rationalPoints Y.C.G,
      (Q j).heightVector (rationalPoints.map J.l p * g) -
          (Q j).heightVector (rationalPoints.map J.l p * g') =
        (Q j).heightVector g - (Q j).heightVector g' := by
    rintro _ ⟨b', rfl⟩ g g'
    apply Subtype.ext
    simp only [Submodule.coe_sub, hq3]
    abel
  have hq' : ∀ p ∈ (rationalPoints.map J₂'.Q.p).range, ∀ g g' : rationalPoints Y'.C.G,
      (Q' j).heightVector (rationalPoints.map J'.l p * g) -
          (Q' j).heightVector (rationalPoints.map J'.l p * g') =
        (Q' j).heightVector g - (Q' j).heightVector g' := by
    rintro _ ⟨b', rfl⟩ g g'
    apply Subtype.ext
    simp only [Submodule.coe_sub, hq3']
    abel
  have hp : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T ((Q j).heightVector x) :=
    (hN (Q j) J he hTsub (a j).sub).2
  have hp' : ∀ x, J'.heightVector x =
      t.heightProjection e (a j).levi T ((Q' j).heightVector x) :=
    (hN' (Q' j) J' he hTsub (a j).sub).2
  have hn : ∀ x, J.L.Fixes v₀ x → Y.C.Fixes v₀ (rationalPoints.map J.l x) :=
    fun x => (hF hgood hrank he h₀ h₀ J x).mp
  have hn' : ∀ x, J'.L.Fixes v₀ x → Y'.C.Fixes v₀ (rationalPoints.map J'.l x) :=
    fun x => (hF' hgood hrank he h₀ h₀ J' x).mp
  -- the translated kernel tests agree
  let Φ : Fin nc → t.flat e (a j).levi → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ := fun c =>
    (Q j).translatedKernelTest U i (t.heightProjection e (a j).levi T) ((a j).kernel t e) ψ
      (rationalPoints.map J.l (r c).n) (j₁.trans i).transport
  have hΦ' : ∀ c, Φ c = (Q' j).translatedKernelTest U' i' (t.heightProjection e (a j).levi T)
      ((a j).kernel t e) ψ (rationalPoints.map J'.l (r' c).n) (j₁'.trans i').transport := by
    intro c
    have hint : rationalPoints.map J.l (r c).n ∈ Y.base.model.integralPoints :=
      (Y.base.points _).mpr (hn _ ((L.points _).mp (r c).integral))
    have hint' : rationalPoints.map J'.l (r' c).n ∈ Y'.base.model.integralPoints :=
      (Y'.base.points _).mpr (hn' _ ((L'.points _).mp (r' c).integral))
    have hg : Chart.GradedMotion Y₀.f v (a' c).target
        (rationalPoints.map i.j (rationalPoints.map J.l (r c).n)) (a' c).outerMove := by
      have h := (r c).outerGraded
      rwa [show (j₁.trans i).j = J.l ≫ i.j from rfl, map_comp_point] at h
    have hg' : Chart.GradedMotion Y₀'.f v (a' c).target
        (rationalPoints.map i'.j (rationalPoints.map J'.l (r' c).n)) (a' c).outerMove := by
      have h := (r' c).outerGraded
      rwa [show (j₁'.trans i').j = J'.l ≫ i'.j from rfl, map_comp_point] at h
    exact (Q j).translatedKernelTest_eq U i _ _ ψ _ (Q' j) U' i' _ (j₁.trans i).transport
      (hTL hgood hrank he₀ h₀₀ hv₀ (a' c).outerPosition hfin₀ he h₀ hv
        (i.transport.position (a' c).outerPosition) hfin U U' i i' (hL i.restricts Y₀.f Y.f)
        (hL' i'.restricts Y₀'.f Y'.f) (Q j) (Q' j) (a' c).outerMove _ _ hint hint' hg hg')
  -- the coefficients agree
  let κ : Fin nc → ℂ := fun c => (((r c).moved.volume / J₂.leviMass U₁ (r c).n : ℝ) : ℂ)
  have hκ' : κ = fun c => (((r' c).moved.volume / J₂'.leviMass U₁' (r' c).n : ℝ) : ℂ) := by
    funext c
    have h1 := J₂.leviMass_moves (U₁.moves_of_graded (r c).moved (r c).integral (r c).graded d
      (fun _ => (0 : ℂ)))
    have h2 := J₂'.leviMass_moves (U₁'.moves_of_graded (r' c).moved (r' c).integral
      (r' c).graded d (fun _ => (0 : ℂ)))
    simp only [κ, h1, h2, hLM hgood hrank hsI hs₀ (a' c).position (r c).moved (r' c).moved J₂ J₂']
    congr 2
    exact (hH (T := (a j).levi) (q := (a j).roots ∩ T) hgood hrank hsI hs₀ (a' c).position
      (finiteGrade s (a' c).target d) (r c).moved (r' c).moved).1
  -- the tests
  let ψ₂ : ∀ c, s.flat e (a j).levi → Equiv.Perm (t₀.grade (a' c).target d) →
      (s₂ c).grade (a' c).target d → ℂ := fun c H σ' =>
    s.radicalTest (s₂ c) J₂.sub (w c) (a' c).target d (cc c)
      (Φ c (L.restriction.liftFlat H) (((a' c).outerMove d).toEquiv.symm.permCongr σ') ∘
        ((a' c).move d).symm)
  refine ⟨nc, fun _ => (a j).roots ∩ T, fun c => (a' c).target, s₂, fun c => (a' c).residual,
    fun c => (a' c).outerResidual, ψ₂, κ, fun c => (a' c).position,
    fun c => finiteGrade _ _ _, fun c => finiteGrade _ _ _, fun c => (a' c).outerPosition,
    fun c => finiteGrade _ _ _, fun ht c => (a' c).admissible d (L.restriction.admissible ht),
    ⟨fun _ => J₂, fun c => (hsl c).1.some, fun c => (r c).moved, fun c => (r c).outerMoved,
      fun c => (r c).inclusion, ?_⟩,
    ⟨fun _ => J₂', fun c => (hsl c).2.some, fun c => (r' c).moved, fun c => (r' c).outerMoved,
      fun c => (r' c).inclusion, ?_⟩⟩
  · exact L.exists_sum_slices Q radicalIntegral U i ψ j J.sub J₂ hw hv2 hq hp j₁ (fun _ => rfl)
      (hL (j₁.trans i).restricts Y₀.f L.inherited.f) hn hC (fun c => (hsl c).1.some)
      (fun c => (hrest c).2.1.some) hw₀ Φ (fun _ => rfl) κ rfl ψ₂ rfl
  · exact L'.exists_sum_slices Q' radicalIntegral U' i' ψ j J'.sub J₂' hw' hv2' hq' hp' j₁'
      (fun _ => rfl) (hL' (j₁'.trans i').restricts Y₀'.f L'.inherited.f) hn' hC'
      (fun c => (hsl c).2.some) (fun c => (hrest c).2.2.some) hw₀ Φ hΦ' κ hκ' ψ₂ rfl

/-- Specialize the cell decomposition to reductions supplied by common models. -/
theorem faceCells_of (hD : DoubleCosetsStatement.{i,x,y,r,u,u',w})
    (hTL : TranslatedLawStatement.{i,x,y,r,u,u',w})
    (hF : LeviFixesStatement.{i,x,y,r,u,w}) (hF' : LeviFixesStatement.{i,x,y,r,u',w})
    (hFL : FaceLeviStatement.{i,x,y,r,u,w}) (hFL' : FaceLeviStatement.{i,x,y,r,u',w})
    (hM : CommonModelStatement.{i,x,y,r,u,u'})
    (hRM : RadicalMeasureStatement.{i,x,y,r,u,u',w})
    (hLM : LeviMassStatement.{i,x,y,r,u,u',w}) (hH : HeightLawStatement.{i,x,y,r,u,u',w})
    (hN : NestedParabolicStatement.{i,x,y,r,u,w}) (hN' : NestedParabolicStatement.{i,x,y,r,u',w})
    (hP : LeviParabolicsStatement.{i,x,y,r,u,w}) (hP' : LeviParabolicsStatement.{i,x,y,r,u',w})
    (hB : LeviBaseStatement.{i,x,y,r,u}) (hB' : LeviBaseStatement.{i,x,y,r,u'})
    (hT : SubsystemTransportStatement.{i,x,y,r,u})
    (hT' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hL : SubsystemLatticeStatement.{i,x,y,r,u})
    (hL' : SubsystemLatticeStatement.{i,x,y,r,u'}) :
    FaceCellsOuterStatement.{i,x,y,r,u,u',w} :=
  faceCells_of_reductions hD hTL hF hF' hFL hFL' hM.reductions hRM hLM hH hN hN' hP hP'
    hB hB' hT hT' hL hL'

end Langlands.Endoscopy.Weighted.Facet
