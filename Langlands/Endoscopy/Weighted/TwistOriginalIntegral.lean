import Langlands.Endoscopy.Weighted.TwistExpansion
import Langlands.Endoscopy.Weighted.TwistOriginalDiscriminant
import Langlands.Endoscopy.Weighted.TwistOriginalHeight
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof

/-! # The original twisted integral in the coordinates of descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{u,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,u,w',u} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {V : TwistedUnit Q.R.space} {E : TwistChart U V} {R : ClassChart B₀ y x}

open Plancherel
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem normalized_orbit_eq {I : Subgroup Q.R.G} (n n' : OrbitMeasure Q.R.measure.μ I)
    (h : CompactUnit n.dh) (h' : CompactUnit n'.dh) : n = n' := by
  have := Q.top.t2
  have := Q.top.lc
  have := Q.top.sc
  have : SecondCountableTopology I :=
    n.closed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace I := n.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hm := (measurePreserving_of_largestCompact (ContinuousMulEquiv.refl I) n.dh n'.dh h h').map_eq
  change Measure.map id n.dh = n'.dh at hm
  rw [Measure.map_id] at hm
  rcases n with ⟨hc, m, ν, hν⟩
  rcases n' with ⟨_, m', ν', hν'⟩
  change m = m' at hm
  subst m'
  cases hν.unique hc hν'
  rfl

variable [IsAffineHom M.X.hom]

/-- Regular integral presentation at an original group representative. The
ambient model fixes the weight and differential. The formula is required
on the locus where the character and weight descend to the quotient. -/
structure OriginalIntegral (T : TwistedLeviModel B U m₀) (E : TwistChart U V)
    (ω : Q.R.G →* ℂˣ) {W₀ : Type w'} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
    [FiniteDimensional ℝ W₀] {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    {i₀ : A₀.toGrp ⟶ G} {R₀ : Finset W₀} {Rr : RootRealization i₀ R₀}
    (V₁ : LeviTorus Rr m₀ T.δ.hom T.leviAction) (r : Q.Rep q) where
  orbit : OrbitMeasure Q.R.measure.μ ((Q.sums q).connected r)
  unit : CompactUnit orbit.dh
  formula : letI := Q.top.topX
    ∀ (ht : ∀ t : (Q.sums q).connected r, ω t = 1)
      (hl : ∀ t : (Q.sums q).connected r, ∀ g,
        T.originalWeight V₁ (E.ambient.symm (t.val * g)) = T.originalWeight V₁ (E.ambient.symm g))
      (f : Q.R.X → ℂ), IsLocallyConstant f → HasCompactSupport f →
      let φ := twistedIntegrand Q.R.space ((Q.sums q).δ r) ((Q.sums q).connected r)
        ((Q.sums q).le_full r) ω ht f (fun g => T.originalWeight V₁ (E.ambient.symm g)) hl
      Integrable φ orbit.ν ∧ Q.R.J Q.R.measure.μ f (Q.A.eval (Q.index q r)) =
        T.discriminantAt (E.space.symm ((Q.sums q).δ r)) * ∫ p, φ p ∂orbit.ν

variable {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel}
  {Y : JordanPointWithInclusions S E R}

/-- Compare the ambient presentation with every normalized orbit pair used
for descent, before restricting the test function to the twisted unit. -/
theorem TwistLevel.evaluation_of_original (K : TwistLevel Y) (Z : A.CoverCells D)
    (D₁ : OriginalIntegral T E B₀.ω A.V' (S.label ⟨y,x⟩)) (O : OrbitPair S E R)
    (hu : CompactUnit O.original.dh) : K.Evaluation Z O := by
  let := Q.top.topX
  intro f hf hc
  have hl : ∀ t : S.original ⟨y,x⟩, ∀ g : Q.R.G,
      T.originalWeight A.V' (E.ambient.symm (t.val * g)) = T.originalWeight A.V' (E.ambient.symm g) := by
    intro t g
    rw [Z.originalWeight_eq, Z.originalWeight_eq]
    exact K.left Z _ (ClassDescent.UnitData.original_mem t) g
  have he := D₁.formula K.trivial hl f hf hc
  have hw : (fun g => T.originalWeight A.V' (E.ambient.symm g)) = Level.weight Z E :=
    funext fun g => Z.originalWeight_eq _
  have hi : twistedIntegrand Q.R.space ((Q.sums q).δ (S.label ⟨y,x⟩)) (S.original ⟨y,x⟩)
      ((Q.sums q).le_full _) B₀.ω K.trivial f (fun g => T.originalWeight A.V' (E.ambient.symm g)) hl =
      K.integrand Z f := by
    funext p
    induction p using Quotient.inductionOn with
    | _ g =>
      exact congrArg (fun z => f (Q.R.space.conj g ((Q.sums q).δ (S.label ⟨y,x⟩))) *
        (B₀.ω g : ℂ) * z) (congrFun hw g)
  dsimp only at he
  rw [hi, normalized_orbit_eq D₁.orbit O.original D₁.unit hu, Y.original_discriminant] at he
  exact he

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
