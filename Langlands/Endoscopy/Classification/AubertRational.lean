import Langlands.Endoscopy.Classification.AubertRow
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Rational orbital integrals as measured principal orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open Langlands.GroupScheme SimultaneousTransfer QuotientIntegration HarmonicAnalysis
open Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Rational points with the given ambient Haar measure and the whole group open. -/
abbrev group (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] : LocalGroup.{u} where
  X := rationalPoints G
  td := rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  haar := dg
  identity := ⊤

variable {α : G ≅ G} (D : Source α)

private theorem full_integrable {A : Type u} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (B : TwistedSpace A A) (hB : B.IsTopological)
    (p : A) (H : Subgroup A) (h : H ≤ B.centralizer p)
    (hcomm : ∀ z ∈ B.centralizer p, ∀ a ∈ H, Commute z a)
    (dg : Measure A) [dg.IsHaarMeasure] (m : OrbitMeasure dg H)
    (n : OrbitMeasure dg (B.centralizer p)) (c : Components h m n) (f : SchwartzBruhat A)
    (hν : Integrable (weightedOrbit B p h 1 f) m.ν) :
    Integrable (weightedOrbit B p le_rfl 1 f) n.ν := by
  let Z := B.centralizer p
  have hz : Z ≤ (1 : A →* ℂˣ).ker := fun _ _ => rfl
  have hconj : Continuous (fun x => B.conj x p) :=
    hB.continuous_right.comp
      ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
  have hcont : Continuous (weightedOrbit B p le_rfl 1 f) := by
    apply (leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff.mpr
    rw [weightedOrbit, dite_eq_left hz]
    exact (continuous_const (y := (1 : ℂ))).mul ((SchwartzBruhat.continuous f).comp hconj)
  have hpull : weightedOrbit B p (h) 1 f =
      weightedOrbit B p le_rfl 1 f ∘ leftQuotientProjection (h) := by
    rw [weightedOrbit, dite_eq_left ((h).trans hz), weightedOrbit, dite_eq_left hz]
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have hmap := (centralizerIndex B hB p H h hcomm dg m n ⟨c⟩).1
  rw [hpull] at hν
  have hi := (integrable_map_measure hcont.aestronglyMeasurable
    (continuous_leftQuotientProjection h).measurable.aemeasurable).mpr hν
  have : Finite (LeftQuotient (H.subgroupOf Z)) := c.finite
  have : Nonempty (LeftQuotient (H.subgroupOf Z)) := ⟨leftQuotientMap _ 1⟩
  have hpos : (componentIndex H Z : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hmap, integrable_smul_measure hpos (ENNReal.natCast_ne_top _)] at hi
  exact hi

/-- Convergence on the full quotient follows from convergence on the neutral
quotient by the component index formula. -/
theorem full_converges (hω : D.ω = 1) (h : D.Converges) (p : Regular α)
    (f : SchwartzBruhat (rationalPoints G)) :
    Integrable (weightedOrbit (rationalTwist α) p.val le_rfl 1 f) (D.full p).ν := by
  have hν := h p f
  rw [hω] at hν
  exact full_integrable _ (rationalTwist_isTopological α) p.val _ (D.le p)
    (fun _ hz _ ha => (D.model p).commute hz (D.le p ha)) D.dg (D.neutral p) (D.full p)
    (D.components p) f hν

variable [IsAffineHom G.X.hom] [CharZero F]

/-- A rational point with its full twisted centralizer, keeping the
square root of the absolute moving determinant as the positive multiplier. -/
def source (hω : D.ω = 1) (h : D.Converges) :
    Regular α ↪ Orbit (group D.dg) (rationalPoints.mapEquiv α) where
  toFun p := {
    point := p.val
    measure := D.full p
    discriminant := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (movingDet (adjointDifferential α p.val)))
    positive := Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos
      ((D.model p).semisimple.movingDet_ne_zero D.reductive D.finiteOrder))
    integrable := full_converges D hω h p }
  inj' _ _ he := Subtype.ext (congrArg Orbit.point he)

set_option maxHeartbeats 1000000 in
theorem source_value (hω : D.ω = 1) (h : D.Converges) (p : Regular α)
    (f : SchwartzBruhat (rationalPoints G)) : (source D hω h p).value f =
      (D.index p : ℂ)⁻¹ * D.normalized h p f := by
  rw [D.inv_index_mul_normalized centralizerIndex, Source.fullIntegral, hω]
  rfl

section Ordinary
variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] {E : Auxiliary (Iso.refl H) (Iso.refl H)} (S : Stable E)

/-- The ordinary chart has trivial auxiliary projection and character.
The centralizer in the stable measure is the whole rational stabilizer. -/
structure Ordinary : Prop where
  project : ∀ x, E.project x = x
  character : S.χ = 1
  full : ∀ p, neutralPoints (S.projection p).i =
    (TwistedSpace.ofAut (1 : MulAut (rationalPoints H))).centralizer p.val

variable {S} (o : Ordinary S)

/-- Read a Schwartz–Bruhat function as a test in the trivial extension. -/
def test (f : SchwartzBruhat (rationalPoints H)) : E.testSpace S.χ := by
  refine ⟨f, f.locallyConstant, ?_, tsupport (f : rationalPoints H → ℂ), f.hasCompactSupport, ?_⟩
  · intro c x
    have hc : E.includeCenter c ∈ E.project.ker := by
      rw [S.action.kernel]
      exact ⟨c,rfl⟩
    have he : E.includeCenter c = 1 := (o.project _).symm.trans hc
    rw [he, one_mul, o.character]
    exact (one_mul _).symm
  · intro x hx
    rw [o.project]
    exact subset_tsupport _ hx

omit [CharZero F] in
private theorem restriction (p : Regular (Iso.refl H)) (f : SchwartzBruhat (rationalPoints H)) :
    E.restriction S.χ S.action p (S.projection p) (test o f) =
      weightedOrbit (TwistedSpace.ofAut (1 : MulAut (rationalPoints H))) p.val (o.full p).le 1 f := by
  have hz : neutralPoints (S.projection p).i ≤ (1 : rationalPoints H →* ℂˣ).ker := fun _ _ => rfl
  rw [weightedOrbit, dite_eq_left hz]
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change f (S.action.act x p.val) = 1 * f ((rationalTwist (Iso.refl H)).conj x p.val)
    have h := S.action.lifted x p.val
    rw [o.project] at h
    rw [one_mul, h]

private theorem full_cast {A : Type u} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]
    (p : A) (U : Subgroup A) (h : U = (TwistedSpace.ofAut (1 : MulAut A)).centralizer p)
    {dg : Measure A} (m : OrbitMeasure dg U) (f : A → ℂ)
    (hi : Integrable (weightedOrbit (TwistedSpace.ofAut (1 : MulAut A)) p h.le 1 f) m.ν) :
    let n : OrbitMeasure dg ((TwistedSpace.ofAut (1 : MulAut A)).centralizer p) := h ▸ m
    Integrable (weightedOrbit (TwistedSpace.ofAut (1 : MulAut A)) p le_rfl 1 f) n.ν ∧
      orbital (TwistedSpace.ofAut (1 : MulAut A)) p le_rfl n 1 f =
        orbital (TwistedSpace.ofAut (1 : MulAut A)) p h.le m 1 f := by
  subst U
  exact ⟨hi,rfl⟩

variable [IsAffineHom H.X.hom]

set_option maxHeartbeats 1200000 in
/-- Ordinary orbit at a regular representative of a stable class. -/
def target (k : S.Converges) : Regular (Iso.refl H) ↪ Orbit (group S.dg) 1 where
  toFun p := {
    point := p.val
    measure := (o.full p) ▸ S.measures p
    discriminant := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (movingDet (adjointDifferential (Iso.refl H) (E.project p.val))))
    positive := (Real.sqrt_nonneg _).lt_of_ne (Ne.symm
      (Complex.ofReal_ne_zero.mp (E.discriminant_ne_zero p)))
    integrable := fun f => by
      have h := k p (test o f)
      rw [restriction] at h
      exact (full_cast p.val _ (o.full p) (S.measures p) _ h).1 }
  inj' _ _ he := Subtype.ext (congrArg Orbit.point he)

set_option maxHeartbeats 1200000 in
theorem target_value (k : S.Converges) (p : Regular (Iso.refl H))
    (f : SchwartzBruhat (rationalPoints H)) : (target o k p).value f = S.normalized k p (test o f) := by
  have h := k p (test o f)
  rw [restriction] at h
  have eq := (full_cast p.val _ (o.full p) (S.measures p) _ h).2
  change _ = sqrtDiscriminant (Iso.refl H) (E.project p.val) *
    ∫ q, E.restriction S.χ S.action p (S.projection p) (test o f) q ∂(S.measures p).ν
  rw [restriction]
  exact congrArg (sqrtDiscriminant (Iso.refl H) (E.project p.val) * ·) eq

end Ordinary

end Langlands.Endoscopy.Classification.PrincipalCuts.Rational
