import Langlands.Endoscopy.Weighted.StabilizerConjugation
import Langlands.Endoscopy.Nonstandard.UnitRealizationSteps
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # The positive class sum at the full Levi subset

At the full Levi subset the relative flat is zero, so every Arthur weight of a local Lie family
equals one and the weighted class sum is a plain sum of orbital integrals. If the class points
represent the rational orbits in a stable toral class exactly once, this sum, weighted by the masses
of the positive parts of the stabilizers, agrees with the positive sum of any other family of
representatives, for the ambient Haar measure of mass one on the integral points.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure MulAction Filter
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped Topology NNReal ENNReal ValuativeRel

namespace Langlands.Endoscopy.Weighted.FullLevi

section Weight

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On the zero subspace the projected hull of a nonempty family has volume one. -/
theorem pairedProjectedWeight_of_eq_bot (U : Submodule ℝ V) (hU : U = ⊥) {I : Type*} [Finite I]
    [Nonempty I] (y : I → V) : pairedProjectedWeight U y = 1 := by
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  have hs : Subsingleton U := Submodule.subsingleton_iff_eq_bot.mpr hU
  unfold pairedProjectedWeight arthurWeight
  obtain ⟨i⟩ := ‹Nonempty I›
  have hc : convexHull ℝ (Set.range fun i => U.orthogonalProjectionOnto (y i)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    rw [Subsingleton.elim z (U.orthogonalProjectionOnto (y i))]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hp : parallelepiped (stdOrthonormalBasis ℝ U) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    rw [Subsingleton.elim z 0]
    exact (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  rw [hc, Measure.real, ← hp, (stdOrthonormalBasis ℝ U).volume_parallelepiped]
  rfl

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type*} [Group Γ] [Finite Γ] {D : Nonstandard.BasedDatum} {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut}

/-- At the full Levi subset every Arthur weight of a local Lie family equals one. -/
theorem arthurWeight_eq_one {C : LocalLevi π ρ Set.univ} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (b : RegularParameter π ρ Set.univ) (c : LeviClasses (U.y b))
    (q : LeftQuotient (MulAction.stabilizer (U.family.data b).G ((U.family.data b).point c))) :
    arthurWeight (U.family.data b).μ ((U.family.data b).Y c q) = 1 := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [U.weight b c g]
    exact pairedProjectedWeight_of_eq_bot _ (Submodule.inf_orthogonal_eq_bot _) _

end Weight

section Representatives

variable {R : Type*} [Group R] {L : Type*} [MulAction R L] {S : Set L} {C ι : Type*}
  {P : C → L} {Q : ι → L}

/-- The representative of the second family in the orbit of a point of the first. -/
def repsMap (hP : LieOrbitRepresentatives R S P) (hQ : LieOrbitRepresentatives R S Q) (c : C) :
    ι :=
  (hQ.covers (P c) (hP.mem c)).choose

theorem mem_orbit_repsMap (hP : LieOrbitRepresentatives R S P)
    (hQ : LieOrbitRepresentatives R S Q) (c : C) : P c ∈ orbit R (Q (repsMap hP hQ c)) :=
  (hQ.covers (P c) (hP.mem c)).choose_spec

/-- Two families of representatives of the orbits in one set are indexed by equivalent sets. -/
def repsEquiv (hP : LieOrbitRepresentatives R S P) (hQ : LieOrbitRepresentatives R S Q) :
    C ≃ ι :=
  Equiv.ofBijective (repsMap hP hQ) <| by
    constructor
    · intro c c' h
      have h₁ := mem_orbit_repsMap hP hQ c
      have h₂ := mem_orbit_repsMap hP hQ c'
      rw [← h, ← orbit_eq_iff.mpr h₁] at h₂
      exact hP.separates c c' h₂
    · intro i
      obtain ⟨c, hc⟩ := hP.covers (Q i) (hQ.mem i)
      refine ⟨c, (hQ.separates i _ ?_).symm⟩
      rw [orbit_eq_iff.mpr hc, orbit_eq_iff.mpr (mem_orbit_repsMap hP hQ c)]
      exact mem_orbit_self _

theorem mem_orbit_repsEquiv (hP : LieOrbitRepresentatives R S P)
    (hQ : LieOrbitRepresentatives R S Q) (c : C) : P c ∈ orbit R (Q (repsEquiv hP hQ c)) :=
  mem_orbit_repsMap hP hQ c

end Representatives

section Conjugate

open StabilizerConjugation

variable {G : Type*} [Group G] {L : Type*} [MulAction G L] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- `positive_orbital_conj` at a point given by an equation. -/
theorem positive_orbital_eq [LocallyCompactSpace G] [SecondCountableTopology G] (a b : L) (x : G)
    (hb : x⁻¹ • a = b)
    [MeasurableSpace (stabilizer G a)] [BorelSpace (stabilizer G a)]
    [MeasurableSpace (stabilizer G b)] [BorelSpace (stabilizer G b)]
    [MeasurableSpace (LeftQuotient (stabilizer G a))] [BorelSpace (LeftQuotient (stabilizer G a))]
    [MeasurableSpace (LeftQuotient (stabilizer G b))] [BorelSpace (LeftQuotient (stabilizer G b))]
    (hHb : IsClosed (stabilizer G b : Set G))
    (μ : Measure G) [IsMulLeftInvariant μ] (p : ℕ)
    (dt : Measure (stabilizer G a)) [IsMulRightInvariant dt] [IsFiniteMeasureOnCompacts dt]
    [dt.IsOpenPosMeasure]
    (dt' : Measure (stabilizer G b)) [IsMulRightInvariant dt']
    [IsFiniteMeasureOnCompacts dt'] [dt'.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (stabilizer G a))) (ν' : Measure (LeftQuotient (stabilizer G b)))
    (hν : IsCompatible (stabilizer G a) μ dt ν) (hν' : IsCompatible (stabilizer G b) μ dt' ν')
    (f : L → ℂ) :
    ((dt' {t | Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)}).toNNReal : ℂ) *
        ActionOrbital.orbitalIntegral G b ν' f =
      ((dt {t | Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)}).toNNReal : ℂ) *
        ActionOrbital.orbitalIntegral G a ν f := by
  subst hb
  exact positive_orbital_conj a x hHb μ p dt dt' ν ν' hν hν' f

end Conjugate

section ClassSum

open Nonstandard Nonstandard.PrescribedDiagrams.Realization RationalLie
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

attribute [local instance] Nonstandard.pointTopology Nonstandard.pointMeasurable
attribute [local instance high] Nonstandard.quotientMeasurable

local instance fullLeviQuotientBorel {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]

/-- A Haar measure giving mass one to the integral points of a model is the normalized one. -/
theorem ambientHaar_eq (A : DiagramPinned F K) (M₁ : IntegralModel ↥𝒪[F] F A.group)
    (dg : AmbientHaar A) (hdg : dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1) :
    letI : IsAffine A.group.X.left := isAffine_of_isAffineHom A.group.X.hom
    dg.val = groupHaar M₁ := by
  let : IsAffine A.group.X.left := isAffine_of_isAffineHom A.group.X.hom
  have : SecondCountableTopology (rationalPoints A.group) :=
    rationalPoint_secondCountableTopology F A.group
  have : LocallyCompactSpace (rationalPoints A.group) :=
    rationalPoint_locallyCompactSpace F A.group
  have : IsTopologicalGroup (rationalPoints A.group) := rationalPoint_isTopologicalGroup F A.group
  have : BorelSpace (rationalPoints A.group) := ⟨rfl⟩
  have := dg.prop
  rw [haarMeasure_unique dg.val (compactUnit M₁)]
  change dg.val (M₁.integralPoints : Set (rationalPoints A.group)) •
    haarMeasure (compactUnit M₁) = groupHaar M₁
  rw [hdg, one_smul]
  rfl

/-- If the class points represent the rational orbits in the stable toral class exactly once and
every Arthur weight equals one, the positive value of the class sum built from the model is the
positive sum of any family of representatives, for the test given by the lattice indicator. -/
theorem positiveValue_ofModel (A : DiagramPinned F K) [IsAffine A.group.X.left]
    [Smooth A.group.X.hom] (M₁ : IntegralModel ↥𝒪[F] F A.group) (dg : AmbientHaar A)
    (hdg : dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1)
    {C : Type} [Finite C] (point : C → A.lie)
    (closed : ∀ c, IsClosed (stabilizer (rationalPoints A.group) (point c) :
      Set (rationalPoints A.group)))
    {I : Type} [Finite I] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (dv : Measure W)
    [dv.IsAddHaarMeasure]
    (Y : ∀ c, LeftQuotient (stabilizer (rationalPoints A.group) (point c)) → I → W)
    (hw : ∀ c q, arthurWeight dv (Y c q) = 1) {X : ToralPoint A.datum K}
    (D : StableFamily dg X)
    (hreps : LieOrbitRepresentatives (rationalPoints A.group) (stableToralClass A.pin X) point)
    (m : (RationalLie.ofModel M₁ point closed dv Y).Measures) (f : LieTest A)
    (hf : f.val = (hyperspecialLattice M₁).indicator 1) :
    (RationalLie.ofModel M₁ point closed dv Y).positiveValue m = positiveSum D f := by
  have : SecondCountableTopology (rationalPoints A.group) :=
    rationalPoint_secondCountableTopology F A.group
  have : LocallyCompactSpace (rationalPoints A.group) :=
    rationalPoint_locallyCompactSpace F A.group
  have : IsTopologicalGroup (rationalPoints A.group) := rationalPoint_isTopologicalGroup F A.group
  have : BorelSpace (rationalPoints A.group) := ⟨rfl⟩
  have hdg' := ambientHaar_eq A M₁ dg hdg
  let := Fintype.ofFinite C
  let e := repsEquiv hreps D.reps
  unfold LieSumData.positiveValue LieSumData.value lieClassSum positiveSum
  refine Fintype.sum_equiv e _ _ fun c => ?_
  obtain ⟨g, hg⟩ := mem_orbit_repsEquiv hreps D.reps c
  have hdisc : lieDiscriminantFactor F (point c) = lieDiscriminantFactor F (D.point (e c)) := by
    rw [← hg]
    unfold lieDiscriminantFactor
    rw [LeviDescentActual.lieDiscriminant_smul_rational]
  have hf' : f.val = ActionOrbital.unitTest (RationalLie.lattice M₁) := hf
  let ν' : Measure (LeftQuotient (stabilizer (rationalPoints A.group) (point c))) := m.ν c
  let dt' : Measure (stabilizer (rationalPoints A.group) (point c)) := m.dt c
  have : dt'.IsHaarMeasure := m.haar c
  have : dt'.IsMulRightInvariant := m.right c
  have : BorelSpace (stabilizer (rationalPoints A.group) (point c)) := Subtype.borelSpace _
  have : BorelSpace (stabilizer (rationalPoints A.group) (D.point (e c))) :=
    Subtype.borelSpace _
  have hν' : IsCompatible (stabilizer (rationalPoints A.group) (point c)) dg.val dt' ν' := by
    rw [hdg']
    exact m.compatible c
  have := (D.measures (e c)).haar
  have := (D.measures (e c)).right
  have := dg.prop
  have key := positive_orbital_eq (D.point (e c)) (point c) g⁻¹ (by rw [inv_inv]; exact hg)
    (closed c) dg.val (ringChar 𝓀[F]) (D.measures (e c)).dt dt' (D.measures (e c)).dq
    ν' (D.measures (e c)).quotient hν' f.val
  have hint : arthurIntegral ν' dv (Y c) (ActionOrbital.orbitFunction
      (rationalPoints A.group) (point c) (ActionOrbital.unitTest (RationalLie.lattice M₁))) =
      ActionOrbital.orbitalIntegral (rationalPoints A.group) (point c) ν' f.val := by
    rw [hf']
    unfold arthurIntegral arthurIntegrand ActionOrbital.orbitalIntegral
    simp only [hw, Complex.ofReal_one, one_mul]
  rw [← hint] at key
  have final : ∀ w d d' o o' t : ℂ, d = d' → w * o = t * o' → w * (d * o) = d' * t * o' := by
    intro w d d' o o' t h₁ h₂
    rw [h₁, mul_left_comm, h₂, mul_assoc]
  exact final _ _ _ _ _ _ (congrArg (fun r : ℝ => (r : ℂ)) hdisc) key

end ClassSum

end Langlands.Endoscopy.Weighted.FullLevi
