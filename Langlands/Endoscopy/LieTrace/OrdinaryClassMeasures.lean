import Langlands.Endoscopy.LieTrace.OrdinaryTorusMeasure
import Langlands.Endoscopy.Weighted.UnweightedClasses
import Langlands.Endoscopy.Nonstandard.FullLeviClassSum

/-! # Quotient measures and rational representatives for ordinary Lie class sums -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel HarmonicAnalysis MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration
open ActionOrbital Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

universe u

section Conjugation

open Weighted.StabilizerConjugation

/-- Under change of representative, the stabilizer mass relative to the
standard measure multiplies the orbital integral for the new representative. -/
theorem orbitalIntegral_compactMass {R L : Type*} [Group R] [MulAction R L]
    [TopologicalSpace R] [IsTopologicalGroup R] [MeasurableSpace R] [BorelSpace R]
    [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
    (a b : L) (g : R) (hb : g⁻¹ • a = b)
    [MeasurableSpace (stabilizer R a)] [BorelSpace (stabilizer R a)]
    [MeasurableSpace (stabilizer R b)] [BorelSpace (stabilizer R b)]
    [MeasurableSpace (LeftQuotient (stabilizer R a))] [BorelSpace (LeftQuotient (stabilizer R a))]
    [MeasurableSpace (LeftQuotient (stabilizer R b))] [BorelSpace (LeftQuotient (stabilizer R b))]
    (hclosed : IsClosed (stabilizer R b : Set R)) (dg : Measure R) [IsMulLeftInvariant dg]
    (dt : Measure (stabilizer R a)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
    (ds : Measure (stabilizer R b)) [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (stabilizer R a))) (ν' : Measure (LeftQuotient (stabilizer R b)))
    (hν : IsCompatible (stabilizer R a) dg dt ν) (hν' : IsCompatible (stabilizer R b) dg ds ν')
    (ht : HasCompactMass dt 1) {r : ℝ≥0} (hs : HasCompactMass ds r) (f : L → ℂ) :
    orbitalIntegral R a ν f = (r : ℂ) * orbitalIntegral R b ν' f := by
  subst b
  have : LocallyCompactSpace (stabilizer R (g⁻¹ • a)) := hclosed.locallyCompactSpace
  have : SecondCountableTopology (stabilizer R (g⁻¹ • a)) :=
    TopologicalSpace.Subtype.secondCountableTopology (stabilizer R (g⁻¹ • a) : Set R)
  let e := StabilizerConjugation.stabilizerConj a g
  let dtm := dt.map e
  have : dtm.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map dt e
  have : dtm.IsMulRightInvariant := isMulRightInvariant_map_conj a g dt
  have hds : ds = r • dtm := hs.eq_smul (ht.map e)
  have hνm := isCompatible_map_conj a g dt dtm dg rfl ν hν
  have h := hνm.smul_eq_smul hclosed hν' (one_smul ℝ≥0 dg).symm hds
  rw [one_smul] at h
  rw [← orbitalIntegral_map_conj a g ν f, ← h]
  unfold orbitalIntegral
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end Conjugation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {Q : Kernel H ψ}
  {S : Set (Space G)} {T : Set (Space H)} {r : ℝ≥0}

/-- A regular locus with a common mass of the largest compact subgroup
in each rational centralizer. -/
def CompactMassOn (P : Kernel G ψ) (S : Set (Space G)) (r : ℝ≥0) : Prop :=
  ∀ x ∈ S, ∃ hx : Regular G x, HasCompactMass (P.measures x hx).dh r

/-- If all pairs between two nonempty loci match with corresponding measures,
there is a common positive mass on both loci. -/
theorem common_compactMassOn [CharZero F] {K : Type u} [Field K] [Algebra F K]
    {C : OrdinaryContext K G G H} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ y ∈ T, ∀ x ∈ S, OrdinaryMeasuresCorrespond C P Q y x) :
    ∃ r : ℝ≥0, 0 < r ∧ CompactMassOn P S r ∧ CompactMassOn Q T r := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hT
  let d := (h y hy x hx).choose
  obtain ⟨r, hr, hq, hp⟩ := (h y hy x hx).compactMass d.target.Y.regular d.X.regular
  refine ⟨r, hr, ?_, ?_⟩
  · intro z hz
    have h' := h y hy z hz
    have hreg := h'.choose.X.regular
    obtain ⟨s, -, hq', hp'⟩ := h'.compactMass d.target.Y.regular hreg
    exact ⟨hreg, hq'.unique hq ▸ hp'⟩
  · intro z hz
    have h' := h z hz x hx
    have hreg := h'.choose.target.Y.regular
    obtain ⟨s, -, hq', hp'⟩ := h'.compactMass hreg d.X.regular
    exact ⟨hreg, hp'.unique hp ▸ hq'⟩

theorem ambient_eq_groupHaar (M : IntegralModel ↥𝒪[F] F G)
    (hdg : P.dg.val (M.integralPoints : Set (rationalPoints G)) = 1) :
    P.dg.val = groupHaar M := by
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := P.dg.prop
  rw [haarMeasure_unique P.dg.val (compactUnit M)]
  change P.dg.val (M.integralPoints : Set (rationalPoints G)) • haarMeasure (compactUnit M) = _
  rw [hdg, one_smul]
  rfl

section Classes

variable [Smooth G.X.hom] {Idx : Type*} [Finite Idx] {point : Idx → Space G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] in
/-- Reindex a finite set of representatives to give the transversal used
in the ordinary transfer equation. -/
theorem nonempty_orbits_of_reps
    (h : LieOrbitRepresentatives (rationalPoints G) S point) : Nonempty (Orbits G S) := by
  let := Fintype.ofFinite Idx
  let e := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx, point ∘ e.symm, fun i => h.mem _, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := h.covers x hx
    exact ⟨e i, by simpa using hi⟩
  · exact fun i j hij => e.symm.injective (h.separates _ _ hij)

/-- A class-by-class comparison with any transversal. The model, unit test,
ambient Haar mass, orbit representatives and coefficients are specified
independently of the quotient measures. -/
theorem CompactMassOn.matchesClasses (hp : CompactMassOn P S r)
    (M : IntegralModel ↥𝒪[F] F G) (hdg : P.dg.val (M.integralPoints : Set (rationalPoints G)) = 1)
    (f : SchwartzBruhat (Space G)) (hf : f.val = (hyperspecialLattice M).indicator 1)
    (hreps : LieOrbitRepresentatives (rationalPoints G) S point)
    (closed : ∀ c, IsClosed (stabilizer (rationalPoints G) (point c) : Set (rationalPoints G)))
    {I W : Type*} [Finite I] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (dv : Measure W) [dv.IsAddHaarMeasure]
    (Y : ∀ c, LeftQuotient (stabilizer (rationalPoints G) (point c)) → I → W)
    (m : (ofModel M point closed dv Y).Measures) (hm : m.Standard)
    (w : Idx → ℂ) (a : Space G → ℂ)
    (hw : ∀ c, ∀ x ∈ S, point c ∈ orbit (rationalPoints G) x → w c = a x)
    (L : Orbits G S) :
    (ofModel M point closed dv Y).MatchesClasses m w r (a ∘ L.point) (fun i => P.J (L.point i) f) := by
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have := P.dg.prop
  let e := FullLevi.repsEquiv hreps L.reps
  refine ⟨e, fun c => ?_⟩
  let x := L.point (e c)
  have hx : x ∈ S := L.reps.mem _
  have ho : point c ∈ orbit (rationalPoints G) x := FullLevi.mem_orbit_repsEquiv hreps L.reps c
  refine ⟨hw c x hx ho, ?_⟩
  obtain ⟨hreg, hr⟩ := hp x hx
  obtain ⟨g, hg⟩ := ho
  have hdisc : lieDiscriminantFactor F (point c) = lieDiscriminantFactor F x := by
    rw [← hg]
    unfold lieDiscriminantFactor
    rw [LeviDescentActual.lieDiscriminant_smul_rational]
  let dt : Measure (stabilizer (rationalPoints G) (point c)) := m.dt c
  let ν : Measure (LeftQuotient (stabilizer (rationalPoints G) (point c))) := m.ν c
  have : dt.IsHaarMeasure := m.haar c
  have : dt.IsMulRightInvariant := m.right c
  have ht : HasCompactMass dt 1 := by
    obtain ⟨J, hc, hmax, hJ⟩ := hm c
    exact ⟨J, hc, hmax, hJ.trans ENNReal.coe_one.symm⟩
  have hν : IsCompatible (stabilizer (rationalPoints G) (point c)) P.dg.val dt ν := by
    rw [ambient_eq_groupHaar M hdg]
    exact m.compatible c
  let n := P.measures x hreg
  have hi := orbitalIntegral_compactMass (point c) x g (by rw [← hg, inv_smul_smul])
    n.closed P.dg.val dt n.dh ν n.ν hν n.compat ht hr f.val
  have hf' : f.val = unitTest (RationalLie.lattice M) := hf
  change (lieDiscriminantFactor F (point c) : ℂ) *
    orbitalIntegral (rationalPoints G) (point c) ν (unitTest (RationalLie.lattice M)) =
    (r : ℂ) * P.J x f
  rw [hdisc, ← hf', hi, Kernel.J, dite_eq_left hreg, mul_left_comm]

end Classes

end Langlands.Endoscopy.LieTrace
