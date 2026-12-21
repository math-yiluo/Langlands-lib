import Langlands.Endoscopy.Classification.AubertRational
import Langlands.Endoscopy.Classification.AubertRepresentatives

/-! # Principal rows of the rational matching equation -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open Langlands.GroupScheme SimultaneousTransfer TraceFormula HarmonicAnalysis
open scoped PointInstances
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {D : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (A : Factors N D S)
    (hω : D.ω = 1) (h : D.Converges) (o : Ordinary S) (k : S.Converges)
    (R : ∀ δ : N.rows E, N.Representatives E δ.val)

/-- The twist determinant is part of the coefficient on full centralizer integrals. -/
def scalar (δ : N.rows E) (z : rationalPoints G) : ℂˣ :=
  if hz : z ∈ N.locus E δ.val then
    Units.mk0 N.twistRoot (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos N.nonzero)).ne') *
      A.Δ ⟨(δ.val,z),hz⟩
  else 1

omit [CharZero F] in
theorem scalar_eq (δ : N.rows E) (z : Regular α) (hz : z ∈ (R δ).reps) :
    (scalar A δ z.val : ℂ) = N.twistRoot * N.extend E A.Δ δ.val z.val := by
  have hm : z.val ∈ N.locus E δ.val := (R δ).classes.mem ⟨z,hz⟩
  rw [scalar, dite_eq_left hm, NormData.extend, dite_eq_left hm]
  rfl

omit [CharZero F] [IsAffineHom H.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
private theorem stable_nonempty (p : Regular (Iso.refl H)) (T : StableRepresentatives (Iso.refl H) p) :
    T.reps.Nonempty := by
  have hs : geometricConjugate (Iso.refl H) p.val p.val := ⟨1,twistedConj_one _ _⟩
  obtain ⟨x,hx,_⟩ := T.covers p.val hs
  exact ⟨x,hx⟩

/-- A row for each strongly regular test point, including empty matching loci. -/
def row (δ : N.rows E) : Row (group D.dg) (group S.dg) (rationalPoints.mapEquiv α) where
  source := (R δ).reps.map (source D hω h)
  target := (S.representatives δ.val).reps.map (target o k)
  nonempty := (stable_nonempty _ (S.representatives δ.val)).map
  factor z := scalar A δ z.point

set_option maxHeartbeats 1000000 in
theorem separated (δ : N.rows E) : (row A hω h o k R δ).Separated := by
  constructor
  · intro i j x he
    let e := (R δ).reps.equivMap (source D hω h)
    obtain ⟨p,rfl⟩ := e.surjective i
    obtain ⟨q,rfl⟩ := e.surjective j
    exact congrArg e ((R δ).classes.separates p q ⟨x,Subgroup.mem_top _,he⟩)
  · intro i j x he
    let e := (S.representatives δ.val).reps.equivMap (target o k)
    obtain ⟨p,rfl⟩ := e.surjective i
    obtain ⟨q,rfl⟩ := e.surjective j
    exact congrArg e (Subtype.ext ((S.representatives δ.val).unique p.val p.property
      q.val q.property x he))

set_option maxHeartbeats 1200000 in
theorem row_matches (δ : N.rows E) (f : SchwartzBruhat (rationalPoints G))
    (t : SchwartzBruhat (rationalPoints H)) :
    (row A hω h o k R δ).Matches f t ↔
      (S.tests k).orbital δ.val (test o t) = (A.matching h k R).row δ f := by
  change (∑ y ∈ (S.representatives δ.val).reps.map (target o k), y.value t) =
      (∑ z ∈ (R δ).reps.map (source D hω h), (scalar A δ z.point : ℂ) * z.value f) ↔
    (∑ y ∈ (S.representatives δ.val).reps, S.normalized k y) (test o t) = _
  rw [Finset.sum_map, Finset.sum_map, LinearMap.sum_apply, A.row_apply, Finset.mul_sum]
  refine iff_of_eq (congrArg₂ Eq (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_))
  · exact fun y _ => target_value o k y t
  · intro z hz
    change (scalar A δ z.val : ℂ) * (source D hω h z).value f = _
    rw [scalar_eq A R δ z hz, source_value, mul_assoc]

/-- The family of all rational matching equations in the fixed coordinates. -/
def rows : Set (Row (group D.dg) (group S.dg) (rationalPoints.mapEquiv α)) :=
  Set.range (row A hω h o k R)

theorem matches_rows (f : SchwartzBruhat (rationalPoints G)) (t : SchwartzBruhat (rationalPoints H)) :
    (∀ r ∈ rows A hω h o k R, r.Matches f t) ↔
    ∀ δ : N.rows E, (S.tests k).orbital δ.val (test o t) = (A.matching h k R).row δ f := by
  rw [rows, Set.forall_mem_range]
  exact forall_congr' fun δ => row_matches A hω h o k R δ f t

end Langlands.Endoscopy.Classification.PrincipalCuts.Rational
