import Langlands.Endoscopy.GeometricTransfer.MeasuredTransfer
import Langlands.Endoscopy.Transfer.Conventions
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance

/-! # Matching on raw tests and on the orbital quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.GeometricTransfer.RawNormalization

open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer HaarLine Transfer
open scoped SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}

/-- Equality of the projected discriminants on geometric classes upstairs. -/
def StableDiscriminant (Y : StableSpace F) : Prop :=
  ∀ p q : Regular Y.φ, geometricConjugate Y.φ p.val q.val →
    sqrtDiscriminant Y.θ (Y.E.project p.val) = sqrtDiscriminant Y.θ (Y.E.project q.val)

variable (A : LocalMatching X Y)

include A in
/-- Supply this part of the one-datum theorem independently of its matching assertions. -/
theorem of_matching [CharZero F] (h : Transfer.MatchingStatement.{u}) : StableDiscriminant Y :=
  (h X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A A.measures).2.1

theorem source_index (X : SourceSpace F) (p : Regular X.α)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    (X.D.index p : ℂ)⁻¹ * X.tests.orbital p f =
      sqrtDiscriminant X.α p.val * sourceOrbital X.D p f :=
  X.D.inv_index_mul_normalized centralizerIndex X.d p f

theorem omega_trivial (δ : Regular Y.φ) (p : rationalPoints X.G) (hp : p ∈ A.N.locus Y.E δ) :
    (rationalTwist X.α).centralizer p ≤ X.D.ω.ker := A.A.centralizer_le_ker hp

variable [CharZero F]

/-- The row using any transversal of rational classes has the value of the
 simultaneous row with its fixed choice of representatives. -/
theorem connected (δ : A.N.rows Y.E) (R : A.N.Representatives Y.E δ.val)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    A.rows.row δ f = A.N.twistRoot * ∑ p ∈ R.reps,
      A.N.extend Y.E A.A.Δ δ.val p.val * ((X.D.index p : ℂ)⁻¹ * X.tests.orbital p f) := by
  classical
  let V := fun ε : A.N.rows Y.E => NormData.consistent (A.reps ε)
  let U := Function.update V δ R
  have st : geometricConjugate Y.φ (Y.E.includeCenter 1 * δ.val.val) δ.val.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have h := matchingCovariance orbitalCharacter X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A
    A.measures X.d Y.s U V δ δ 1 st
  simp only [map_one, inv_one, Units.val_one, one_smul] at h
  change (A.A.matching X.d Y.s V).row δ f = _
  rw [h, A.A.row_apply, show U δ = R from Function.update_self _ _ _]
  rfl

/-- The ratio of the two square-root discriminants converts the full
 stabilizer formula into the normalized regular row. -/
theorem raw_row (δ : A.N.rows Y.E) (R : A.N.Representatives Y.E δ.val)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    A.rows.row δ f = sqrtDiscriminant Y.θ (Y.E.project δ.val.val) *
      transferSum X.D (rawFactor A.A) δ.val R f := by
  rw [connected A δ R, transferSum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [source_index, rawFactor, deltaIV]
  have hn := Y.E.discriminant_ne_zero δ.val
  field_simp

variable (h : StableDiscriminant Y)

include h in
theorem stable_row (p : Regular Y.φ) (T : StableRepresentatives Y.φ p)
    (g : Y.E.testSpace Y.S.χ) :
    Y.tests.orbital p g = sqrtDiscriminant Y.θ (Y.E.project p.val) *
      stableOrbitalIntegral Y.S p T g := by
  have st : geometricConjugate Y.φ (Y.E.includeCenter 1 * p.val) p.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have e := stableCovariance Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.s p p 1 st T
    (Y.S.representatives p)
  simp only [map_one, inv_one, Units.val_one, one_smul] at e
  change (∑ q ∈ (Y.S.representatives p).reps, Y.S.normalized Y.s q) g = _
  rw [e, LinearMap.sum_apply, stableOrbitalIntegral, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [h p q (T.stable q hq)]
  rfl

include h in
theorem matches_iff (f : SchwartzBruhat (rationalPoints X.G)) (g : Y.E.testSpace Y.S.χ) :
    Matches A.A f g ↔ ∀ δ : A.N.rows Y.E, Y.tests.orbital δ.val g = A.rows.row δ f := by
  constructor
  · intro hm δ
    rw [stable_row h δ.val (Y.S.representatives δ.val) g, raw_row A δ (A.reps δ) f,
      (hm.2 δ).2 (A.reps δ) (Y.S.representatives δ.val)]
  · intro hm
    refine ⟨A.measures, fun δ => ⟨⟨A.reps δ⟩, ?_⟩⟩
    intro R T
    apply mul_left_cancel₀ (Y.E.discriminant_ne_zero δ.val)
    rw [← stable_row h δ.val T g, ← raw_row A δ R f]
    exact hm δ

variable {L : X.tests.Q →ₗ[ℂ] Y.tests.Q}

include h in
theorem matches_class (hd : A.rows.Determines) (hl : A.rows.IsTransfer L)
    (f : SchwartzBruhat (rationalPoints X.G)) (g : Y.E.testSpace Y.S.χ) :
    Matches A.A f g ↔ Y.tests.classOf g = L (X.tests.classOf f) := by
  rw [matches_iff A h]
  constructor
  · intro he
    exact hd.eq_of_eval_eq fun δ => (he δ).trans (hl f δ).symm
  · intro he δ
    exact (congrArg (Y.tests.eval δ.val) he).trans (hl f δ)

include h in
theorem matches_measured (hd : A.rows.Determines) (hl : A.rows.IsTransfer L)
    (f : SchwartzBruhat (rationalPoints X.G)) (g : Y.E.testSpace Y.S.χ) :
    Matches A.A f g ↔ Y.tests.classOf g ⊗ₜ[ℂ] (vector Y.S.dg) =
      withMes X.D.dg Y.S.dg L (X.tests.classOf f ⊗ₜ[ℂ] (vector X.D.dg)) := by
  rw [matches_class A h hd hl, withMes_vector]
  constructor
  · exact fun he => congrArg (fun x => x ⊗ₜ[ℂ] vector Y.S.dg) he
  · intro he
    have e := congrArg (testCoord Y.S.dg Y.tests.Q) he
    simpa [testCoord] using e

variable (hd : A.rows.Determines)
    (hex : ∀ f : SchwartzBruhat (rationalPoints X.G), ∃ g : Y.E.testSpace Y.S.χ, Matches A.A f g)

include h hex in
theorem existence : A.rows.ExistsMatches := by
  intro f
  obtain ⟨g, hg⟩ := hex f
  exact ⟨g, (matches_iff A h f g).mp hg⟩

/-- Transfer on quotients constructed from raw matching on all tests. -/
def rawTransfer : X.tests.Q →ₗ[ℂ] Y.tests.Q :=
  (transferDescent _ _ A.rows (existence A h hex) hd).exists.choose

theorem isTransfer : A.rows.IsTransfer (rawTransfer A h hd hex) :=
  (transferDescent _ _ A.rows (existence A h hex) hd).exists.choose_spec

theorem rawTransfer_unique (hl : A.rows.IsTransfer L) : rawTransfer A h hd hex = L :=
  (transferDescent _ _ A.rows (existence A h hex) hd).unique (isTransfer A h hd hex) hl

theorem rawTransfer_measured (f : SchwartzBruhat (rationalPoints X.G)) (g : Y.E.testSpace Y.S.χ) :
    Matches A.A f g ↔ Y.tests.classOf g ⊗ₜ[ℂ] vector Y.S.dg =
      withMes X.D.dg Y.S.dg (rawTransfer A h hd hex) (X.tests.classOf f ⊗ₜ[ℂ] vector X.D.dg) :=
  matches_measured A h hd (isTransfer A h hd hex) f g

end Langlands.Endoscopy.GeometricTransfer.RawNormalization
