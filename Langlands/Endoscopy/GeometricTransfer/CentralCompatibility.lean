import Langlands.Endoscopy.GeometricTransfer.CentralTranslation
import Langlands.Endoscopy.GeometricTransfer.MeasuredTransfer

/-! # The central character of a matching diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.GeometricTransfer.CentralTranslation

open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer HaarLine
open scoped SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y) (z : centralPoints X.G) (w : centralPoints Y.J)

/-- Compatibility on regular points and on the *relative* factor. It is
 sufficient to check the simultaneous change of both inputs to the bifactor. -/
structure Compatible : Prop where
  strong : ∀ δ ∈ A.N.rows Y.E, regular Y.φ w δ ∈ A.N.rows Y.E
  locus : ∀ δ ∈ A.N.rows Y.E, ∀ p, z.val * p ∈ A.N.locus Y.E (regular Y.φ w δ) ↔
    p ∈ A.N.locus Y.E δ
  relative : ∀ x y r s : A.N.Pairs Y.E,
    y.val = (regular Y.φ w x.val.1, z.val * x.val.2) →
    s.val = (regular Y.φ w r.val.1, z.val * r.val.2) →
    A.A.relative.relative y s = A.A.relative.relative x r

namespace Compatible
variable {A z w} (h : Compatible A z w)

/-- The translated row can be empty even when its index is strongly regular. -/
def row (δ : A.N.rows Y.E) : A.N.rows Y.E := ⟨_, h.strong δ.val δ.property⟩

def pair (x : A.N.Pairs Y.E) : A.N.Pairs Y.E :=
  ⟨(regular Y.φ w x.val.1, z.val * x.val.2), (h.locus _ x.property.1 _).mpr x.property⟩

/-- On a nonempty locus the scalar is determined by a single match. We use
 the unit scalar on the empty locus. -/
def scalar : ℂˣ := by
  classical
  exact if hn : Nonempty (A.N.Pairs Y.E) then
    A.A.Δ (h.pair (Classical.choice hn)) * (A.A.Δ (Classical.choice hn))⁻¹ else 1

theorem factor (x : A.N.Pairs Y.E) : A.A.Δ (h.pair x) = h.scalar * A.A.Δ x := by
  classical
  have hn : Nonempty (A.N.Pairs Y.E) := ⟨x⟩
  let r := Classical.choice hn
  have e := h.relative x (h.pair x) r (h.pair r) rfl rfl
  rw [← A.A.ratio, ← A.A.ratio] at e
  unfold scalar
  rw [dite_eq_left hn]
  change _ = A.A.Δ (h.pair r) * (A.A.Δ r)⁻¹ * A.A.Δ x
  calc
    _ = (A.A.Δ (h.pair x) * (A.A.Δ (h.pair r))⁻¹) * A.A.Δ (h.pair r) :=
      (inv_mul_cancel_right _ _).symm
    _ = _ := by rw [e]; ac_rfl

/-- Any one matching pair computes the same multiplier. -/
theorem scalar_eq (x : A.N.Pairs Y.E) : h.scalar = A.A.Δ (h.pair x) * (A.A.Δ x)⁻¹ := by
  rw [h.factor, mul_inv_cancel_right]

variable {z' : centralPoints X.G} {w' : centralPoints Y.J}

include h in
theorem mul (k : Compatible A z' w') : Compatible A (z * z') (w * w') := by
  have hr (δ : Regular Y.φ) : regular Y.φ (w * w') δ = regular Y.φ w (regular Y.φ w' δ) :=
    Subtype.ext (mul_assoc w.val w'.val δ.val)
  refine ⟨?_, ?_, ?_⟩
  · intro δ hδ
    rw [hr]
    exact h.strong _ (k.strong _ hδ)
  · intro δ hδ p
    rw [hr, Subgroup.coe_mul, mul_assoc, h.locus _ (k.strong _ hδ), k.locus _ hδ]
  · intro x y r s xy rs
    rw [← k.relative x (k.pair x) r (k.pair r) rfl rfl]
    apply h.relative
    · rw [xy, hr, Subgroup.coe_mul, mul_assoc]
      rfl
    · rw [rs, hr, Subgroup.coe_mul, mul_assoc]
      rfl

theorem scalar_mul (k : Compatible A z' w') : (h.mul k).scalar = h.scalar * k.scalar := by
  classical
  by_cases hn : Nonempty (A.N.Pairs Y.E)
  · let x := Classical.choice hn
    have hx : (h.mul k).pair x = h.pair (k.pair x) := by
      apply Subtype.ext
      exact Prod.ext (Subtype.ext (mul_assoc w.val w'.val x.val.1.val))
        (mul_assoc z.val z'.val x.val.2)
    rw [(h.mul k).scalar_eq x, hx, h.factor, k.factor, ← mul_assoc, mul_inv_cancel_right]
  · simp [scalar, hn]

theorem extended (δ : A.N.rows Y.E) (p : rationalPoints X.G) :
    A.N.extend Y.E A.A.Δ (h.row δ).val (z.val * p) =
      (h.scalar : ℂ) * A.N.extend Y.E A.A.Δ δ.val p := by
  classical
  have he : z.val * p ∈ A.N.locus Y.E (h.row δ).val ↔ p ∈ A.N.locus Y.E δ.val :=
    h.locus _ δ.property p
  by_cases hp : p ∈ A.N.locus Y.E δ.val
  · simp only [NormData.extend, dite_eq_left hp, dite_eq_left (he.mpr hp)]
    exact congrArg Units.val (h.factor ⟨(δ.val, p), hp⟩)
  · simp only [NormData.extend, dite_eq_right hp, dite_eq_right (mt he.mp hp), mul_zero]

theorem representatives (δ : A.N.rows Y.E) (R : A.N.Representatives Y.E δ.val) :
    Weighted.MatchingRepresentatives (rationalTwist X.α) ⊤ (A.N.locus Y.E (h.row δ).val)
      (fun p : ↥R.reps => z.val * p.val.val) where
  mem p := (h.locus _ δ.property _).mpr (R.classes.mem p)
  covers := by
    intro y hy
    have hy' : z.val⁻¹ * y ∈ A.N.locus Y.E δ.val := by
      apply (h.locus _ δ.property _).mp
      rw [mul_inv_cancel_left]
      exact hy
    obtain ⟨p, g, hg, he⟩ := R.classes.covers _ hy'
    exact ⟨p, g, hg, by rw [rationalTwist_conj_mul X.α z.property, he, mul_inv_cancel_left]⟩
  separates := by
    rintro p q ⟨g, hg, he⟩
    rw [rationalTwist_conj_mul X.α z.property] at he
    exact R.classes.separates _ _ ⟨g, hg, mul_left_cancel he⟩

/-- Reindex the row by central translation, allowing independent choices of
 representatives at the two rows. -/
theorem row_apply (hz : Measures X z) (δ : A.N.rows Y.E)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    A.rows.row (h.row δ) f = (h.scalar : ℂ) * A.rows.row δ (source X z f) := by
  let R := NormData.consistent (A.reps δ)
  let T := NormData.consistent (A.reps (h.row δ))
  change Finsupp.linearCombination ℂ (X.D.normalized X.d) (A.A.coeff (h.row δ).val T) f =
    (h.scalar : ℂ) * Finsupp.linearCombination ℂ (X.D.normalized X.d) (A.A.coeff δ.val R) _
  simp only [Factors.coeff, map_sum, Finsupp.linearCombination_single, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := R.reps)]
  refine (h.representatives δ R).sum_congr T.classes rfl _ _ ?_
  rintro p q ⟨g, _, hg⟩
  let ε := (h.row δ).val
  have st : geometricConjugate Y.φ (Y.E.includeCenter 1 * ε.val) ε.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have hd := A.A.law ε ε 1 st g (z.val * p.val.val)
  rw [map_one, inv_one, Units.val_one, one_mul, hg, h.extended δ] at hd
  obtain ⟨hi, ho⟩ := Source.index_normalized_conj A.measures.source orbitalCharacter X.d
    (regular X.α z p.val) q.val g hg
  have hs : X.D.normalized X.d (regular X.α z p.val) f =
      X.D.normalized X.d p.val (source X z f) := source_orbital hz p.val f
  rw [hd, hi, index, ho, LinearMap.smul_apply, smul_eq_mul, hs]
  conv_rhs => rw [← one_mul (_ * _), ← Units.mul_inv (X.D.ω g)]
  ring

variable [CharZero F] {L : X.tests.Q →ₗ[ℂ] Y.tests.Q}

/-- The test functional at `w δ` evaluates the translated source test at `δ`
 with the scalar from the relative factor comparison. -/
theorem transfer (hz : Measures X z) (hd : A.rows.Determines) (hl : A.rows.IsTransfer L)
    (x : X.tests.Q) : stableMap Y w (L x) = (h.scalar : ℂ) • L (invariantMap hz x) := by
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  apply hd.eq_of_eval_eq
  intro δ
  erw [stable_eval Y w δ.val, map_smul]
  change Y.tests.eval (h.row δ).val (L (X.tests.classOf f)) =
    (h.scalar : ℂ) * Y.tests.eval δ.val (L (X.tests.classOf (source X z f)))
  erw [hl f (h.row δ), hl (source X z f) δ]
  exact h.row_apply hz δ f

theorem transpose (hz : Measures X z) (hd : A.rows.Determines) (hl : A.rows.IsTransfer L)
    (d : Module.Dual ℂ Y.tests.Q) :
    L.dualMap ((stableMap Y w).dualMap d) =
      (h.scalar : ℂ) • (invariantMap hz).dualMap (L.dualMap d) := by
  apply LinearMap.ext
  intro x
  change d (stableMap Y w (L x)) = (h.scalar : ℂ) • d (L (invariantMap hz x))
  rw [h.transfer hz hd hl, map_smul]

theorem transfer_withMes (hz : Measures X z) (hd : A.rows.Determines) (hl : A.rows.IsTransfer L)
    (x : X.tests.Q ⊗[ℂ] Mes (rationalPoints X.G)) :
    withMes Y.S.dg Y.S.dg (stableMap Y w) (withMes X.D.dg Y.S.dg L x) =
      (h.scalar : ℂ) • withMes X.D.dg Y.S.dg L (withMes X.D.dg X.D.dg (invariantMap hz) x) := by
  apply (testCoord Y.S.dg Y.tests.Q).injective
  rw [withMes_coord, withMes_coord, map_smul, withMes_coord, withMes_coord, h.transfer hz hd hl]

theorem transpose_withDualMes (hz : Measures X z) (hd : A.rows.Determines) (hl : A.rows.IsTransfer L)
    (d : Module.Dual ℂ Y.tests.Q ⊗[ℂ] DualMes (rationalPoints Y.H)) :
    withDualMes X.D.dg Y.S.dg L.dualMap (withDualMes Y.S.dg Y.S.dg (stableMap Y w).dualMap d) =
      (h.scalar : ℂ) • withDualMes X.D.dg X.D.dg (invariantMap hz).dualMap
        (withDualMes X.D.dg Y.S.dg L.dualMap d) := by
  apply (distCoord X.D.dg (Module.Dual ℂ X.tests.Q)).injective
  rw [withDualMes_coord, withDualMes_coord, map_smul, withDualMes_coord, withDualMes_coord,
    h.transpose hz hd hl]

end Compatible
/-- A point in the auxiliary kernel gives a compatible translation with
 the identity on the source. -/
def kernelPoint (Y : StableSpace F) (c : rationalPoints Y.E.C.toGrp) : centralPoints Y.J :=
  ⟨Y.E.includeCenter c, Y.E.central _ c⟩

variable (c : rationalPoints Y.E.C.toGrp)

theorem kernel_extended (δ : Regular Y.φ) (p : rationalPoints X.G) :
    A.N.extend Y.E A.A.Δ (regular Y.φ (kernelPoint Y c) δ) p =
      ((Y.S.χ c)⁻¹ : ℂˣ).val * A.N.extend Y.E A.A.Δ δ p := by
  have st : geometricConjugate Y.φ (Y.E.includeCenter c * δ.val)
      (regular Y.φ (kernelPoint Y c) δ).val := ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have e := A.A.law _ _ c st 1 p
  rw [map_one, Units.val_one, mul_one] at e
  have hp : (rationalTwist X.α).conj 1 p = p := ((rationalTwist _).centralizer _).one_mem
  rwa [hp] at e

theorem kernel_factor (x y : A.N.Pairs Y.E)
    (xy : y.val = (regular Y.φ (kernelPoint Y c) x.val.1, (1 : centralPoints X.G).val * x.val.2)) :
    A.A.Δ y = (Y.S.χ c)⁻¹ * A.A.Δ x := by
  have e := kernel_extended A c x.val.1 x.val.2
  rw [Subgroup.coe_one, one_mul] at xy
  have hy : x.val.2 ∈ A.N.locus Y.E (regular Y.φ (kernelPoint Y c) x.val.1) := by
    have h := y.property
    rw [xy] at h
    exact h
  have ey : y = ⟨(regular Y.φ (kernelPoint Y c) x.val.1, x.val.2), hy⟩ := Subtype.ext xy
  rw [ey]
  apply Units.ext
  simpa only [NormData.extend, dite_eq_left hy, dite_eq_left x.property, Units.val_mul] using e

theorem kernel_compatible : Compatible A 1 (kernelPoint Y c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ hδ
    have hc : Y.E.project (Y.E.includeCenter c) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [Y.S.action.kernel]
      exact ⟨c, rfl⟩
    change A.N.Strong (Y.E.project (Y.E.includeCenter c * δ.val))
    rw [map_mul, hc, one_mul]
    exact hδ
  · intro δ _ p
    rw [Subgroup.coe_one, one_mul, ← NormData.extend_ne_zero_iff A.A.Δ,
      ← NormData.extend_ne_zero_iff A.A.Δ, kernel_extended]
    exact mul_ne_zero_iff_left (Units.ne_zero (Y.S.χ c)⁻¹)
  · intro x y r s xy rs
    rw [← A.A.ratio, ← A.A.ratio, kernel_factor A c x y xy, kernel_factor A c r s rs, mul_inv]
    calc
      _ = ((Y.S.χ c)⁻¹ * ((Y.S.χ c)⁻¹)⁻¹) * (A.A.Δ x * (A.A.Δ r)⁻¹) := mul_mul_mul_comm _ _ _ _
      _ = _ := by rw [mul_inv_cancel, one_mul]

theorem kernel_scalar (x : A.N.Pairs Y.E) : (kernel_compatible A c).scalar = (Y.S.χ c)⁻¹ := by
  rw [(kernel_compatible A c).scalar_eq x, kernel_factor A c x _ rfl, mul_inv_cancel_right]

theorem kernel_stableMap [CharZero F] (x : Y.tests.Q) :
    stableMap Y (kernelPoint Y c) x = ((Y.S.χ c)⁻¹ : ℂˣ).val • x := by
  obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
  have e : stable Y (kernelPoint Y c) f = ((Y.S.χ c)⁻¹ : ℂˣ).val • (f : Y.E.testSpace Y.S.χ) := by
    apply Subtype.ext
    funext p
    exact f.property.2.1 c p
  exact (congrArg Y.tests.classOf e).trans (map_smul Y.tests.classOf _ f)

end Langlands.Endoscopy.GeometricTransfer.CentralTranslation
