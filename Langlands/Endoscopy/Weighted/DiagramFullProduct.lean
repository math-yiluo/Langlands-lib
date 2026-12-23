import Langlands.Endoscopy.Weighted.DiagramOuterLift

/-! # Combining inversion products on and off the parameter support -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

/-- Select the copy used at a place in the inversion product. -/
def copy (k : R.Place Ω) : Bool :=
  if h : R.Symmetric k.1 then false else decide (k.2 ∉ b.positive k.1 h)

def attachOutside (k : R.Place Ω) (hk : k.1 ∉ q.support) : q.Outside Ω :=
  ⟨⟨k.1, hk⟩, k.2, q.copy b k, fun h => by simp [copy, h]⟩

theorem attach_positive (σ : Gal(Ω/F)) (k : R.Place Ω) (hk : k.1 ∉ q.support)
    (hi : b.Inverts σ k) : q.attachOutside b k hk ∈ (q.orientation b).pos := by
  change q.positiveOutside b (q.attachOutside b k hk)
  unfold attachOutside
  by_cases h : R.Symmetric k.1
  · simp only [DiagramRootChart.CorootSystem.Inverts, dite_eq_left h] at hi
    simp only [positiveOutside, dite_eq_left h, hi.1]
  · simp [positiveOutside, copy, h]

theorem positive_copy (k : (q.orientation b).pos) :
    q.copy b (Outside.place k.val) = k.val.2.2.val := by
  have hk : q.positiveOutside b k.val := k.property
  by_cases h : R.Symmetric k.val.1.val
  · simp [copy, h, k.val.2.2.property h]
  · simp only [positiveOutside, dite_eq_right h] at hk
    simp only [Outside.place, copy, dite_eq_right h, ← hk]
    cases k.val.2.2.val <;> simp

theorem attach_place (k : (q.orientation b).pos) :
    q.attachOutside b (Outside.place k.val) k.val.1.property = k.val := by
  exact congrArg (fun c => (⟨k.val.1, k.val.2.1, c⟩ : q.Outside Ω))
    (Subtype.ext (q.positive_copy b k))

theorem place_injective : Function.Injective (fun k : (q.orientation b).pos => Outside.place k.val) := by
  intro i j h
  change Outside.place i.val = Outside.place j.val at h
  apply Subtype.ext
  rw [← q.attach_place b i, ← q.attach_place b j]
  exact (congrArg (fun k : {k : R.Place Ω // k.1 ∉ q.support} => q.attachOutside b k.val k.property)
    (show (⟨Outside.place i.val, i.val.1.property⟩ : {k : R.Place Ω // k.1 ∉ q.support}) =
      ⟨Outside.place j.val, j.val.1.property⟩ from Subtype.ext h))

variable (n : R.Index → ℤ) (r : NormRoots X R) [CharZero K] (ε : rationalPoints S.toGrp)

/-- Lifted value with multiplicity, using the positive member of each asymmetric pair. -/
def fullData (k : R.Place Ω) : Ωˣ :=
  Units.map k.2.toMonoidHom (if q.copy b k then q.auxLift ε k.1 / normUnit R ε k.1
    else q.auxLift ε k.1) ^ n k.1

theorem fullData_on (hz : Y.IsCycle z) (k : R.Place Ω) (hk : k.1 ∈ q.support) :
    q.fullData b n ε k = q.liftData n ε k := by
  have h := ((q.mem_support k.1).mp hk).1
  simp only [fullData, copy, dite_eq_left h, Bool.false_eq_true, ite_false, liftData, ite_eq_left hk,
    q.auxLift_support ε b hz _ hk]

theorem fullData_off (k : (q.orientation b).pos) :
    b.coroot (Outside.place k.val) (q.fullData b n ε (Outside.place k.val)) =
      (q.evaluation b n r).coroot k.val (q.outerValue ε k.val) := by
  rw [q.positive_coroot b n r, fullData, q.positive_copy b k, map_zpow]
  rfl

def outerData (k : R.Place Ω) : Ωˣ :=
  if k.1 ∈ q.support then 1 else q.fullData b n ε k

theorem outer_product (σ : Gal(Ω/F)) :
    (q.evaluation b n r).coordinates.inversion σ (fun k => q.outerValue ε k.val) =
      b.product (q.outerData b n ε) σ := by
  change (∏ k : (q.orientation b).pos, if (q.orientation b).signs.neg σ k then
    (q.evaluation b n r).coroot k.val (q.outerValue ε k.val) else 1) = _
  rw [← Finset.prod_filter, DiagramRootChart.CorootSystem.product]
  have he : (∏ k ∈ b.inversions σ, b.coroot k (q.outerData b n ε k)) =
      ∏ k ∈ (b.inversions σ).filter (fun k => k.1 ∉ q.support), b.coroot k (q.fullData b n ε k) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : k.1 ∈ q.support <;> simp [outerData, h]
  rw [he]
  refine Finset.prod_bij (fun k _ => Outside.place k.val) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (q.outside_inverts b σ k).mp (Finset.mem_filter.mp hk).2⟩, k.val.1.property⟩
  · intro i _ j _ hij
    exact q.place_injective b hij
  · intro k hk
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hk
    have hinv := (Finset.mem_filter.mp hi).2
    let j : (q.orientation b).pos := ⟨q.attachOutside b k hn, q.attach_positive b σ k hn hinv⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (q.outside_inverts b σ j).mpr hinv⟩, rfl⟩
  · intro k _
    exact (q.fullData_off b n r ε k).symm

theorem full_product (hz : Y.IsCycle z) (σ : Gal(Ω/F)) :
    b.product (q.liftData n ε) σ *
      (q.evaluation b n r).coordinates.inversion σ (fun k => q.outerValue ε k.val) =
      b.product (q.fullData b n ε) σ := by
  rw [q.outer_product b n r ε, ← b.product_mul]
  refine congrArg (fun f => b.product f σ) ?_
  funext k
  by_cases h : k.1 ∈ q.support
  · rw [Pi.mul_apply, outerData, ite_eq_left h, mul_one, q.fullData_on b n ε hz k h]
  · simp [liftData, outerData, h]

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
