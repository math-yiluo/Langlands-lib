import Langlands.Endoscopy.Weighted.DiagramPositive
import Langlands.Endoscopy.Weighted.PositiveRestriction
import Langlands.Endoscopy.Weighted.DiagramOpposition

/-! # Removing duplicate asymmetric orbits on both sides -/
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

/-- Discarded asymmetric rows use the positive copy at every embedding. -/
def Isolated : Prop := ∀ i h, ¬R.Retained i → b.positive i h = Set.univ

/-- Keep all the symmetric gauges and the signs in retained asymmetric rows. -/
def isolate : R.CorootSystem hp reg Q q.s z where
  symmetric := b.symmetric
  asymmetric := b.asymmetric
  positive i h := if R.Retained i then b.positive i h else Set.univ
  dual := b.dual

theorem isolate_spec : q.Isolated (q.isolate b) := by
  intro i h hi
  exact ite_eq_right hi

theorem retained_of_inverts (hb : q.Isolated b) {σ : Gal(Ω/F)} {k : R.Place Ω}
    (h : b.Inverts σ k) : R.Retained k.1 := by
  by_contra hn
  have ha : ¬R.Symmetric k.1 := fun he => hn (R.retained_symmetric he)
  simp [DiagramRootChart.CorootSystem.Inverts, ha, hb k.1 ha hn] at h

def allBack (σ : Gal(Ω/F)) : q.AllPositive b → q.AllPositive b :=
  Sum.map (insideBack (q.gauges b) σ) ((q.orientation b).signs.back σ)

theorem back_index (σ : Gal(Ω/F)) (i : q.AllPositive b) :
    (q.allPlace b (q.allBack b σ i)).1 = (q.allPlace b i).1 := by
  cases i with
  | inl k => rfl
  | inr k =>
    change ((q.orientation b).signs.back σ k).val.1.val = k.val.1.val
    rw [RootOrientation.back]
    unfold RootOrientation.select
    split
    · rfl
    · change (Outside.opp (Outside.move σ⁻¹ k.val)).1.val = _
      unfold Outside.opp
      split <;> rfl

/-- Positive coordinates after retaining one row for each pair of orbits. -/
abbrev Selected := {i : q.AllPositive b // R.Retained (q.allPlace b i).1}

def selectedBack (σ : Gal(Ω/F)) (i : q.Selected b) : q.Selected b :=
  ⟨q.allBack b σ i.val,by rw [q.back_index]; exact i.property⟩

variable (n : R.Index → ℤ) (r : NormRoots X R)

theorem allGeom_back (σ : Gal(Ω/F)) (i : q.AllPositive b) :
    (q.allGeom b n r).back σ i = q.allBack b σ i := rfl

/-- The same set of retained coordinates will be used on the dual side. -/
def selectGeom (hb : q.Isolated b) : (q.allGeom b n r).Selection where
  keep i := R.Retained (q.allPlace b i).1
  stable σ i := by rw [q.allGeom_back, q.back_index]
  covers σ i h := q.retained_of_inverts b hb ((q.allGeom_neg b n r σ i).mp h)

variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z)

theorem allDual_back (w : W) (i : q.AllPositive b) :
    (q.allDual b n u).back w i = q.allBack b (p w) i := by
  cases i with
  | inl i => rfl
  | inr i =>
    change Sum.inr ((q.orientation b).select ((q.orientation b).act (p w⁻¹) i.val)) =
      Sum.inr ((q.orientation b).signs.back (p w) i)
    rw [RootOrientation.back, map_inv p]

def selectDual (hb : q.Isolated b) : (q.allDual b n u).Selection where
  keep i := R.Retained (q.allPlace b i).1
  stable w i := by erw [q.allDual_back b n u w i, q.back_index]
  covers w i h := q.retained_of_inverts b hb ((q.allDual_neg b n u w i).mp h)

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
