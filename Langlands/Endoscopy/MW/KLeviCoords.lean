import Langlands.Endoscopy.MW.KLevi

/-! # Real points and restricted geometric identifications of K-Levi spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

namespace KLeviSpace
variable {K : KSpace} (L : KLeviSpace K)

/-- Rational points of the disjoint union in the chosen charts. -/
abbrev points := Σ i : L.support, rationalPoints (L.part i).M

/-- Inclusion in the ambient component in left coordinates. -/
def embedAt (i : L.support) (p : rationalPoints (L.part i).M) : (K.family.component i.val).points :=
  rationalPoints.map (L.part i).m p * (L.part i).origin.z

/-- Keep the index of the ambient component. -/
def embed (p : L.points) : K.points := ⟨p.1.val, L.embedAt p.1 p.2⟩

/-- Membership in the twisted Levi subspace without its choice of origin. -/
def Contains (p : K.points) : Prop :=
  ∃ h : p.1 ∈ L.support, p.2 ∈ (L.part ⟨p.1, h⟩).leviPoints (K.θ p.1) (Over.mk (𝟙 _))

/-- The geometric translated inclusion on a test. -/
def incl (i : L.support) {T : RealTest} (x : T ⟶ (L.part i).M.X) :
    T ⟶ (K.family.component i.val).G.X :=
  translateInclusion (L.part i).m (L.part i).origin.z x

/-- The restricted group map and the shift in Levi coordinates. Both
inclusions commute with the corrected comparisons on every geometric test. -/
def Restricts (i j : L.support) (g : K.GeomPoints i.val)
    (e : LocalGroupIso (L.part j).M (L.part i).M (barSpec ℝ))
    (s : barSpec ℝ ⟶ (L.part i).M.X) : Prop :=
  ∀ (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (L.part j).M.X),
    (e.toFun a x ≫ (L.part i).m.hom.hom =
      K.adjusted i.val j.val g a (x ≫ (L.part j).m.hom.hom)) ∧
    L.incl i (e.toFun a x * (a ≫ s)) = K.adjustedSpace i.val j.val g a (L.incl j x) ∧
    e.toFun a (x ≫ (L.part j).origin.actM.hom.hom.hom) * (a ≫ s) =
      (a ≫ s) * (e.toFun a x ≫ (L.part i).origin.actM.hom.hom.hom)

end KLeviSpace

/-- Injective rational inclusion with its image and action law, and unique
geometric restriction for each prescribed correction of the frame. -/
def KLeviCoordsStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K),
    Function.Injective L.embed ∧
    (∀ p : K.points, L.Contains p ↔ p ∈ Set.range L.embed) ∧
    (∀ (i : L.support) (x : rationalPoints (L.part i).M),
      L.embedAt i x = L.incl i x ∧
      ∀ g, L.embedAt i ((rationalTwist (L.part i).origin.actM).conj g x) =
        (rationalTwist (K.θ i.val)).conj (rationalPoints.map (L.part i).m g) (L.embedAt i x)) ∧
    ∀ (i j : L.support) (g : K.GeomPoints i.val),
      K.Matches i.val j.val (L.part i).toParabolicPair (L.part j).toParabolicPair g →
      ∃ e s, L.Restricts i j g e s ∧ ∀ f t, L.Restricts i j g f t → f = e ∧ t = s

end Langlands.Endoscopy.MW
