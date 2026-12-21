import Langlands.Stabilization.Geometric.Descent.Components
import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.Stabilization.Elliptic.KottwitzBoundary
import Langlands.GroupScheme.Torus.CentralRigidityReduction
import Langlands.Global.AdelicGroupLocalPoints

/-! # Weights and choices away from the descent places -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

section Field

variable {F : Type u} [Field F] [CharZero F] {Q : GroupScheme (Spec (CommRingCat.of F))}

/-- Ellipticity of a semisimple section, tested on the split centre of its neutral centralizer. -/
def IsElliptic (hQ : IsConnectedReductive Q) (x : rationalPoints Q) : Prop :=
  ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ identityComponent (fullCentralizer hQ x).group,
    IsCentral ν → IsCentral (ν ≫ neutralι hQ x)

theorem isElliptic_of_trivial_central_cocharacters (hQ : IsConnectedReductive Q)
    (x : rationalPoints Q)
    (h : ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ identityComponent (fullCentralizer hQ x).group,
      IsCentral ν → ν = 0) : IsElliptic hQ x := by
  intro ν hν
  rw [h ν hν, Limits.zero_comp]
  exact CentralRigidity.isCentral_zero

end Field

section Places

variable {F : Type u} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))}

/-- The local components of a rational section. -/
def localSection (x : rationalPoints Q) (v : Place F) : PlaceGroupPoints F Q v :=
  atPlace F Q v (AdelicGroupPoints.rational F Q (rationalCoeffEquiv F Q x))

abbrev Levels (G : GroupScheme (Spec (CommRingCat.of F))) :=
  ∀ v : Place F, Subgroup (PlaceGroupPoints F G v)

/-- Image of the chosen local subgroup in the quotient. -/
def quotientLevels (q : G ⟶ Q) (K : Levels G) : Levels Q :=
  fun v => (K v).map (G.affinePointsTarget q (placeCompletion F v))

/-- `g` conjugates the class into the specified subgroups away from `S`. -/
def ConjugatesOutside (S : Finset (Place F)) (K : Levels Q) (x : rationalPoints Q)
    (g : AdelicGroupPoints F Q) : Prop :=
  ∀ v ∉ S, atPlace F Q v g * localSection x v * (atPlace F Q v g)⁻¹ ∈ K v

/-- The rational indicator in invariant and endoscopic descent. -/
def invariantWeight (hQ : IsConnectedReductive Q) (S : Finset (Place F)) (K : Levels Q)
    (x : rationalPoints Q) : ℂ := by
  classical
  exact if IsElliptic hQ x ∧ ∃ g, ConjugatesOutside S K x g then 1 else 0

theorem invariantWeight_ne_zero_iff (hQ : IsConnectedReductive Q) (S : Finset (Place F))
    (K : Levels Q) (x : rationalPoints Q) :
    invariantWeight hQ S K x ≠ 0 ↔ IsElliptic hQ x ∧ ∃ g, ConjugatesOutside S K x g := by
  classical
  simp [invariantWeight]

/-- Local intersection in (1.5), using the same conjugator as the test on `Q`. -/
def descendantLevels (hQ : IsConnectedReductive Q) (x : rationalPoints Q) (q : G ⟶ Q)
    (K : Levels G) (g : AdelicGroupPoints F G) : Levels (descendant hQ x q) :=
  fun v => (K v).comap ((MulAut.conj (atPlace F G v g)).toMonoidHom.comp
    ((descendant hQ x q).affinePointsTarget (descendantι hQ x q) (placeCompletion F v)))

theorem mem_descendantLevels (hQ : IsConnectedReductive Q) (x : rationalPoints Q) (q : G ⟶ Q)
    (K : Levels G) (g : AdelicGroupPoints F G) (v : Place F)
    (u : PlaceGroupPoints F (descendant hQ x q) v) :
    u ∈ descendantLevels hQ x q K g v ↔
      atPlace F G v g * (descendant hQ x q).affinePointsTarget (descendantι hQ x q)
        (placeCompletion F v) u * (atPlace F G v g)⁻¹ ∈ K v := Iff.rfl

/-- The stable indicator tests compact containment separately at each outside place. -/
def BoundedOutside (S : Finset (Place F)) (x : rationalPoints Q) : Prop :=
  ∀ v ∉ S, ∃ U : Subgroup (PlaceGroupPoints F Q v),
    IsCompact (U : Set (PlaceGroupPoints F Q v)) ∧ localSection x v ∈ U

def stableIndicator (hQ : IsConnectedReductive Q) (S : Finset (Place F))
    (x : rationalPoints Q) : ℂ := by
  classical
  exact if IsElliptic hQ x ∧ BoundedOutside S x then 1 else 0

variable {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

theorem CentralQuotient.place_surjective (h : CentralQuotient i q) (v : Place F) :
    Function.Surjective (G.affinePointsTarget q (placeCompletion F v)) := by
  cases v with
  | inl w =>
    exact inducedTorusQuotientPointSurjectivity F w.Completion Z G Q i q
      h.induced h.closed h.central h.source h.target h.quotient
  | inr v =>
    exact inducedTorusQuotientPointSurjectivity F (FiniteCompletion F v) Z G Q i q
      h.induced h.closed h.central h.source h.target h.quotient

/-- If the section already lies in the level almost everywhere, the conjugator
needed for (1.5) can be chosen upstairs with finite support. -/
theorem CentralQuotient.exists_conjugator (h : CentralQuotient i q) (S : Finset (Place F))
    (K : Levels Q) (x : rationalPoints Q) (hint : ∀ᶠ v in cofinite, localSection x v ∈ K v)
    (a : AdelicGroupPoints F Q) (ha : ConjugatesOutside S K x a) :
    ∃ g : AdelicGroupPoints F G, (∀ᶠ v in cofinite, atPlace F G v g = 1) ∧
      ConjugatesOutside S K x (AdelicGroupPoints.map F G Q q g) := by
  classical
  let := h.source.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  choose b hb using fun v => h.place_surjective v (atPlace F Q v a)
  let t : ∀ v, PlaceGroupPoints F G v := fun v => if localSection x v ∈ K v then 1 else b v
  have ht : ∀ᶠ v in cofinite, t v = 1 := hint.mono fun v hv => ite_eq_left hv
  obtain ⟨g, hg⟩ := exists_atPlace_eq_of_eventually_one F G t ht
  refine ⟨g, ht.mono fun v hv => (hg v).trans hv, ?_⟩
  intro v hv
  rw [atPlace_map, hg]
  by_cases hx : localSection x v ∈ K v
  · simpa only [t, ite_eq_left hx, map_one, one_mul, inv_one, mul_one] using hx
  · simpa only [t, ite_eq_right hx, hb] using ha v hv

end Places

section Tamagawa

open GroupScheme.AlgebraicFundamentalGroup

variable {F : Type} [Field F] [NumberField F] {G Q : GroupScheme (Spec (CommRingCat.of F))}

/-- Arithmetic expression for the absolute Tamagawa number in (1.7). -/
def tamagawaFactor (a : Choice F G) : ℚ :=
  Coefficient.tauOne (Elliptic.centreAction a) (Elliptic.centreAction_open a)

/-- In (1.7) the two choices concern the ambient group and its descendant,
with the ellipticity and boundedness tests made in the quotient. -/
def stableWeight (hQ : IsConnectedReductive Q) (S : Finset (Place F)) (x : rationalPoints Q)
    (q : G ⟶ Q) (a : Choice F G) (b : Choice F (descendant hQ x q)) : ℂ :=
  stableIndicator hQ S x * (tamagawaFactor a : ℂ) * (tamagawaFactor b : ℂ)⁻¹

end Tamagawa

end Langlands.Stabilization.Geometric.Descent
