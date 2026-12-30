import Langlands.Endoscopy.Real.ProductRealRotationTraceLocus
import Langlands.Endoscopy.Real.RealEllipticOrbitProof

/-! # Intrinsic elliptic entries on the full orthogonal group -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EvenOrthogonal EllipticPlanes EllipticCohomology

variable {m : ℕ} {s t : PairSigns m} {d : ℝˣ} {e : Chart d s} {f : Chart d t}
  {δ γ : full m d} {u v : CompactElliptic m} {b : Half m → ℕ}

private theorem compose_bijective (w : SignedOrder m) : Function.Bijective w.compose := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have h' := congrArg SignedOrder.reverse h
  rw [SignedOrder.reverse_compose,SignedOrder.reverse_compose] at h'
  have he := congrArg (fun z => (z.divide w.reverse).reverse) h'
  simpa only [SignedOrder.divide_compose,SignedOrder.reverse_reverse] using he

theorem twistedEntry_conjugate (E : ComplexChart e) (F : ComplexChart f)
    (hδ : E.Realizes δ u) (hγ : F.Realizes γ v) (hu : u ∈ simpleCoordinates m)
    (hg : SOConjugate δ γ) (hb : b none = 0) (y : PairSigns m) :
    twistedEntry s b u y = twistedEntry t b v y := by
  obtain ⟨w,hw,hs⟩ := ((realEllipticOrbit m d s t e f E F).2 u v δ γ hδ hγ hu).mp hg
  have hx (i : Fin m) : u (some i) = w.pullCircle v (some i) := by
    have he := (hw i).trans (EllipticSliced.tuple_matches v w i).symm
    exact Circle.ext (congrArg Units.val he)
  unfold twistedEntry
  congr 1
  refine Fintype.sum_equiv (Equiv.ofBijective _ (compose_bijective w)) _ _ fun x => ?_
  simp only [Equiv.ofBijective_apply,SignedOrder.pullSigns_compose,← hs,
    EllipticSliced.character_compose hb w x hx]

/-- The signs and compact coordinates are witnessed by a real chart and a compatible
complex chart. The twisted element must have simple spectrum. -/
def RegularCoordinates (δ : full m d) (a : PairSigns m × CompactElliptic m) : Prop :=
  (∃ (e : Chart d a.1) (E : ComplexChart e), E.Realizes δ a.2) ∧ a.2 ∈ simpleCoordinates m

theorem exists_regularCoordinates_iff : (∃ a, RegularCoordinates δ a) ↔
    ∃ s : PairSigns m, δ ∈ regularChartSet d s := by
  constructor
  · rintro ⟨⟨s,u⟩,⟨e,E,h⟩,hu⟩
    exact ⟨s,e,E,u,h,hu⟩
  · rintro ⟨s,e,E,u,h,hu⟩
    exact ⟨(s,u),⟨e,E,h⟩,hu⟩

theorem RegularCoordinates.conjugate {a : PairSigns m × CompactElliptic m}
    (ha : RegularCoordinates δ a) (g : full m d) : RegularCoordinates (g * δ * g⁻¹) a := by
  obtain ⟨⟨e,E,h⟩,hu⟩ := ha
  obtain ⟨F⟩ := realEllipticComplexification m d a.1 (e.conjugate g)
  refine ⟨⟨e.conjugate g,F,(F.realizes_iff_realMirror _ _).mpr ?_⟩,hu⟩
  rw [(E.realizes_iff_realMirror _ _).mp h]
  simpa only [e.conjugate_transport] using E.transport_twisted_real F a.2

/-- One choice of regular coordinates. The default outside the locus is immaterial. -/
def selectedCoordinates (δ : full m d) : PairSigns m × CompactElliptic m :=
  if h : ∃ a, RegularCoordinates δ a then h.choose else (1,1)

theorem selectedCoordinates_spec (h : ∃ a, RegularCoordinates δ a) :
    RegularCoordinates δ (selectedCoordinates δ) := by
  rw [selectedCoordinates,dite_eq_left h]
  exact h.choose_spec

/-- The twisted entry computed in selected coordinates and extended by zero. -/
def regularEntry (b : Half m → ℕ) (y : PairSigns m) (δ : full m d) : ℂ :=
  if ∃ a, RegularCoordinates δ a then
    twistedEntry (selectedCoordinates δ).1 b (selectedCoordinates δ).2 y else 0

theorem regularEntry_eq (hb : b none = 0) (y : PairSigns m)
    {a : PairSigns m × CompactElliptic m} (ha : RegularCoordinates δ a) :
    regularEntry b y δ = twistedEntry a.1 b a.2 y := by
  have h := Exists.intro _ ha
  rw [regularEntry,ite_eq_left h]
  obtain ⟨⟨e,E,he⟩,hu⟩ := selectedCoordinates_spec h
  obtain ⟨⟨f,F,hf⟩,_⟩ := ha
  exact twistedEntry_conjugate E F he hf hu ⟨1,by simp⟩ hb y

theorem regularEntry_conjugate (hb : b none = 0) (y : PairSigns m) (g : full m d) :
    regularEntry b y (g * δ * g⁻¹) = regularEntry b y δ := by
  by_cases h : ∃ a, RegularCoordinates δ a
  · obtain ⟨a,ha⟩ := h
    rw [regularEntry_eq hb y (ha.conjugate g),regularEntry_eq hb y ha]
  · have h' : ¬ ∃ a, RegularCoordinates (g * δ * g⁻¹) a := by
      rintro ⟨a,ha⟩
      exact h ⟨a,by simpa [mul_assoc] using ha.conjugate g⁻¹⟩
    simp only [regularEntry,ite_eq_right h,ite_eq_right h']

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
