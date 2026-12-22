import Langlands.Endoscopy.Real.ProductRealOrientation
import Langlands.Endoscopy.Real.RealTorusCentralizerStatement

/-! # The spectrum selected by an individual special orthogonal class -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real

open Parameter Weil.Archimedean

variable {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {f f' : EllipticLift m χ}

/-- The coordinates in the definition determine the lift, including its Weil component. -/
theorem IsEllipticLift.unique (hf : IsEllipticLift f) (hf' : IsEllipticLift f') : f = f' := by
  apply MonoidHom.ext
  intro y
  have hr := (hf.1 y).trans (hf'.1 y).symm
  have hs : EvenOrthogonal.standard m χ (f y) = EvenOrthogonal.standard m χ (f' y) := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply (torusPairs m).injective
    funext i
    exact (hf.2 y v i).trans (hf'.2 y v i).symm
  change (f y).left.val * EvenOrthogonal.component m (1 : ℂˣ) (χ (f y).right) =
    (f' y).left.val * EvenOrthogonal.component m (1 : ℂˣ) (χ (f' y).right) at hs
  rw [hr] at hs
  exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel hs)) hr

namespace ProductGlobalization.Cartan

open CM TorusCocycle

universe u
variable {s : Shape} {c d : TorusCocycle s} {hn : s.NO = 2 * (m + 1)}
  {x : RealSum} {k : s.I → ℕ} {D : RealData.{u} s} {e : Index s → ℤ}

theorem TorusCocycle.Factors.congr (h : c.Factors hn f φ) (hf : IsEllipticLift f)
    (hd : d.Cohomologous c) : d.Factors hn f φ := by
  obtain ⟨t,ht⟩ := (cohomologous_iff_elliptic d c (chamberOrder hn)).mp hd
  obtain ⟨g,hg⟩ := h
  refine ⟨hf.dualMap t * g,fun w => ?_⟩
  rw [map_mul, hf.inl_dualMap, mul_assoc, hg, ← mul_assoc, ← map_mul, ht, map_mul, mul_assoc]

/-- Exponents whose normalized cocycle gives the given special orthogonal class. -/
def OrientedSpectrum (φ : OrthogonalSection m χ) (e : Index s → ℤ) : Prop :=
  ∃ (hn : s.NO = 2 * (m + 1)) (f : EllipticLift m χ), IsEllipticLift f ∧ (ofWeights e).Factors hn f φ

namespace OrientedSpectrum

theorem iff_factors (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f) :
    OrientedSpectrum φ e ↔ (ofWeights e).Factors hn f φ := by
  refine ⟨?_,fun h => ⟨hn,f,hf,h⟩⟩
  rintro ⟨_,g,hg,h⟩
  rwa [hf.unique hg]

theorem or_reflected (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (e : Index s → ℤ) :
    OrientedSpectrum φ e ∨ OrientedSpectrum φ (outerExponent (h.degree hx) e) ↔ SignedSpectrum x e := by
  obtain ⟨f,hf,_,_⟩ := realTorusLift m χ (h.sign_j hx)
  rw [iff_factors (h.degree hx) hf, iff_factors (h.degree hx) hf, pair_iff _ hf e h hx]

theorem signed (he : OrientedSpectrum φ e) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    SignedSpectrum x e := (or_reflected h hx e).mp (.inl he)

theorem and_reflected (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (he : SignedSpectrum x e) :
    OrientedSpectrum φ e ∧ OrientedSpectrum φ (outerExponent (h.degree hx) e) ↔ φ.Stable := by
  obtain ⟨f,hf,_,_⟩ := realTorusLift m χ (h.sign_j hx)
  rw [iff_factors (h.degree hx) hf, iff_factors (h.degree hx) hf, both_iff_stable _ hf h hx he]

theorem iff_signed (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hs : φ.Stable) :
    OrientedSpectrum φ e ↔ SignedSpectrum x e :=
  ⟨fun he => he.signed h hx,fun he => ((and_reflected h hx he).mpr hs).1⟩

theorem exists_exponent (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    ∃ e : Index s → ℤ, OrientedSpectrum φ e := by
  rcases (or_reflected h hx hx.chamber.ordered).mpr (hx.chamber.ordered_spectrum hx) with he | he <;>
    exact ⟨_,he⟩

end OrientedSpectrum

theorem TorusCocycle.factors_iff_oriented (c : TorusCocycle s) (hn : s.NO = 2 * (m + 1))
    (hf : IsEllipticLift f) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    c.Factors hn f φ ↔ ∃! e : Index s → ℤ, c.Cohomologous (ofWeights e) ∧ OrientedSpectrum φ e := by
  constructor
  · intro hc
    obtain ⟨_,_,ha⟩ := hx.angularFactors
    obtain ⟨e,he,_⟩ := (c.lift_class_iff hx ha).mp (hc.class_eq hf (ha.matches_iff.mp h))
    have hd := (cohomologous_iff _ _).mpr ((cohomologous_iff _ _).mp he).symm
    refine ⟨e,⟨he,hn,f,hf,hc.congr hf hd⟩,fun j hj => torusBase_injective ?_⟩
    exact ((c.cohomologous_ofWeights j).mp hj.1).symm.trans ((c.cohomologous_ofWeights e).mp he)
  · rintro ⟨_,⟨he,ho⟩,_⟩
    exact ((OrientedSpectrum.iff_factors hn hf).mp ho).congr hf he

end ProductGlobalization.Cartan
end Langlands.Endoscopy.Real
