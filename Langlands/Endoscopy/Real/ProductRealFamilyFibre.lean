import Langlands.Endoscopy.Real.ProductRealOrientedSupport

/-! # Special conjugacy and the two families of discrete occurrences -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive
open TorusCocycle

universe u v w r r'
variable {s : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ ψ : OrthogonalSection m χ}
  {e : Index s → ℤ}

theorem IntertwinerSign.one_symm (h : IntertwinerSign φ ψ 1) : IntertwinerSign ψ φ 1 := by
  obtain ⟨t,hd,ht⟩ := h
  refine ⟨t⁻¹,?_,fun w => ?_⟩
  · simp [map_inv, hd]
  · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ht, mul_inv_cancel_right]

theorem OrientedSpectrum.iff_special (he : OrientedSpectrum ψ e) :
    OrientedSpectrum φ e ↔ IntertwinerSign φ ψ 1 := by
  obtain ⟨hn,f,hf,_⟩ := id he
  obtain ⟨t,hd,ht⟩ := (OrientedSpectrum.iff_sign hn hf e).mp he
  rw [OrientedSpectrum.iff_sign hn hf, IntertwinerSign.transport t ht, hd]

theorem OrientedSpectrum.iff_opposite (hn : s.NO = 2 * (m + 1)) (he : OrientedSpectrum ψ e) :
    OrientedSpectrum φ (outerExponent hn e) ↔ IntertwinerSign φ ψ (-1) := by
  obtain ⟨_,f,hf,_⟩ := id he
  have he' : OrientedSpectrum ψ (outerExponent hn (outerExponent hn e)) := by
    rwa [outerExponent_twice]
  obtain ⟨t,hd,ht⟩ := (OrientedSpectrum.reflected_iff_sign hn hf _).mp he'
  rw [OrientedSpectrum.iff_sign hn hf, IntertwinerSign.transport t ht, hd]

namespace Frame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)
  {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {x y : RealSum} {k l : s.I → ℕ} {D : RealData.{r} s} {E : RealData.{r'} s}

/-- Occurrences whose exponent gives the specified special class after reflecting the
coordinate of half-sum zero. The character in the occurrence uses the original exponent. -/
def ReflectedFamily (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (hn : s.NO = 2 * (m + 1))
    (φ : OrthogonalSection m χ) (π : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ e : Index s → ℤ, OrientedSpectrum φ (outerExponent hn e) ∧
    DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π

theorem orientedFamily_congr (htp : IntertwinerSign φ ψ 1) :
    F.OrientedFamily μ φ π ↔ F.OrientedFamily μ ψ π := by
  constructor <;> rintro ⟨e,he,ho⟩
  · exact ⟨e,he.iff_special.mpr htp.one_symm,ho⟩
  · exact ⟨e,he.iff_special.mpr htp,ho⟩

theorem reflectedFamily_iff_orientedFamily (hn : s.NO = 2 * (m + 1))
    (htp : IntertwinerSign φ ψ (-1)) : F.ReflectedFamily μ hn φ π ↔ F.OrientedFamily μ ψ π := by
  constructor <;> rintro ⟨e,he,ho⟩
  · have hi : IntertwinerSign ψ φ (-1) := by
      obtain ⟨t,hd,ht⟩ := htp
      refine ⟨t⁻¹,?_,fun w => ?_⟩
      · simp [map_inv, hd]
      · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ht, mul_inv_cancel_right]
    exact ⟨e,by simpa only [outerExponent_twice] using (he.iff_opposite hn).mpr hi,ho⟩
  · exact ⟨e,(he.iff_opposite hn).mpr htp,ho⟩

theorem orientedFamily_or_reflected (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    F.OrientedFamily μ φ π ∨ F.ReflectedFamily μ (h.degree hx) φ π ↔ F.SpectralFamily μ x π := by
  constructor
  · rintro (⟨e,he,ho⟩ | ⟨e,he,ho⟩)
    · exact ⟨e,he.signed h hx,ho⟩
    · exact ⟨e,(OrientedSpectrum.or_reflected h hx e).mp (.inr he),ho⟩
  · rintro ⟨e,he,ho⟩
    rcases (OrientedSpectrum.or_reflected h hx e).mpr he with he' | he'
    · exact .inl ⟨e,he',ho⟩
    · exact .inr ⟨e,he',ho⟩

variable [μ.IsHaarMeasure]

include hc ht hP in
theorem orientedFamily_meet (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (h' : MatchesOrthogonal y ψ) (hy : Discrete E y l) :
    (∃ π : HilbertRepresentation.{v,w} G, F.OrientedFamily μ φ π ∧ F.OrientedFamily μ ψ π) ↔
      IntertwinerSign φ ψ 1 := by
  constructor
  · rintro ⟨π,hπ,e,he,ho⟩
    exact he.iff_special.mp (hπ.oriented hc ht hP hind h hx
      (F.weightLift_differential hc ht hP hy (he.signed h' hy)) ho)
  · intro htp
    obtain ⟨π,hπ⟩ := orientedFamily_nonempty.{u,v,w,r} hc ht hP hind h hx μ
    exact ⟨π,hπ,(orientedFamily_congr htp).mp hπ⟩

include hc ht hP in
theorem orientedFamily_and_reflected (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    F.OrientedFamily μ φ π ∧ F.ReflectedFamily μ (h.degree hx) φ π ↔
      F.SpectralFamily μ x π ∧ φ.Stable := by
  constructor
  · rintro ⟨hπ,e,he,ho⟩
    have hs := (OrientedSpectrum.or_reflected h hx e).mp (.inr he)
    have ht' := hπ.oriented hc ht hP hind h hx (F.weightLift_differential hc ht hP hx hs) ho
    exact ⟨⟨e,hs,ho⟩,(OrientedSpectrum.and_reflected h hx hs).mp ⟨ht',he⟩⟩
  · rintro ⟨⟨e,he,ho⟩,hs⟩
    obtain ⟨ha,hb⟩ := (OrientedSpectrum.and_reflected h hx he).mpr hs
    exact ⟨⟨e,ha,ho⟩,⟨e,hb,ho⟩⟩

include hc ht hP in
theorem reflectedFamily_nonempty (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ π : HilbertRepresentation.{v,w} G, F.ReflectedFamily μ (h.degree hx) φ π := by
  obtain ⟨e,he⟩ := OrientedSpectrum.exists_exponent h hx
  have hs := (outerExponent_spectrum (h.degree hx) e).mpr (he.signed h hx)
  obtain ⟨p,b,_,hl⟩ := F.exists_position hx hs
  obtain ⟨π,hπ⟩ := F.realize_position hx.chamber ht hP
    (F.standardCoroots (connectedRealPointsInnerType A G R hc) ht hP hind) p b hc μ
  refine ⟨π,outerExponent (h.degree hx) e,?_,?_⟩
  · rwa [outerExponent_twice]
  · rwa [hl]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
