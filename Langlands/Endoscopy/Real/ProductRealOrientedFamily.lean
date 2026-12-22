import Langlands.Endoscopy.Real.ProductRealOrientedSpectrum
import Langlands.Endoscopy.Real.ProductRealEllipticCharacter

/-! # Discrete occurrences at a specified even orthogonal orientation -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ} {Θ : R.zeroGroup → ℂ} {c : ℂ}

open TorusCocycle

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ
local notation "ε" => cartanWeylSignature hc hh (P := Q)

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {e : Index s → ℤ}

/-- Discrete occurrences whose exponent factors the specified special class. -/
def OrientedFamily (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (φ : OrthogonalSection m χ)
    (π : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ e : Index s → ℤ, OrientedSpectrum φ e ∧ DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π

theorem OrientedFamily.spectral (hπ : F.OrientedFamily μ φ π) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) : F.SpectralFamily μ x π := by
  obtain ⟨e,he,ho⟩ := hπ
  exact ⟨e,he.signed h hx,ho⟩

theorem orientedFamily_iff (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hs : φ.Stable) :
    F.OrientedFamily μ φ π ↔ F.SpectralFamily μ x π := by
  simp only [OrientedFamily, SpectralFamily, OrientedSpectrum.iff_signed h hx hs]

include hc ht hP in
theorem realize_oriented (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) (he : OrientedSpectrum φ e) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ π : HilbertRepresentation.{v,w} G, DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π := by
  obtain ⟨p,b,_,hl⟩ := F.exists_position hx (he.signed h hx)
  rw [hl]
  exact F.realize_position hx.chamber ht hP (F.standardCoroots hI ht hP hind) p b hc μ

include hc ht hP in
theorem orientedFamily_nonempty (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ π : HilbertRepresentation.{v,w} G, F.OrientedFamily μ φ π := by
  obtain ⟨e,he⟩ := OrientedSpectrum.exists_exponent h hx
  obtain ⟨π,hπ⟩ := realize_oriented.{u,v,w,r} hc ht hP hind h hx he μ
  exact ⟨π,e,he,hπ⟩

private theorem weyl_one (t : R.rhoCover 𝔥 Q) : wm 1 t = t := by
  let N := Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
  change wm ((1 : N) : Wc) t = t
  rw [rhoCoverWeylMap_mk, rhoCoverWeylHom_one]

theorem ellipticParameter_of_oriented (he : OrientedSpectrum φ e) {w : Wc}
    (hw : τ.comp (wm w) = F.ellipticCharacter hc ht Q e) : F.EllipticParameter hc ht hQ φ τ := by
  have hg := F.ellipticCharacter_genuine (Q := Q) hc ht e
  rw [← hw] at hg
  have hg' : R.IsGenuineRhoCoverCharacter 𝔥 Q ((τ.comp (wm w)).comp (wm w⁻¹)) :=
    isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh (w⁻¹).out hQ hg
  have hi : (τ.comp (wm w)).comp (wm w⁻¹) = τ := by
    refine MonoidHom.ext fun t => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← rhoCoverWeylMap_mul, inv_mul_cancel,
      weyl_one hc ht hQ]
  rw [hi] at hg'
  obtain ⟨hn,f,hf,hb⟩ := he
  refine ⟨hg',w,ofWeights e,hn,f,hf,hb,?_⟩
  rw [character_ofWeights]
  exact hw

theorem ellipticParameter_oriented (F : Frame R 𝔥 P s) (he : OrientedSpectrum φ e) :
    F.EllipticParameter hc ht hQ φ (F.ellipticCharacter hc ht Q e) := by
  refine ellipticParameter_of_oriented hc ht hQ he (w := 1) ?_
  exact MonoidHom.ext fun t => by rw [MonoidHom.comp_apply, weyl_one hc ht hQ]

theorem ellipticParameter_iff_oriented (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    F.EllipticParameter hc ht hQ φ τ ↔ ∃ (w : Wc) (e : Index s → ℤ),
      OrientedSpectrum φ e ∧ τ.comp (wm w) = F.ellipticCharacter hc ht Q e := by
  constructor
  · rintro ⟨_,w,b,hn,f,hf,hb,hw⟩
    obtain ⟨e,⟨he,ho⟩,_⟩ := (b.factors_iff_oriented hn hf h hx).mp hb
    rw [(cohomologous_ofWeights _ _).mp he] at hw
    exact ⟨w,e,ho,hw⟩
  · rintro ⟨w,e,he,hw⟩
    exact ellipticParameter_of_oriented hc ht hQ he hw

include hP in
theorem EllipticParameter.oriented_unique (hτ : F.EllipticParameter hc ht hQ φ τ)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    ∃ w : Wc, ∃! e : Index s → ℤ, OrientedSpectrum φ e ∧
      τ.comp (wm w) = F.ellipticCharacter hc ht Q e := by
  obtain ⟨w,e,he,hw⟩ := (ellipticParameter_iff_oriented hc ht hQ h hx).mp hτ
  exact ⟨w,e,⟨he,hw⟩,fun d hd => ellipticCharacter_inj hc ht hP hQ hind hx
    (hd.1.signed h hx) (he.signed h hx) (hd.2.symm.trans hw)⟩

include hP in
/-- Preserve the particular exponent of a Weyl translate when extracting occurrence. -/
theorem occurs_translate (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ)
    (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k) (he : SignedSpectrum x e)
    {w : Wc} (hw : τ.comp (wm w) = F.ellipticCharacter hc ht Q e)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hn : c ≠ 0) (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) :
    DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π := by
  obtain ⟨p,b,_,hl,hb⟩ := F.torusBase_position hc ht hx he
  have hg' : R.IsGenuineRhoCoverCharacter 𝔥 Q (τ.comp (wm w)) :=
    isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh w.out hQ hg
  have hb' : rhoCoverCharacterToBase hg' = adapt P Q (F.base k p b) := by
    refine MonoidHom.ext fun t => ?_
    obtain ⟨y,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 Q t
    change rhoCoverCharacterToBase hg' y.val.1 = adapt P Q (F.base k p b) y.val.1
    rw [rhoCoverCharacterToBase_apply, hw, ellipticCharacter, hb, rhoCoverCharacter_apply,
      mul_div_cancel_left]
  have hf' := StrongFormula.weyl hc ht hQ hf w hg'
  rw [hb'] at hf'
  have hr := F.regular_position hx.chamber ht hP (F.standardCoroots hI ht hP hind) p b
  have hε : ε w ≠ 0 := by unfold cartanWeylSignature imaginarySignature; simp
  rw [hl]
  exact StrongFormula.occurs hc hP (StrongFormula.of_adapt hc ht hP hQ hf') ht
    (F.continuous_base _ _ _) (mul_ne_zero (mul_ne_zero hn hε) (by simp)) hπ hΘ
    (F.differential k p b hh hP) hr

include hP in
theorem EllipticParameter.oriented_occurs (hτ : F.EllipticParameter hc ht hQ φ τ)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hn : c ≠ 0) (hf : StrongFormula Q (rhoCoverCharacterToBase hτ.1) Θ c) :
    F.OrientedFamily μ φ π := by
  obtain ⟨w,e,he,hw⟩ := (ellipticParameter_iff_oriented hc ht hQ h hx).mp hτ
  exact ⟨e,he,occurs_translate hc ht hP hQ hτ.1 hind hx (he.signed h hx) hw hπ hΘ hn hf⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
