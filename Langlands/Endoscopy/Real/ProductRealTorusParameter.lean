import Langlands.Endoscopy.Real.ProductRealTorusCompare
import Langlands.Endoscopy.Real.ProductRealPullback

/-! # A compact Cartan criterion using the full Weil class -/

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

local notation "W" => R.cartanWeylGroup 𝔥
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {α : LRep .archimedean RealWeil (2 * (s.NS / 2))}
  {β : LRep .archimedean RealWeil s.NO} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}

/-- The genuine character comes, up to real Weyl transport, from a compact torus
cocycle whose corrected standard lift represents the prescribed Weil class. -/
def CocycleParameter (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hQ : R.IsCartanPositiveSystem 𝔥 Q) (β : LRep .archimedean RealWeil s.NO)
    (τ : R.rhoCover 𝔥 Q →* ℂˣ) : Prop :=
  R.IsGenuineRhoCoverCharacter 𝔥 Q τ ∧ ∃ (w : W) (b : TorusCocycle s),
    lClassOf b.lift = lClassOf β ∧ τ.comp (rhoCoverWeylMap hc ht.isThetaStableCartan hQ w) =
      R.rhoCoverCharacter 𝔥 Q (adapt P Q (b.character.toMonoidHom.comp (F.toTorus hc ht)))

theorem cocycleParameter_congr {γ : LRep .archimedean RealWeil s.NO}
    (h : lClassOf β = lClassOf γ) :
    F.CocycleParameter hc ht hQ β τ ↔ F.CocycleParameter hc ht hQ γ τ := by
  unfold CocycleParameter
  rw [h]

theorem CocycleParameter.based (hb : F.CocycleParameter hc ht hQ β τ) :
    F.BasedParameter hc ht hQ β τ := by
  obtain ⟨w,b,he,hw⟩ := hb.2
  exact ⟨hb.1,w,b.character.toMonoidHom,b.lift_circle.symm.trans (weilCircleTrace_congr he),hw⟩

theorem BasedParameter.cocycle (hb : F.BasedParameter hc ht hQ β τ) (hx : Discrete D x k)
    (hf : AngularFactors s x α β) : F.CocycleParameter hc ht hQ β τ := by
  obtain ⟨w,χ,htr,hw⟩ := hb.2
  obtain ⟨e,rfl,he⟩ := (basedTrace_iff hx hf χ).mp htr
  refine ⟨hb.1,w,TorusCocycle.ofWeights e,?_,?_⟩
  · exact ((TorusCocycle.ofWeights e).lift_class_iff hx hf).mpr
      ⟨e,(TorusCocycle.cohomologous_iff _ _).mpr rfl,he⟩
  · rwa [TorusCocycle.character_ofWeights]

include hP in
theorem cocycleParameter_iff_spectral (hx : Discrete D x k) (hf : AngularFactors s x α β) :
    F.CocycleParameter hc ht hQ β τ ↔ F.SpectralParameter hc ht x τ := by
  constructor
  · intro hb
    exact (hb.based hc ht hQ).spectral hc ht hP hQ hx hf
  · intro hs
    exact (hs.based hc ht hP hQ hx hf).cocycle hc ht hQ hx hf

include hP in
theorem CocycleParameter.occurs (hb : F.CocycleParameter hc ht hQ β τ) (hx : Discrete D x k)
    (hf : AngularFactors s x α β) (hind : LinearIndependent ℝ F.form)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hn : c ≠ 0) (h : StrongFormula Q (rhoCoverCharacterToBase hb.1) Θ c) :
    F.SpectralFamily μ x π :=
  (hb.based hc ht hQ).occurs hc ht hP hQ hx hf hind hπ hΘ hn h

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
