import Langlands.Endoscopy.Real.ProductRealTorusParameter
import Langlands.Endoscopy.Real.ProductRealTorusFactor

/-! # The genuine Cartan parameter from elliptic factorization -/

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

local notation "Wc" => R.cartanWeylGroup 𝔥
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {α : LRep .archimedean RealWeil (2 * (s.NS / 2))}
  {β : LRep .archimedean RealWeil s.NO} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
variable {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

/-- A real Weyl translate of the genuine character comes from a compact torus
cocycle through which the given orthogonal L-section factors. -/
def EllipticParameter (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hQ : R.IsCartanPositiveSystem 𝔥 Q) (φ : OrthogonalSection m χ)
    (τ : R.rhoCover 𝔥 Q →* ℂˣ) : Prop :=
  R.IsGenuineRhoCoverCharacter 𝔥 Q τ ∧ ∃ (w : Wc) (b : TorusCocycle s)
    (hn : s.NO = 2 * (m + 1)) (f : EllipticLift m χ), IsEllipticLift f ∧ b.Factors hn f φ ∧
      τ.comp (rhoCoverWeylMap hc ht.isThetaStableCartan hQ w) =
        R.rhoCoverCharacter 𝔥 Q (adapt P Q (b.character.toMonoidHom.comp (F.toTorus hc ht)))

theorem EllipticParameter.cocycle (he : F.EllipticParameter hc ht hQ φ τ)
    (hβ : IsOrthogonalImage φ.toFull β) : F.CocycleParameter hc ht hQ β τ := by
  obtain ⟨w,b,hn,f,hf,hb,hw⟩ := he.2
  exact ⟨he.1,w,b,hb.class_eq hf hβ,hw⟩

theorem CocycleParameter.elliptic (he : F.CocycleParameter hc ht hQ β τ)
    (hβ : IsOrthogonalImage φ.toFull β) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) : F.EllipticParameter hc ht hQ φ τ := by
  obtain ⟨w,b,hb,hw⟩ := he.2
  obtain ⟨f,hf,_,_⟩ := TorusCocycle.exists_ellipticLift hφ hfin
  exact ⟨he.1,w,b,hβ.degree,f,hf,(b.factors_iff_class_of_stable hf hβ hφ hfin hs).mpr hb,hw⟩

/-- Under the stable discrete hypotheses the same torus cocycle works for every
elliptic lift, keeping the real Weyl transport fixed. -/
theorem EllipticParameter.uniform (he : F.EllipticParameter hc ht hQ φ τ)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) :
    ∃ (w : Wc) (b : TorusCocycle s) (hn : s.NO = 2 * (m + 1)),
      (∀ f : EllipticLift m χ, IsEllipticLift f → b.Factors hn f φ) ∧
      τ.comp (rhoCoverWeylMap hc ht.isThetaStableCartan hQ w) =
        R.rhoCoverCharacter 𝔥 Q (adapt P Q (b.character.toMonoidHom.comp (F.toTorus hc ht))) := by
  obtain ⟨w,b,hn,f,hf,hb,hw⟩ := he.2
  refine ⟨w,b,hn,fun g hg => ?_,hw⟩
  exact (b.factors_iff_class_of_stable hg (hb.image hf) hφ hfin hs).mpr rfl

include hP in
theorem ellipticParameter_iff_spectral (hβ : IsOrthogonalImage φ.toFull β)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) (hx : Discrete D x k)
    (ha : AngularFactors s x α β) :
    F.EllipticParameter hc ht hQ φ τ ↔ F.SpectralParameter hc ht x τ := by
  rw [← cocycleParameter_iff_spectral hc ht hP hQ hx ha]
  exact ⟨fun he => he.cocycle hc ht hQ hβ,fun he => he.elliptic hc ht hQ hβ hφ hfin hs⟩

include hP in
theorem EllipticParameter.occurs (he : F.EllipticParameter hc ht hQ φ τ)
    (hβ : IsOrthogonalImage φ.toFull β) (hx : Discrete D x k) (ha : AngularFactors s x α β)
    (hind : LinearIndependent ℝ F.form) (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) (hn : c ≠ 0)
    (h : StrongFormula Q (rhoCoverCharacterToBase he.1) Θ c) : F.SpectralFamily μ x π :=
  (he.cocycle hc ht hQ hβ).occurs hc ht hP hQ hx ha hind hπ hΘ hn h

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
