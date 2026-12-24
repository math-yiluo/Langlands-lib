import Langlands.Stabilization.Elliptic.TorusPlacePairing

/-! # From placewise torus localization to the product in decomposition coordinates -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Elliptic.LocalTorusComparison

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality
open TransferFactor.Global TwistedConjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Assembly

variable (F : Type) [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "W" => {w : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal w}

/-- Local classes in intrinsic coordinates at all places. -/
def placeClasses
    (cF : ∀ v : FinitePlace F, LocalTorusH1 F (FiniteCompletion F v) T)
    (cR : ∀ w : W, LocalTorusH1 F w.1.Completion T) : ∀ v, PlaceH1 T v
  | .inl w => if hw : w.IsReal then classEquiv F w.Completion T (cR ⟨w, hw⟩) else 1
  | .inr v => classEquiv F (FiniteCompletion F v) T (cF v)

private theorem local_projection (v : Places F) (b : Γ → OverAdeles F T.toGrp)
    (c : LocalTorusH1 F (Completion F v) T)
    (hc : IsLocalComponent F (Completion F v) T (placeProjection F v) (standardEmbeddings F v) b c) :
    ∃ (z : Cocycle Gal(AlgebraicClosure (Completion F v)/Completion F v)
        (Lie.AffinePoints (localTorus T v).toGrp (AlgebraicClosure (Completion F v))))
      (hz : IsLocallyConstant z.val), lcClass z hz = classEquiv F (Completion F v) T c ∧
        ∀ σ, z.val σ = geometricComponent T v (standardEmbeddings F v)
          (b (decompositionMonoidHom (Completion F v) (standardEmbeddings F v) σ)) := by
  obtain ⟨z, hz, rfl, he⟩ := hc
  let a := (pointEquiv F (Completion F v) T).toMonoidHom
  exact ⟨mapCocycle a (pointEquiv_smul F (Completion F v) T) z, hz.comp a, rfl,
    fun σ => congrArg a (he σ)⟩

/-- The local and global classes are the projections of the same adelic cocycle. -/
theorem assembled (b : Γ → OverAdeles F T.toGrp) (hb : IsAdelicCocycle F T b)
    (z : Cocycle Γ (TorusAdeleQuotient F T)) (hz : IsLocallyConstant z.val)
    (he : ∀ σ, QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (b σ) = z.val σ)
    (cF : ∀ v : FinitePlace F, LocalTorusH1 F (FiniteCompletion F v) T)
    (cR : ∀ w : W, LocalTorusH1 F w.1.Completion T)
    (hf : ∀ v, IsFiniteComponent F T v b (cF v)) (hr : ∀ w, IsRealComponent F T w b (cR w)) :
    IsAssembled T (standardEmbeddings F) (lcClass z hz) (placeClasses F T cF cR) := by
  refine ⟨b, hb.1, hb.2, ⟨z, hz, rfl, fun σ => (he σ).symm⟩, ?_⟩
  rintro (w | v)
  · rw [placeClasses]
    split
    · next hw => exact local_projection F T (.inl w) b (cR ⟨w, hw⟩) (hr ⟨w, hw⟩)
    next hw =>
      refine ⟨⟨1, fun σ τ => by simp⟩, IsLocallyConstant.one, rfl, ?_⟩
      intro σ
      have hσ : σ = 1 := GaloisCohomology.eq_one_of_isComplex w
        (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw) σ
      have h1 : b 1 = 1 := by
        have h := hb.2 1 1
        rw [one_mul, TensorGaloisPoint.conjugate_one] at h
        exact mul_left_cancel (h.symm.trans (mul_one _).symm)
      rw [hσ, map_one, h1, map_one]
      rfl
  exact local_projection F T (.inr v) b (cF v) (hf v)

/-- A function of finite and real places extended by one at the complex places. -/
def placeValues (f : FinitePlace F → ℂˣ) (r : W → ℂˣ) : Places F → ℂˣ
  | .inl w => if hw : w.IsReal then r ⟨w, hw⟩ else 1
  | .inr v => f v

theorem placeValues_prod (f : FinitePlace F → ℂˣ) (r : W → ℂˣ) (S : Finset (FinitePlace F))
    (hf : ∀ v ∉ S, f v = 1) :
    (∏ᶠ v, placeValues F f r v) = (∏ v ∈ S, f v) * ∏ᶠ w, r w := by
  classical
  let s := (Finset.univ : Finset (NumberField.InfinitePlace F)).disjSum S
  have hs : Function.mulSupport (placeValues F f r) ⊆ (s : Set (Places F)) := by
    rintro (w | v) hv
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    exact Finset.inr_mem_disjSum.mpr (Classical.byContradiction fun hn => hv (hf v hn))
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Finset.prod_disjSum, mul_comm,
    finprod_eq_prod_of_fintype]
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : NumberField.InfinitePlace F => w.IsReal)]
  have h : (∏ w : {w : NumberField.InfinitePlace F // ¬w.IsReal},
      placeValues F f r (.inl w.1)) = 1 := Finset.prod_eq_one fun w _ => by
    rw [placeValues, dite_eq_right w.2]
  rw [h, mul_one]
  exact Finset.prod_congr rfl fun w _ => by rw [placeValues, dite_eq_left w.2]

end Assembly

/-- A product identity for the standard embeddings and an already normalized adelic pairing
suffices to give the natural families in decomposition coordinates. -/
theorem compatibility_of_standard
    (h : ∀ (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
      IsTorus T.toGrp → ∀ e : TorusAdeleH1 F T ≃* (Components (geometricAction F T) →* ℂˣ),
      (∀ y κ v, e y (component (geometricAction F T) κ) = v ↔ HasAdelicTorusValue F T y κ v) →
      ∀ (y : TorusAdeleH1 F T) (x : ∀ v, PlaceH1 T v), IsAssembled T (standardEmbeddings F) y x →
      ∀ (κ : fixedDual (geometricAction F T)) (d : Places F → ℂˣ),
      (∀ v, PairsAt T (standardEmbeddings F) κ v (x v) (d v)) →
      e y (component _ κ) = ∏ᶠ v, d v) : AdelicTorusLocalCompatibilityStatement := by
  intro F _ _
  choose eF hnF heF using finite_family F
  choose eR hnR heR using real_family F
  refine ⟨fun T v => eF v T, fun T w => eR w T,
    fun T hT => ⟨fun v => (heF v T hT).1, fun w => (heR w T hT).1⟩, hnF, hnR, ?_⟩
  intro T hT e he b hb z hz hq S cF cR hf hr hs κ
  let f := fun v => eF v T (cF v) (localComponent F T (finiteDecomposition F v) κ)
  let r := fun w => eR w T (cR w) (localComponent F T (realDecomposition F w) κ)
  have hS : ∀ v ∉ S, f v = 1 := by
    intro v hv
    unfold f
    rw [hs v hv, map_one]
    rfl
  refine (h F T hT e he _ _ (assembled F T b hb z hz hq cF cR hf hr) κ
    (placeValues F f r) ?_).trans (placeValues_prod F f r S hS)
  rintro (w | v)
  · rw [placeClasses, placeValues]
    by_cases hw : w.IsReal
    · rw [dite_eq_left hw, dite_eq_left hw]
      exact ((heR ⟨w, hw⟩ T hT).2 κ (cR ⟨w, hw⟩) (r ⟨w, hw⟩)).mpr rfl
    rw [dite_eq_right hw, dite_eq_right hw]
    exact (complex_value F T hT κ w hw (standardEmbeddings F) 1).mpr rfl
  exact ((heF v T hT).2 κ (cF v) (f v)).mpr rfl

/-- The placewise localization theorem for the transfer-factor pairing implies the adelic
compatibility formula for the natural local isomorphisms. -/
theorem compatibility_of_localization (h : TorusLocalizationStatement) :
    AdelicTorusLocalCompatibilityStatement := by
  apply compatibility_of_standard
  intro F _ _ T hT e he y x hx κ d hd
  exact (he _ _ _).mpr (h T hT _ y x hx κ d hd).2

end Langlands.Stabilization.Elliptic.LocalTorusComparison
