import Langlands.AbelianScheme.CurveSmoothLocusNormalization
import WeilConjectures.AlgebraicGeometry.Curve.Compactification
import WeilConjectures.AlgebraicGeometry.Curve.SerreDuality
import WeilConjectures.AlgebraicGeometry.Curve.ZeroDimensionalNoetherianFiniteDiscrete

/-! # The local rings of branches over singular closed points -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) [IsProper p] [IsReduced X]
  [LocallyOfFinitePresentation p] [IsLocallyNoetherian X]

/-- A closed point on the normalization that lies over a nonsmooth point has a
one-dimensional regular local ring, hence a discrete valuation ring. -/
theorem normalization_isDiscreteValuationRing_stalk_of_nonsmooth
    (hdim : topologicalKrullDim X ≤ 1) (x : smoothLocusNormalization p)
    (hx : IsClosed ({x} : Set (smoothLocusNormalization p)))
    (hns : fromSmoothLocusNormalization p x ∉ p.smoothLocus) :
    ∃ _ : IsDomain ((smoothLocusNormalization p).presheaf.stalk x),
      IsDiscreteValuationRing ((smoothLocusNormalization p).presheaf.stalk x) := by
  let N := smoothLocusNormalization p
  let ν := fromSmoothLocusNormalization p
  let q := ν ≫ p
  obtain ⟨hν, -, hNdim, hq⟩ := curveSmoothLocusNormalization_properties p hdim
  letI : IsFinite ν := hν
  letI : Smooth q := hq
  letI : IsProper q := inferInstanceAs (IsProper (ν ≫ p))
  letI : IsNoetherian N := isNoetherian_of_locallyOfFiniteType q
  letI : IsRegular N := IsRegular.of_smooth q
  obtain ⟨n, U, hcl, -, hcover, hU⟩ := IsRegular.exists_isClopen_isIntegral N
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i from hcover ▸ trivial)
  let W := U i
  let z : W.toScheme := ⟨x, hi⟩
  let qW := W.ι ≫ q
  letI : IsClosedImmersion W.ι := .of_isPreimmersion W.ι (by simpa using (hcl i).isClosed)
  letI : Smooth qW := inferInstanceAs (Smooth (W.ι ≫ q))
  letI : IsProper qW := inferInstanceAs (IsProper (W.ι ≫ q))
  letI : IsNoetherian W.toScheme := isNoetherian_of_locallyOfFiniteType qW
  letI : IsIntegral W.toScheme := (hU i).1
  have hdW : topologicalKrullDim W.toScheme ≤ 1 :=
    W.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hNdim
  have hpos : ¬ topologicalKrullDim W.toScheme ≤ 0 := by
    intro hd
    haveI : DiscreteTopology W.toScheme :=
      (finite_and_discreteTopology_of_topologicalKrullDim_le_zero W.toScheme hd).2
    have hopen : IsOpen ({x} : Set N) := by
      rw [← show W.ι '' ({z} : Set W.toScheme) = {x} from Set.image_singleton]
      exact W.ι.isOpenEmbedding.isOpenMap _ (isOpen_discrete _)
    have hdense : Dense (Set.range p.smoothLocus.ι.toNormalization) :=
      (show IsDominant p.smoothLocus.ι.toNormalization from inferInstance).denseRange
    obtain ⟨y, hy, t, ht⟩ := dense_iff_inter_open.mp hdense {x} hopen (Set.singleton_nonempty x)
    have hyx : y = x := hy
    apply hns
    have h : ν (p.smoothLocus.ι.toNormalization t) = p.smoothLocus.ι t := by
      rw [← Scheme.Hom.comp_apply, show p.smoothLocus.ι.toNormalization ≫ ν = p.smoothLocus.ι from
        Scheme.Hom.toNormalization_fromNormalization p.smoothLocus.ι]
    rw [ht, hyx] at h
    rw [h]
    exact t.property
  have hd₁ : topologicalKrullDim W.toScheme = 1 :=
    le_antisymm hdW (le_of_not_gt fun hlt ↦ hpos (by
      have hlt' : topologicalKrullDim W.toScheme < (↑(0 : ℕ) : WithBot ℕ∞) + 1 := by simpa using hlt
      simpa using ENat.WithBot.lt_add_one_iff.mp hlt'))
  haveI : IsConnectedCurve qW :=
    { krullDim_le_one := hdW, connectedSpace := inferInstance, krullDim_eq_one := hd₁ }
  haveI : SmoothOfRelativeDimension 1 qW := IsConnectedCurve.smoothOfRelativeDimension_one qW
  have hz : IsClosed ({z} : Set W.toScheme) := by
    rw [show ({z} : Set W.toScheme) = W.ι ⁻¹' ({x} : Set N) by
      ext w
      exact ⟨fun h ↦ congrArg W.ι h, fun h ↦ W.ι.isOpenEmbedding.injective h⟩]
    exact hx.preimage W.ι.continuous
  obtain ⟨hdom, hdvr⟩ := Scheme.isDiscreteValuationRing_stalk_of_isClosed qW hz
  haveI : IsDomain (W.toScheme.presheaf.stalk z) := hdom
  haveI : IsDiscreteValuationRing (W.toScheme.presheaf.stalk z) := hdvr
  let e : (W.toScheme.presheaf.stalk z) ≃+* (N.presheaf.stalk x) :=
    (W.stalkIso z).commRingCatIsoToRingEquiv
  haveI : IsDomain (N.presheaf.stalk x) := e.isDomain_iff.mp hdom
  exact ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e⟩

end Langlands.AbelianScheme
