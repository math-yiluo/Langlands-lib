import Langlands.Stabilization.Spectral.InducingTargets
import Langlands.Stabilization.Spectral.InducingSourcesProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareTransport
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization
import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicRankOneGaloisOrbitHeight
import Langlands.Global.AdelicGroupParabolicSpectrumReduction
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Reductive.RationalPointDensityProof

/-! # Transporting a source with a compatible choice of chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi GaloisPointComparison LeviHeight

section

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (X : InducingParabolic D M)

local notation "j" => X.l ≫ X.p
local notation "jA" => AdelicGroupPoints.map F M G j

private theorem closed : IsClosedSubgroup (j) :=
  X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem rational_map {L : GroupScheme (Spec (CommRingCat.of F))} (f : L ⟶ G)
    (x : rationalPoints L) :
    rational F G (rationalCoeffEquiv F G (rationalPoints.map f x)) =
      map F L G f (rational F L (rationalCoeffEquiv F L x)) := by
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (rational_naturality F L f) _

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem range_le {L : GroupScheme (Spec (CommRingCat.of F))}
    (hL : IsConnectedReductive L) (f : L ⟶ G) {K : GroupScheme (Spec (CommRingCat.of F))}
    (g : K ⟶ G) (hg : IsClosedSubgroup g)
    (h : ∀ x, ∃ y, map F K G g (rational F K y) = map F L G f (rational F L x)) :
    SubgroupFunctor.range f ≤ SubgroupFunctor.range g := by
  let := hL.smooth
  let := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ L.X.hom
  apply SubgroupFunctor.range_le_of_dense_rationalPoints (reductiveRationalPointDensity F L hL) hg
  rintro _ ⟨x, rfl⟩
  change rationalPoints L at x
  obtain ⟨y, hy⟩ := h (rationalCoeffEquiv F L x)
  obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F K).surjective y
  rw [← rational_map, ← rational_map] at hy
  exact ⟨y, (rationalCoeffEquiv F G).injective (rational_injective F G hy)⟩

variable {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} {d : AdelicGroupPoints F G}

/-- Rational normalization determines a scheme isomorphism of the Levi, by density
in both of the closed subgroup images being compared. -/
private theorem lift_normalizer (hθ : IsGeometricTwist (F := F) (G := G) θ)
    (hd : d ∈ twistedNormalizer (AdelicGroupPoints.rationalSubgroup F G) (parabolicLeviRationalImage F X.p X.l) θ) :
    ∃ (u : G ≅ G) (e : M ≅ M), (∀ g, map F G G u.hom g = adjoint θ d g) ∧
      e.hom ≫ (j) = (j) ≫ u.hom := by
  obtain ⟨t, ht⟩ := hθ.1
  have hnorm := hd.2
  obtain ⟨δ, hδ⟩ : ∃ x, rational F G x = d := hd.1
  subst d
  obtain ⟨δ, rfl⟩ := (rationalCoeffEquiv F G).surjective δ
  let d₀ := rational F G (rationalCoeffEquiv F G δ)
  let u := t ≪≫ G.innerIso δ
  let f := (j) ≫ u.hom
  have hf : IsClosedSubgroup f := (closed X).comp_iso u
  have hact (m : AdelicGroupPoints F M) : map F M G f m = adjoint θ d₀ ((jA) m) := by
    change map F M G ((j) ≫ t.hom ≫ (G.innerIso δ).hom) m = _
    rw [map_comp_apply_of_hom (j), map_comp_apply_of_hom t.hom, map_innerIso_hom, adjoint_apply, ht]
  have hr : SubgroupFunctor.range f = SubgroupFunctor.range (j) := by
    apply le_antisymm
    · apply range_le X.r.isCompatible.levi.isConnectedReductive _ _ (closed X)
      intro x
      rw [hact]
      have hx : adjoint θ d₀ ((jA) (rational F M x)) ∈ parabolicLeviRationalImage F X.p X.l := by
        apply le_of_eq hnorm
        exact ⟨_, ⟨x, rfl⟩, rfl⟩
      exact hx
    · apply range_le X.r.isCompatible.levi.isConnectedReductive _ _ hf
      intro x
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := le_of_eq hnorm.symm
        (show (jA) (rational F M x) ∈ parabolicLeviRationalImage F X.p X.l from ⟨x, rfl⟩)
      exact ⟨y, (hact _).trans hy⟩
  refine ⟨u, hf.sourceIsoOfRangeEq (closed X) hr, ?_, hf.sourceIsoOfRangeEq_hom_comp (closed X) hr⟩
  intro g
  change map F G G (t.hom ≫ (G.innerIso δ).hom) g = _
  rw [map_comp_apply_of_hom t.hom, map_innerIso_hom, adjoint_apply, ht]

private def parameterEquiv (e : M ≅ M) : RealCharacterParameter F X.P ≃ₗ[ℝ]
    RealCharacterParameter F X.P :=
  LinearEquiv.ofLinearMap (realWeylParameter X.l e.hom X.π) (realWeylParameter X.l e.inv X.π)
    (by rw [realWeylParameter_comp X.hπ, Iso.hom_inv_id, realWeylParameter_id X.r X.hπ])
    (by rw [realWeylParameter_comp X.hπ, Iso.inv_hom_id, realWeylParameter_id X.r X.hπ])

private theorem target (hK : HasCommonIwasawa D) (u : G ≅ G) (e : M ≅ M)
    (hu : ∀ g, map F G G u.hom g = adjoint θ d g) (he : e.hom ≫ (j) = (j) ≫ u.hom) :
    ∃ Y : InducingParabolic D M, Nonempty (X.Transport Y (adjoint θ d)) := by
  have : IsClosedImmersion (X.p ≫ u.hom).hom.hom.left :=
    X.r.isCompatible.parabolic.isClosedSubgroup.comp_iso u
  have : IsClosedImmersion (X.iU ≫ X.p ≫ u.hom).hom.hom.left := by
    rw [← Category.assoc]
    exact IsClosedSubgroup.comp_iso (X.closedU : IsClosedSubgroup (X.iU ≫ X.p)) u
  let r := (X.r.compAmbientIso u).leviIsoComp e.symm
  let Y := inducingSource D (X.p ≫ u.hom) X.iU (e.inv ≫ X.l) (X.π ≫ e.hom)
    (by rw [Category.assoc, reassoc_of% X.hπ, Iso.inv_hom_id]) X.hUR (X.a ≫ e.hom) r
    (hK _ _ r.isCompatible.parabolic r.isCompatible.levi) (X.e.trans (parameterEquiv X e))
  refine ⟨Y, ⟨{
    compatible := ⟨?_, ?_⟩
    ambient := u
    parabolic := Iso.refl X.P
    levi := e
    radical := Iso.refl X.U
    adelic := hu
    mapP := (Category.id_comp _).symm
    mapM := ?_
    mapU := by change X.iU ≫ 𝟙 X.P = 𝟙 X.U ≫ X.iU; rw [Category.id_comp, Category.comp_id] }⟩⟩
  · change (e.inv ≫ X.l) ≫ X.p ≫ u.hom = (j)
    rw [Category.assoc, ← Category.assoc X.l, ← he, Iso.inv_hom_id_assoc]
  · change MeasurePreserving (fun x => X.e.symm
      (realWeylParameter (e.inv ≫ X.l) (𝟙 M) X.π ((X.e.trans (parameterEquiv X e)) x)))
        volume volume
    have hparam : realWeylParameter (F := F) (e.inv ≫ X.l) (𝟙 M) X.π =
        (parameterEquiv X e).symm.toLinearMap := by
      unfold realWeylParameter
      rw [Category.id_comp]
      rfl
    simp only [hparam, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact MeasurePreserving.id _
  · change X.l ≫ 𝟙 X.P = e.hom ≫ e.inv ≫ X.l
    rw [Category.comp_id, Iso.hom_inv_id_assoc]

end

/-- Under common Iwasawa factorization, each rational twisted normalizer element
transports the inducing presentation to a compatible target for the same Levi.
The adelic radical of the target is the image of the original radical. -/
theorem inducingTargets : InducingTargetsStatement := by
  intro F _ _ G _ _ _ D M _ _ hK X θ hθ d hd
  obtain ⟨u, e, hu, he⟩ := lift_normalizer X hθ hd
  obtain ⟨Y, ⟨t⟩⟩ := target X hK u e hu he
  refine ⟨Y, ⟨t⟩, ?_⟩
  -- Test both subgroups on an image point to apply the transport membership equivalence.
  ext x
  obtain ⟨y, rfl⟩ := (adjoint θ d).surjective x
  exact (TransferSquare.radical_mem t y).trans
    (Subgroup.mem_map_iff_mem (adjoint θ d).injective).symm

end Langlands.Stabilization.Spectral
