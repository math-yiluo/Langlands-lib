import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding
import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.RootAnnihilator
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.RelativeParabolicNormalizerReduction

/-! # The linear map on reduced apartments for fixed subgroup charts -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

/-- An open subgroup of the represented fixed subgroup maps monomorphically to
the ambient group on all scheme points. -/
theorem IsFixedPointRepresentation.mono_open_comp
    {X : Scheme.{u}} {G C H : GroupScheme X}
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H} {c : C ⟶ H}
    (hc : IsFixedPointRepresentation θ c) {j : G ⟶ C}
    (hj : IsOpenImmersion j.hom.hom.left) : Mono (j ≫ c).hom.hom := by
  let : IsOpenImmersion j.hom.hom.left := hj
  let : Mono j.hom.hom := Over.mono_of_mono_left _
  let : Mono c.hom.hom := hc.1
  rw [Grp.comp_hom_hom]
  infer_instance

/-- A closed split torus of the source remains a closed split torus under a
monic homomorphism to a connected reductive group. -/
theorem isSplitSubtorus_comp_mono {k : Type u} [Field k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    (hH : IsConnectedReductive H) (φ : G ⟶ H) [Mono φ.hom.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    (hi : IsSplitSubtorus i) : IsSplitSubtorus (i ≫ φ) := by
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : Smooth H.X.hom := hH.smooth
  let : IsAffineHom S.toGrp.X.hom := hi.1.isReductive.isAffineHom
  let : Smooth S.toGrp.X.hom := hi.1.smooth
  let : GeometricallyConnected S.toGrp.X.hom := hi.1.isReductive.geometricallyConnected
  let : ConnectedSpace S.toGrp.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton S.toGrp.X.hom
  let : IsClosedImmersion i.hom.hom.left := hi.2
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  let : Mono (i ≫ φ).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
  exact ⟨hi.1, HomImage.isClosedSubgroup_of_mono _⟩

/-- If split central tori remain central, a torus factor for a monic map of
connected reductive groups induces an injection of reduced translation spaces. -/
def FixedApartmentLinearStatement : Prop :=
  ∀ (k : Type u) [Field k]
    (G H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom],
    IsConnectedReductive G → IsConnectedReductive H →
    ∀ (φ : G ⟶ H) [Mono φ.hom.hom], IsCentralSplitToriCentral φ →
    ∀ (S T : CommGroupScheme (Spec (CommRingCat.of k)))
      (i : S.toGrp ⟶ G) (j : T.toGrp ⟶ H),
      IsMaximalSplitTorus i → IsMaximalSplitTorus j →
      ∀ (h : rationalPoints H) (f : S ⟶ T),
        CommGroupScheme.groupHom f ≫ j ≫ (H.innerIso h).hom = i ≫ φ →
        ∃ L : TranslationSpace i →ₗ[ℝ] TranslationSpace j,
          L.comp (rootAnnihilator i).mkQ =
            (rootAnnihilator j).mkQ.comp (cocharacterMapReal f) ∧ Function.Injective L

set_option maxHeartbeats 850000 in
/-- Central cocharacters descend to the quotient. Restriction of the ambient
roots to the source torus detects its noncentral directions. -/
theorem fixedApartmentLinear : FixedApartmentLinearStatement.{u} := by
  intro k _ G H _ _ hG hH φ _ hcentral S T i j hi hj h f hf
  let : Smooth H.X.hom := hH.smooth
  have hL : rootAnnihilator i ≤ (rootAnnihilator j).comap (cocharacterMapReal f) := by
    intro v hv
    obtain ⟨⟨A, a, ha⟩, -⟩ := splitComponentStatement k G hG
    obtain ⟨b, hb, -, -, hrange, -, -⟩ :=
      (relativeSplitCentralDirections k G hG S i hi).2.2.2.2.2.2 A a ha
    obtain ⟨w, rfl⟩ : v ∈ (cocharacterMapReal b).range := by rw [hrange]; exact hv
    have hcen := hcentral A a ha.isCentralSplitTorus.1 ha.isCentralSplitTorus.2
    have hcomp : IsCentral (CommGroupScheme.groupHom (b ≫ f) ≫ j) := by
      have he : (CommGroupScheme.groupHom (b ≫ f) ≫ j) ≫ (H.innerIso h).hom =
          (a ≫ φ) ≫ (H.innerIso h).hom := by
        rw [hcen.comp_innerIso_hom, ← hb, Category.assoc (CommGroupScheme.groupHom b), ← hf,
          ValuationBuildingData.groupHom_comp']
        simp only [Category.assoc]
      rw [cancel_mono] at he
      rw [he]
      exact hcen
    change cocharacterMapReal f (cocharacterMapReal b w) ∈ rootAnnihilator j
    rw [← ApartmentEmbedding.cocharacterMapReal_comp_apply, mem_rootAnnihilator]
    intro α hα
    rw [eval_cocharacterMapReal,
      root_restrict_eq_zero_of_isCentral j (b ≫ f) ha.isCentralSplitTorus.1.1 hcomp hα,
      eval_zero_char]
  let L := (rootAnnihilator i).mapQ (rootAnnihilator j) (cocharacterMapReal f) hL
  refine ⟨L, Submodule.mapQ_mkQ _ _ _, (injective_iff_map_eq_zero L).2 ?_⟩
  intro t
  induction t using Submodule.Quotient.induction_on with
  | H v =>
    intro hv
    change (Submodule.Quotient.mk (cocharacterMapReal f v) : TranslationSpace j) = 0 at hv
    rw [Submodule.Quotient.mk_eq_zero, mem_rootAnnihilator] at hv ⊢
    intro α hα
    have hr := roots_subset_comp φ i hα
    rw [← hf] at hr
    obtain ⟨-, β, hβ, rfl⟩ :=
      (mem_roots_comp_iff hj.1.1 hi.1.1 f (j ≫ (H.innerIso h).hom) α).1 hr
    rw [roots_comp_iso_hom] at hβ
    rw [← eval_cocharacterMapReal]
    exact hv β hβ

end Langlands.Geometry.Building
