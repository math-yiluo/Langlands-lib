import Langlands.Geometry.Building.TameDescent.BuildingActionComparison
import Langlands.Geometry.Building.TameDescent.FiniteGroupLocalBuildingProof
import Langlands.Geometry.Building.TameDescent.FixedPointMetric
import Langlands.Geometry.Building.TameDescent.GaloisActionUniquenessProof
import Langlands.Geometry.Building.TameDescent.InvariantMetric
import Langlands.Geometry.Building.TameDescent.WeilDescentComparison
import Langlands.Geometry.Building.TameDescent.WeilRestrictionProof
import Langlands.Geometry.Building.SplitTorusTranslationBaseChange
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly
import Langlands.LocalField.ValuativeInfinite

/-! # Totally and tamely ramified building descent

`totallyRamifiedTameBuildingDescent` proves `TotallyRamifiedTameBuildingDescentStatement`
(Kaletha–Prasad, Theorem 12.9.2, in the case where the ramification index equals the degree).
The building of `G` over `F` is identified with the fixed points of `Gal(l/F)` on the building of
the Weil restriction `Res_{l/F}(G_l)` by the local finite-group fixed-point theorem
`finiteGroupLocalBuilding`, and then transported to the building of `G_l` along the Weil
restriction isomorphism `weilRestrictionBuilding`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem splitCocharacterBaseChange_cocharacterMapReal
    {F l : Type u} [Field F] [Field l] [Algebra F l]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (f : S ⟶ T) (v : V S) :
    splitCocharacterBaseChange (K := l) T hT (cocharacterMapReal f v) =
      cocharacterMapReal ((CommGroupScheme.baseChange (baseMap F l)).map f)
        (splitCocharacterBaseChange (K := l) S hS v) := by
  induction v using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [cocharacterMapReal_tmul, splitCocharacterBaseChange_tmul,
      cocharacterLattice.baseChange_comp]
  | add v w hv hw => simp only [map_add, hv, hw]

private theorem comp_fixedPoint_weil_apartments
    (𝔅 : KPBuildingAssignment.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [Algebra.IsSeparable F l]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (e : ℕ) :
    let Gl := baseChanged F l G
    let hGl := isConnectedReductive_baseChanged F l G hG
    letI : Smooth G.X.hom := hG.smooth
    letI : Smooth Gl.X.hom := hGl.smooth
    let H := weilRestriction F l Gl
    let hH := isConnectedReductive_weilRestriction F l Gl hGl
    ∀ (i : 𝔅.building F G hG → 𝔅.building F H hH)
      (Φ : 𝔅.weilBuilding F l Gl hGl → 𝔅.baseChangeBuilding F l G hG),
      𝔅.HasFixedPointApartmentComparison F hG hH (AffineWeil.unit F l G) i →
      𝔅.HasWeilApartmentComparison F l Gl hGl e Φ →
      𝔅.HasTameApartmentComparison F l G hG e (Φ ∘ i) := by
  dsimp only
  intro i Φ hi hΦ g
  let : Smooth G.X.hom := hG.smooth
  let : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨h, f, a, hf, ha, hlin⟩ := hi g
  obtain ⟨j, f', a', hf', ha', hlin'⟩ := hΦ h
  let L := GroupScheme.baseChange (baseMap F l)
  let Lc := CommGroupScheme.baseChange (baseMap F l)
  refine ⟨j, Lc.map f ≫ f', a'.comp a, ?_, ?_, ?_⟩
  · rw [show CommGroupScheme.groupHom (Lc.map f ≫ f') =
      L.map (CommGroupScheme.groupHom f) ≫ CommGroupScheme.groupHom f' from rfl,
      Category.assoc, hf']
    rw [← Category.assoc, ← Functor.map_comp, hf]
    simp only [L, Functor.map_comp, Category.assoc]
    rw [baseChange_weilUnit_comp_evaluation F l G hG, Category.comp_id,
      baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint F l G g]
  · intro x
    exact (congrArg Φ (ha x)).trans (ha' (a x))
  · apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun hlin v
    have hw := LinearMap.congr_fun hlin' (cocharacterMapReal f v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv hw
    simp only [AffineMap.comp_linear, LinearMap.comp_apply, LinearMap.smul_apply,
      hv, hw, cocharacterMapReal_comp]
    let D := 𝔅.weilBuildingData F l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)
    exact congrArg (fun z => (e : ℝ) • (rootAnnihilator (𝔅.baseChangeBuildingData F l G hG).i).mkQ
      (cocharacterMapReal f' z)) (splitCocharacterBaseChange_cocharacterMapReal (l := l)
        (𝔅.buildingData F G hG).isMaximalSplitTorus.isSplitSubtorus.1
        D.isMaximalSplitTorus.isSplitSubtorus.1 f v)

/-- Kaletha–Prasad, Theorem 12.9.2, for a totally and tamely ramified Galois extension `l / F`:
the composite of the fixed-point embedding `B(G) → B(Res_{l/F} G_l)` from
`finiteGroupLocalBuilding` with the Weil restriction isomorphism `B(Res_{l/F} G_l) ≃ B(G_l)` from
`weilRestrictionBuilding` embeds `B(G)` onto the Galois-fixed points of `B(G_l)`. -/
theorem totallyRamifiedTameBuildingDescent : TotallyRamifiedTameBuildingDescentStatement.{u} := by
  intro 𝔅 hV hU F _ _ _ _ l _ _ _ _ _ _ _ hval he ht G _ hG ρ hρ
  let Gl := baseChanged F l G
  let hGl := isConnectedReductive_baseChanged F l G hG
  let : Smooth G.X.hom := hG.smooth
  let : Smooth Gl.X.hom := hGl.smooth
  let H := weilRestriction F l Gl
  let hH := isConnectedReductive_weilRestriction F l Gl hGl
  obtain ⟨Φ, hΦ, hΦapt⟩ :=
    weilRestrictionBuilding 𝔅 hV hU F l hval (Module.finrank F l) he Gl hGl
  obtain ⟨θ, c, hcFixed, hθ, hc⟩ := weilRestrictionGaloisFixedPoints F l G
  let : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have hcUnit := eq_weilUnit_of_rationalPoints F l G hG c hc
  subst c
  obtain ⟨τ, hτ⟩ := KPBuildingAssignment.exists_equivariantBuildingAction_of_aut
    𝔅 hV F H hH θ
  let e := weilRationalPointsEquiv F l Gl
  have hΦinv := ValuationBuildingData.equivariantBuildingIso_symm e hΦ
  let ρ' : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG) :=
    Φ.permCongrHom.toMonoidHom.comp τ
  have hρ' : 𝔅.IsGaloisBuildingAction F l G hG ρ' := by
    intro σ
    refine ⟨(hΦinv.1.trans (hτ σ).1).trans hΦ.1, fun g y => ?_⟩
    change Φ (τ σ (Φ.symm (g • y))) =
      rationalConjugate F l G σ g • Φ (τ σ (Φ.symm y))
    rw [hΦinv.2, (hτ σ).2, hΦ.2]
    exact congrArg (fun z : rationalPoints Gl => z • Φ (τ σ (Φ.symm y)))
      ((hθ σ (e.symm g)).trans (congrArg (rationalConjugate F l G σ) (e.apply_symm_apply g)))
  have hρeq := galoisBuildingActionUniqueness 𝔅 hV F l hval G hG ρ' ρ hρ' hρ
  have hτeq (σ : l ≃ₐ[F] l) (y : 𝔅.building F H hH) :
      ρ σ (Φ y) = Φ (τ σ y) := by
    rw [← hρeq]
    change Φ (τ σ (Φ.symm (Φ y))) = _
    rw [Equiv.symm_apply_apply]
  have ht' : ¬ ringChar 𝓀[F] ∣ Nat.card (l ≃ₐ[F] l) := by
    rwa [IsGalois.card_aut_eq_finrank F l]
  have hC : IsCentralSplitToriCentral
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map
        (𝟙 G ≫ AffineWeil.unit F l G)) := by
    rw [Category.id_comp]
    exact isCentralSplitToriCentral_baseChange_weilUnit F l G (inertiaFixedField F)
  obtain ⟨i, hi⟩ := finiteGroupLocalBuilding 𝔅 hV hU F H hH (l ≃ₐ[F] l) ht' θ G
    (AffineWeil.unit F l G) hcFixed G (𝟙 G)
    (by change IsOpenImmersion (𝟙 G.X.left); infer_instance) hG hC τ hτ
  simp only [Category.id_comp] at hi
  let emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG := Φ ∘ i
  have hRange : Set.range emb = {y | ∀ σ : l ≃ₐ[F] l, ρ σ y = y} := by
    ext y
    obtain ⟨w, rfl⟩ := Φ.surjective y
    change (∃ x, Φ (i x) = Φ w) ↔ ∀ σ, ρ σ (Φ w) = Φ w
    simp only [hτeq, Φ.injective.eq_iff]
    exact Set.ext_iff.mp hi.range_eq w
  have heqv (g : rationalPoints G) (x : 𝔅.building F G hG) :
      emb (g • x) = rationalExtend F l G g • emb x := by
    change Φ (i (g • x)) = rationalExtend F l G g • Φ (i x)
    rw [hi.equivariant, hΦ.2]
    change (weilRationalPointsEquiv F l (baseChanged F l G)
      ((rationalPoints.map (AffineWeil.unit F l G)) g)) • Φ (i x) = _
    rw [hc g]
  refine ⟨emb, Φ.injective.comp hi.injective, heqv, hRange, ?_, ?_⟩
  · exact comp_fixedPoint_weil_apartments 𝔅 F l G hG (Module.finrank F l) i Φ hi.apartments hΦapt
  · let : ValuativeExtension F l := ⟨hval⟩
    exact 𝔅.hasTameMetricComparison_of_fixedPoints F l G hG ρ emb
      (Φ.injective.comp hi.injective) heqv hRange
      (KPBuildingAssignment.exists_galoisInvariantMetric hV ρ hρ)

end Langlands.Geometry.Building
