import Langlands.Stabilization.Local.WeightedPadic.NestedApartment
import Langlands.Stabilization.Local.WeightedPadic.ApartmentAlignmentProof
import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberFrameProof
import Langlands.Geometry.Building.CrossTorusComposition
import Langlands.Geometry.Building.CrossTorusTranslation

/-! # Alignment and orthogonal projection for nested chamber data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace NestedApartment
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {L : SourceLevi X M} {P : SourceLevi X N} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ M.G} {s : T.toGrp ⟶ N.G}
  {A : BasedApartmentAction M.α t} {B : BasedApartmentAction N.α s} {n k : ℕ}
  {D : RationalApartmentMetric X.α i n} {U : RationalFixedApartment D A.σ k}

set_option backward.isDefEq.respectTransparency false in
/-- Rational conjugation preserves both centrality and all character
values, which determine a central vector. -/
private theorem central (ht : IsMaximalSplitTorus t) {g : rationalPoints M.G}
    {τ : T ≅ T} (h : IsNormalizingPoint t g τ) (x : V T) (hx : x ∈ relativeCentralDirections t) :
    cocharacterRealCongr τ x = x := by
  have hy : cocharacterRealCongr τ x ∈ relativeCentralDirections t :=
    (Geometry.Building.cocharacterRealCongr_mem_rootAnnihilator_iff τ (M.G.innerIso g) h x).mpr hx
  have he : t ≫ (Iso.refl M.G).hom ≫ (M.G.innerIso g).hom = CommGroupScheme.groupHom τ.hom ≫ t := by
    rw [Iso.refl_hom, Category.id_comp]
    exact h
  apply congrArg Subtype.val (show (⟨_, hy⟩ : relativeCentralDirections t) = ⟨_, hx⟩ from ?_)
  apply (centralApartmentPairing t M.D.reductive ht).1.1
  apply AddMonoidHom.ext
  intro χ
  change restrictionEvaluation t (cocharacterRealCongr τ x) χ = restrictionEvaluation t x χ
  simpa only [Iso.refl_hom, characterRestrict_id, AddMonoidHom.id_apply] using
    CentralProjection.eval_congr he x χ

set_option backward.isDefEq.respectTransparency false in
/-- Transport the full fixed space and pull the root parametrization back
along the character equivalence. -/
private theorem transport (C : ApartmentChambers L A U) {g : rationalPoints M.G}
    {τ σ : T ≅ T} (h : IsNormalizingPoint t g τ) (he : A.σ ≪≫ τ = τ ≪≫ σ) :
    ∃ W : RationalFixedApartment D σ k, W.R = U.R ∧
      ∀ y ∈ apartmentCenter t U.f, U.f y = W.f y := by
  let j := L.L.levi ≫ L.L.incl
  let z : rationalPoints X.G := g ≫ j.hom.hom
  have hz : i ≫ (X.G.innerIso z).hom = CommGroupScheme.groupHom τ.hom ≫ i := by
    have h' := h.comp_hom j
    rw [show t ≫ j = i from C.projected.ambient] at h'
    exact h'
  let e := cocharacterRealCongr τ
  let c := characterLattice.congr τ
  have hτ (x : V T) : cocharacterRealCongr σ (e x) = e (cocharacterRealCongr A.σ x) := by
    dsimp only [e]
    rw [cocharacterRealCongr_trans, cocharacterRealCongr_trans, he]
  have hR := relativeRoots_image_of_transport τ (X.G.innerIso z) hz
  let f := e.toLinearMap.comp U.f
  refine ⟨⟨f, e.injective.comp U.inj, ?_, ?_, fun χ => U.root (c.symm χ), ?_, U.R, U.roots, ?_⟩,
    rfl, fun y hy => (central C.projected.leviMaximal h _ hy).symm⟩
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [hτ, e.injective.eq_iff, U.fixed]
    exact exists_congr (fun y => e.injective.eq_iff.symm)
  · intro x y
    have hi := D.invariant τ (Iso.refl _) (.inr rfl) z (by rw [Iso.refl_hom, Category.id_comp, hz])
    exact (hi _ _).trans (U.metric x y)
  · intro χ y
    obtain ⟨χ, rfl⟩ := c.surjective χ
    rw [c.symm_apply_apply, U.pair]
    exact (Geometry.Building.eval_cocharacterRealCongr τ χ (U.f y)).symm
  · intro r
    rw [U.mem]
    constructor
    · rintro ⟨χ, hχ, rfl⟩
      exact ⟨c χ, hR ▸ Set.mem_image_of_mem c hχ, by rw [c.symm_apply_apply]⟩
    · rintro ⟨χ, hχ, rfl⟩
      rw [← hR] at hχ
      obtain ⟨ψ, hψ, rfl⟩ := hχ
      exact ⟨ψ, hψ, by rw [show characterLattice.congr τ = c from rfl, c.symm_apply_apply]⟩

/-- Evaluate the coarse characters on the fine height vector before taking
inner products with the coarse flat. -/
private theorem height (Q : SourceLevi M N) (hs : s ≫ Q.L.levi ≫ Q.L.incl = t)
    (C : ApartmentChambers L A U) {W : RationalFixedApartment D B.σ k}
    (he : ∀ y ∈ apartmentCenter t U.f, U.f y = W.f y)
    (J : ApartmentChambers P B W) (m : rationalPoints N.G) :
    C.frame.height (Q.L.chart.i m) =
      (apartmentCenter t U.f).orthogonalProjectionOnto (J.frame.height m).val := by
  let x := W.f (J.frame.height m).val
  have hx : C.frame.height (Q.L.chart.i m) = C.frame.project (restrictionEvaluation t x) := by
    apply C.frame.separates
    intro χ
    rw [ChamberFrame.height, C.frame.evaluate, C.frame.evaluate, Q.L.points, ← localHeight_restrict,
      ← congrArg restrictionEvaluation hs, ApartmentChamberFrame.eval_comp]
    dsimp only [x]
    rw [J.projected.height]
    exact (J.projection.evaluate _ (Weighted.leviFixedCharacter Q.L χ)).symm
  apply ext_inner_left ℝ
  intro y
  rw [hx, C.orthogonal, he _ y.property, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact W.metric _ _

end NestedApartment

set_option maxHeartbeats 1200000 in
/-- Extend the fine action, align it with the coarse action, and compare
heights in the transported coordinates. -/
theorem nestedApartment : NestedApartmentStatement := by
  intro F _ _ _ _ X M N L Q T i t s A B n k D U C hs h
  have hB := leviApartmentExtension Q.L s hs B
  dsimp only at hB
  rw [h] at hB
  obtain ⟨ht, ⟨A', hA', _⟩, ζ, _, _, _, hj⟩ := hB
  obtain ⟨g, τ, hg, he⟩ := (apartmentAlignment M.α M.D.reductive t ht).2 A A'
  rw [hA'] at he
  obtain ⟨W, hR, hw⟩ := NestedApartment.transport C hg he
  refine ⟨W, hR, hw, ?_, fun J m => NestedApartment.height Q h C hw J m⟩
  intro y hy
  change W.f y ∈ relativeCentralDirections s
  rw [← hw _ hy, mem_relativeCentralDirections,
    relativeRoots_centralizer_factor dynamicLie t s _ h ζ hj]
  exact fun χ hχ => (mem_relativeCentralDirections t _).mp hy χ hχ.1

end Langlands.Stabilization.Local.WeightedPadic
