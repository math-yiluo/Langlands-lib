import Langlands.BruhatTits.SpecialCompact.RankOneRootSpecialVertexStatement
import Langlands.Geometry.Building.ChamberRankOne
import Langlands.Geometry.Building.KPParahoricFixerComparison
import Langlands.Geometry.Building.SpecialPointVertices
import Langlands.GroupScheme.Rational.RootRankOneFactorizationProof

/-! # Special vertices on root group walls in relative type A₁ -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Geometry.Building

namespace Langlands.BruhatTits.SpecialCompact

section Apartment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (B : ParahoricBuildingData G)

/-- In relative type A₁ every point on an extended affine root wall is a special vertex. -/
theorem isSpecialApartmentVertex_of_rankOne_wall (hA : B.SatisfiesApartmentAxioms)
    {a : characterLattice B.S} (hroots : relativeRoots B.i = {a, -a})
    {ψ : B.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ ∈ B.apartment.extendedAffineRoots)
    {x : B.Apartment} (hx : ψ x = 0) : B.apartment.IsSpecialApartmentVertex x := by
  have ha : a ∈ relativeRoots B.i := hroots.symm ▸ Set.mem_insert _ _
  have hker (φ : B.Apartment →ᵃ[ℝ] ℝ) (hφ : φ ∈ B.affineRoots) :
      LinearMap.ker φ.linear = LinearMap.ker (rootForm B.i ⟨a, ha⟩) := by
    have hd := AffineRootSystem.linear_mem_derivativeRoots hφ
    rw [hA.derivativeRoots_affineRoots] at hd
    obtain ⟨⟨b, h⟩, hb⟩ := hd
    rw [← hb]
    rw [hroots, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    ext v
    refine Submodule.Quotient.induction_on _ v fun w => ?_
    rw [LinearMap.mem_ker, LinearMap.mem_ker, rootForm_mk, rootForm_mk]
    change eval B.S b w = 0 ↔ eval B.S a w = 0
    rcases h with h | h <;> simp only [h, eval_neg_char, neg_eq_zero]
  obtain ⟨θ, hθ, hθx⟩ : ∃ θ ∈ B.affineRoots, θ x = 0 := by
    rcases hA.mem_or_two_smul_mem ψ hψ with h | h
    · exact ⟨ψ, h, hx⟩
    · exact ⟨(2 : ℝ) • ψ, h, by simp [hx]⟩
  have hΨ := hA.isAffineRootSystem_affineRoots
  have hs : AffineRootSystem.IsSpecialPoint B.affineRoots x := by
    apply (AffineRootSystem.isSpecialPoint_iff_ker hΨ.linear_ne_zero x).mpr
    exact fun φ hφ => ⟨θ, ⟨hθ, hθx⟩, (hker φ hφ).trans (hker θ hθ).symm⟩
  exact ⟨hs, AffineRootSystem.isVertex_of_isSpecialPoint hΨ hs⟩

/-- A root element of value zero at `x` and both opposite factors lie in
`G(F)¹ₓ`. This step works in every relative rank. -/
theorem mem_specialCompactSubgroup_of_rootValue_zero
    (hT : B.apartment.IsTopologyCompatible) {a : characterLattice B.S}
    (ha : a ∈ relativeRoots B.i) (hna : -a ∈ relativeRoots B.i)
    {g : rationalPoints G} (hg : g ∈ rootGroupPoints B.i a) (hg1 : g ≠ 1)
    {p : rationalPoints G × rationalPoints G} (hp : RelativeRoot.IsOppositeFactorPair B.i a g p)
    {x : B.Apartment} (hx : x.val a g = 0) :
    g ∈ B.apartment.specialCompactSubgroup x ∧ p.1 ∈ B.apartment.specialCompactSubgroup x ∧
      p.2 ∈ B.apartment.specialCompactSubgroup x := by
  have hmem (b : characterLattice B.S) (hb : b ∈ relativeRoots B.i)
      (u : rationalPoints G) (hu : u ∈ rootGroupPoints B.i b) (hu0 : x.val b u = 0) :
      u ∈ B.apartment.specialCompactSubgroup x := by
    apply B.parahoricAt_le_compactStabilizer hT x
    apply B.rootFixer_le_parahoric ⟨b, hb⟩ {x}
    change u ∈ B.apartment.rootFixer b {x}
    rw [B.apartment.rootFixer_singleton]
    exact ⟨hu, by rw [hu0, WithTop.coe_zero]⟩
  have hv := x.isValuation.opposite a ha g hg hg1 p.1 hp.1 p.2 hp.2.1 hp.2.2
  have hw := x.isValuation.opposite_snd ha hg hg1 hp.1 hp.2.1 hp.2.2
  rw [hx, add_zero] at hv hw
  exact ⟨hmem a ha g hg hx, hmem (-a) hna p.1 hp.1 hv, hmem (-a) hna p.2 hp.2.1 hw⟩

/-- The common vertex for a prescribed normalizing pair requires only the apartment axioms. -/
theorem rankOneRootSpecialVertexOfPair (hA : B.SatisfiesApartmentAxioms)
    {a : characterLattice B.S} (hroots : relativeRoots B.i = {a, -a})
    {g : rationalPoints G} (hg : g ∈ (RelativeRoot.subgroup B.i a).carrier (Over.mk (𝟙 _)))
    (hg1 : g ≠ 1) {p : rationalPoints G × rationalPoints G}
    (hp : RelativeRoot.IsOppositeFactorPair B.i a g p) :
    ∃ x : B.Apartment, B.apartment.IsSpecialApartmentVertex x ∧
      g ∈ B.apartment.specialCompactSubgroup x ∧ p.1 ∈ B.apartment.specialCompactSubgroup x ∧
        p.2 ∈ B.apartment.specialCompactSubgroup x := by
  have ha : a ∈ relativeRoots B.i := by rw [hroots]; exact Set.mem_insert _ _
  have hna : -a ∈ relativeRoots B.i := by simp [hroots]
  let α : relativeRoots B.i := ⟨a, ha⟩
  let ψ := B.reflectionFunctional α g
  have hψ : ψ ∈ B.apartment.extendedAffineRoots := by
    rw [← B.reflectionAffineRoots_eq]
    exact ⟨α, g, hg, hg1, rfl⟩
  obtain ⟨x, hx⟩ := AffineRootSystem.exists_apply_eq_zero
    (hA.isAffineRootSystem_extendedAffineRoots.linear_ne_zero ψ hψ)
  refine ⟨x, isSpecialApartmentVertex_of_rankOne_wall B hA hroots hψ hx,
    mem_specialCompactSubgroup_of_rootValue_zero B hA.topologyCompatible ha hna hg hg1 hp ?_⟩
  change x.val α g = 0
  rw [← B.coe_reflectionFunctional_apply (α := α) hg hg1 x,
    show B.reflectionFunctional α g x = 0 from hx, WithTop.coe_zero]

end Apartment

/-- A special vertex for a prescribed nonidentity root element and its opposite factors. -/
theorem rankOneRootSpecialVertex : RankOneRootSpecialVertexStatement.{u} := by
  intro F _ _ _ _ G _ D hD a hroots g hg hg1
  let B := D.base
  have ha : a ∈ relativeRoots B.i := by rw [hroots]; exact Set.mem_insert _ _
  obtain ⟨p, hp⟩ := (rootRankOneFactorization F G B.isConnectedReductive B.S B.i
    B.isMaximalSplitTorus a ha g hg hg1).1.exists
  obtain ⟨x, hx, hgx, hv, hw⟩ := rankOneRootSpecialVertexOfPair B
    hD.affineRootSystem.apartmentAxioms hroots hg hg1 hp
  exact ⟨x, hx, hgx, p, hp, hv, hw⟩

end Langlands.BruhatTits.SpecialCompact
