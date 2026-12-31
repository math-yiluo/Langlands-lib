import Langlands.Endoscopy.Weighted.FacetBernsteinDirection
import Langlands.Endoscopy.Weighted.FacetBernsteinTranslations
import Langlands.Endoscopy.Weighted.FacetBernsteinLimits
import Langlands.Endoscopy.Weighted.FacetBernsteinMinimal
import Langlands.Endoscopy.Weighted.FacetHeckeRealization
import Langlands.GroupScheme.Rational.LeviPreimageSolvableRadical
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelPositiveGenerators

/-! # An adapted minimal parabolic and the action of its Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Inherited.Parabolic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open scoped ValuativeRel _root_.Topology CategoryTheory.MonObj Pointwise

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

local notation "G₀" => rationalPoints Y.C.G
local notation "Wₐ" => t.iwahoriWeyl v₀

/-- All geometric inputs for contraction come from a single cocharacter.
The last assertion allows the covering in the definition of a local parabolic
to be supplied after the parabolic cells have been constructed. -/
theorem exists_bernstein_parabolic (J : Y.Parabolic T q)
    (hB : SubsystemBoundsStatement.{i,x,y,r,u}) (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hi : t.Invariant e) (h₀ : t.Position v₀) (hc : t.Adapted v₀ c₀ q) :
    letI : TopologicalSpace (G₀) := rationalPointTopology F Y.C.G.X
    ∃ (P₀ Z : Subgroup (G₀)) (g : G₀) (b : Wₐ) (d : ToralPoint D ℚ),
      P₀ ≤ (rationalPoints.map J.Q.p).range ∧ Y.C.Lifts t b g⁻¹ ∧ t.IsTranslation b d ∧
      (∀ a : R, 0 < (c₀ - v₀) (D.datum.root a) → 0 < d (D.datum.root a)) ∧
      (∀ z ∈ Z, ∃ (n : Wₐ) (l : ToralPoint D ℚ), Y.C.Lifts t n z ∧ t.IsTranslation n l) ∧
      (∀ (n : Wₐ) (l : ToralPoint D ℚ), t.IsTranslation n l → ∃ z ∈ P₀, Y.C.Lifts t n z ∧
        J.heightVector z = t.flatHeight e T l) ∧
      (∀ p ∈ P₀, ∃ z ∈ Z, Tendsto (fun N : ℕ => g ^ N * p * (g ^ N)⁻¹) atTop (𝓝 z)) ∧
      (∀ E K : Set (G₀), IsCompact E → IsCompact K →
        (∀ᶠ N : ℕ in atTop, ∃ x ∈ E, g ^ N * x * (g ^ N)⁻¹ ∈ K) → ∃ x ∈ E, x ∈ P₀) ∧
      ((P₀ : Set (G₀)) * (Y.base.model.integralPoints : Set (G₀)) = Set.univ →
        ∃ (M₀ : GroupScheme (Spec (CommRingCat.of F))) (i₀ : M₀ ⟶ Y.C.G)
          (Q₀ : LocalParabolic Y.base.model i₀), IsMinimalParabolicSubgroup Q₀.p ∧
          SubgroupFunctor.range Q₀.p ≤ SubgroupFunctor.range J.Q.p ∧
          (rationalPoints.map Q₀.p).range = P₀) := by
  let _ : TopologicalSpace (G₀) := rationalPointTopology F Y.C.G.X
  let _ : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  let _ : Smooth Y.C.G.X.hom := Y.C.redG.smooth
  obtain ⟨H, hH, a, ha, hs, hnorm⟩ := Y.base.special
  obtain ⟨M, j, hj, hrep, -, hz⟩ := Y.realizes.exists_minimalChart ha hs
  obtain ⟨ν, d, hd, hdpos, he, heq, hpar⟩ := J.exists_bernstein_direction h₀ hc ha hs
  let ψ := CommGroupScheme.groupHom ν ≫ a
  let π := SplitTorusValuation.uniformizerUnit F
  let g := rationalPoints.map ψ ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm π)
  let p := Dynamic.Affine.parabolicHom ψ
  let P₀ := (rationalPoints.map p).range
  let Z := (rationalPoints.map j).range
  have hp' : SubgroupFunctor.range p = Dynamic.parabolic ψ :=
    (Dynamic.Affine.isRepresentedBy_parabolicHom ψ).2
  have hj' : SubgroupFunctor.range j = Dynamic.centralizer ψ := hrep.2.trans heq.symm
  have hle : SubgroupFunctor.range p ≤ SubgroupFunctor.range J.Q.p := hp'.le.trans hpar
  have hzp : Z ≤ P₀ := by
    have h : SubgroupFunctor.range j ≤ SubgroupFunctor.range p := by
      rw [hp', hj']
      exact Dynamic.centralizer_le_parabolic ψ
    exact h (Over.mk (𝟙 _))
  obtain ⟨hlift, hnormal⟩ := hL hp hr hi h₀ Y
  have hM (m : rationalPoints M.G) : ∃ (n : Wₐ) (l : ToralPoint D ℚ),
      Y.C.Lifts t n (rationalPoints.map j m) ∧ t.IsTranslation n l ∧ t.RationalDirection l ∧
      ∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ) := by
    have hm : rationalPoints.map j m ∈ Z := ⟨m, rfl⟩
    change _ ∈ (rationalPoints.map j).range at hm
    rw [hz] at hm
    obtain ⟨n, hn, -⟩ := hnormal _ ((Chart.normalizesSplitTorus_iff ha hs).mpr
      (Subgroup.centralizer_le_normalizer _ hm))
    obtain ⟨l, hl, hd', hv⟩ := hj.minimal_motion Y.realizes hB hp hr Y.words h₀ m hn
    exact ⟨n, l, hn, hl, hd', hv⟩
  obtain ⟨b, hb, hg⟩ := hj.uniformizer_inverse_lift Y.realizes hM
    (Y.C.inApartment_restrict ha hs ν) hd he
  have hπ := SplitTorusValuation.tendsto_uniformizerUnit_pow_zero F
  refine ⟨P₀, Z, g, b, d, hle (Over.mk (𝟙 _)), hg, hb, hdpos, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    obtain ⟨n, l, hn, hl, -⟩ := hM m
    exact ⟨n, l, hn, hl⟩
  · intro n l hn
    obtain ⟨m, hl, hv, hm⟩ := Chart.Restricts.exists_minimal_translation Y.realizes hM h₀ ha hs hnorm hz hlift hn
    exact ⟨_, hzp ⟨m, rfl⟩, hm, J.heightVector_minimal hi hj m l hl hv⟩
  · intro x hx
    have hx' : x ∈ (Dynamic.parabolic ψ).carrier (Over.mk (𝟙 _)) := by rwa [← hp']
    obtain ⟨m, hm, ht⟩ := exists_tendsto_conj_parabolic Y.C.redG ψ π hπ hx'
    rw [← hj'] at hm
    exact ⟨m, hm, ht⟩
  · intro E K hE hK h
    obtain ⟨x, hx, hx'⟩ := exists_mem_parabolic_of_compact_conj Y.C.redG ψ π hπ hE hK h
    rw [← hp'] at hx'
    exact ⟨x, hx, hx'⟩
  · intro hcov
    have hmin : IsMinimalParabolicSubgroup p :=
      isMinimalParabolicSubgroup_of_centralizer Y.C.redG ha heq
    obtain ⟨M₀, l, hl⟩ := hmin.1.exists_isRationalLeviSubgroup parabolicDynamic
      dynamicCentralizerReductive Y.C.redG
    exact ⟨M₀, l ≫ p, ⟨_, p, l, hmin.1, hl, rfl, hcov⟩, hmin, hle, rfl⟩

end Langlands.Endoscopy.Weighted.Facet.Inherited.Parabolic
