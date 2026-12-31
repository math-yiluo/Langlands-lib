import Langlands.Endoscopy.Weighted.FacetCellCoveringReduction
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetSplitFlat
import Langlands.Endoscopy.Weighted.FacetSpecialReduction
import Langlands.Geometry.Building.IwasawaDecompositionReduction
import Langlands.GroupScheme.Rational.RelativeTitsSystemProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Rational.DynamicRootOrderedProductProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationExistenceReduction
import Langlands.GroupScheme.Rational.TitsStandardParabolic
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison

/-! # Integral normalizer representatives from opposite root factors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- The right opposite factor of a root point moving a position fixes that position.
This is the part of Kaletha–Prasad Lemma 5.3.1 needed for the full chart fixer. -/
def OppositeFactorFixerStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {W : Words I}
    {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ} {C : Chart R P},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy W → C.Realizes t → t.Position v →
    ∀ {H : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.toGrp.X.hom]
      {a : H.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a),
      (∀ s : GeometricLie.Points (SeparableClosure F) H.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) →
      haveI := ha.isSplitSubtorus.mono
      ∀ (α : characterLattice H), α ∈ relativeRoots a →
        ∀ z ∈ rootGroupPoints a α, ¬ C.Fixes v z →
          ∀ p, RelativeRoot.IsOppositeFactorPair a α z p → C.Fixes v p.2

section Factorization

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {H : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : H.toGrp ⟶ G} [Mono a.hom.hom.left] {ν : cocharacterLattice H}
  {K : Subgroup (rationalPoints G)}

/-- The rank-one step in the Iwasawa argument, with an arbitrary subgroup on the right. -/
theorem normalizer_mul_root_mem_of_oppositeFactor
    (hG : IsConnectedReductive G) (ha : IsMaximalSplitTorus a) (hν : IsGenericCocharacter a ν)
    (hK : ∀ α ∈ relativeRoots a, ∀ z ∈ rootGroupPoints a α, z ∉ K →
      ∀ p, RelativeRoot.IsOppositeFactorPair a α z p → p.2 ∈ K)
    (n : normalizerPoints a) {α : characterLattice H} (hα : α ∈ relativeRoots a)
    {z : rationalPoints G} (hz : z ∈ rootGroupPoints a α) :
    ∃ b ∈ standardParabolicPoints a ν ∅, ∃ m : normalizerPoints a,
      ∃ k ∈ K, (n : rationalPoints G) * z = b * (m : rationalPoints G) * k := by
  have hpos {β : characterLattice H} (hb : 0 < latticePairing H β ν) :
      rootGroupPoints a β ≤ standardParabolicPoints a ν ∅ := by
    rw [standardParabolicPoints, standardParabolic_empty_eq_dynamic_of_generic a ν hG ha hν]
    exact fun _ hx => Dynamic.unipotent_le_parabolic _ _
      (RelativeRoot.subgroup_le_dynamicUnipotent a ν hb _ hx)
  rcases lt_or_gt_of_ne (hν _ (weylAction_mapsTo_relativeRoots a n hα)) with h | h
  · by_cases hk : z ∈ K
    · exact ⟨1, one_mem _, n, z, hk, by rw [one_mul]⟩
    have hz1 : z ≠ 1 := fun e => hk (e ▸ one_mem _)
    obtain ⟨⟨l, r⟩, hp, -⟩ := (rootRankOneFactorization F G hG H a ha α hα z hz hz1).1
    have hr : r ∈ K := hK α hα z hz hk _ hp
    have hl := conj_mem_rootGroupPoints n ((rootGroupPoints a (-α)).inv_mem hp.1)
    rw [map_neg] at hl
    have hn : 0 < latticePairing H (-weylAction a n α) ν := by
      rw [map_neg, LinearMap.neg_apply]
      omega
    refine ⟨_, hpos hn hl, n * ⟨l * z * r, hp.2.2⟩, r⁻¹, K.inv_mem hr, ?_⟩
    simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  · exact ⟨_, hpos h (conj_mem_rootGroupPoints n hz), n, 1, one_mem _, by group⟩

/-- The relative Tits system gives `G(F) = B(F) N(F) K` if `K` contains the right
opposite factor of each relative root point outside `K`. -/
theorem exists_parabolic_normalizer_of_oppositeFactor
    (hG : IsConnectedReductive G) (ha : IsMaximalSplitTorus a) (hν : IsGenericCocharacter a ν)
    (hK : ∀ α ∈ relativeRoots a, ∀ z ∈ rootGroupPoints a α, z ∉ K →
      ∀ p, RelativeRoot.IsOppositeFactorPair a α z p → p.2 ∈ K) (g : rationalPoints G) :
    ∃ b ∈ standardParabolicPoints a ν ∅, ∃ m : normalizerPoints a,
      ∃ k ∈ K, g = b * (m : rationalPoints G) * k := by
  have hT := relativeTitsSystem F G hG H a ha ν hν
  have hF := hasSimpleRootParabolicFactorization_of_statements relativeRootSystem
    standardParabolicEndpoints genericCentralizer RelativeRoot.dynamicRootOrderedProduct
    F G hG H a ha ν hν
  refine hT.isTitsSystem.mem_of_stable
    (X := {x | ∃ b ∈ standardParabolicPoints a ν ∅, ∃ n : normalizerPoints a,
      ∃ k ∈ K, x = b * (n : rationalPoints G) * k}) ?_ ?_ ?_ g
  · exact ⟨1, one_mem _, 1, 1, one_mem _, by simp⟩
  · rintro b₀ hb₀ _ ⟨b, hb, n, k, hk, rfl⟩
    exact ⟨b₀ * b, mul_mem hb₀ hb, n, k, hk, by group⟩
  · rintro s ⟨α, hα, hs⟩ n₀ hn₀ _ ⟨b, hb, n, k, hk, rfl⟩
    obtain ⟨b', hb', z, hz, rfl⟩ := hF α hα s hs b hb
    have hz' := conj_mem_rootGroupPoints n⁻¹ (a := α) hz
    have hα' := weylAction_mapsTo_relativeRoots a n⁻¹ hs.mem_relativeRoots
    obtain ⟨c, hc, m, l, hl, he⟩ :=
      normalizer_mul_root_mem_of_oppositeFactor hG ha hν hK (n₀ * n) hα' hz'
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at he
    refine ⟨_, mul_mem (hb' n₀ hn₀) hc, m, l * k, K.mul_mem hl hk, ?_⟩
    calc (n₀ : rationalPoints G) * (b' * z * (n : rationalPoints G) * k)
        = (n₀ : rationalPoints G) * b' * (n₀ : rationalPoints G)⁻¹ *
            ((n₀ : rationalPoints G) * (n : rationalPoints G) *
              ((n : rationalPoints G)⁻¹ * z * (n : rationalPoints G))) * k := by group
      _ = _ := by rw [he]; group

end Factorization

/-- A right opposite factor in the full chart fixer suffices to represent each
parabolic cell by an integral element normalizing the prescribed split torus. -/
theorem normalizerDecomposition_of_oppositeFactorFixer
    (hf : OppositeFactorFixerStatement.{i,x,y,r,u}) :
    NormalizerDecompositionStatement.{i,x,y,r,u,w} := by
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ v N hp hr _ _ hv
    Y Z J U H hH a ha hs hnorm g
  have := ha.isSplitSubtorus.mono
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨ψ, w', hψ, hQ, -⟩ := J.restricts.exists_direction J.Q
  obtain ⟨f, hf'⟩ := ha.exists_factor_of_commute isSplitTorus_gm ψ (hψ.commute_special ha hs)
  let ξ : cocharacterLattice H := Additive.ofMul f
  obtain ⟨ν, hν, hsupport⟩ := ha.isSplitSubtorus.1.exists_genericCocharacter_refining a ξ
  have hle := (relativeRootSignInclusions F Y.C.G Y.C.redG H a ha ν ξ).1.mpr hsupport
  rw [show CommGroupScheme.groupHom ξ ≫ a = ψ from hf', ← hQ.2] at hle
  have hB : standardParabolicPoints a ν ∅ ≤ J.leviRadical := by
    rw [standardParabolicPoints, standardParabolic_empty_eq_dynamic_of_generic a ν Y.C.redG ha hν]
    intro b hb
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp (hle _ hb)
    exact J.map_mem_leviRadical y
  have hK : ∀ α ∈ relativeRoots a, ∀ z ∈ rootGroupPoints a α, z ∉ U.compact.K →
      ∀ p, RelativeRoot.IsOppositeFactorPair a α z p → p.2 ∈ U.compact.K := by
    intro α hα z hz hout p hp'
    exact (U.full _).2 (hf hp hr Y.words Y.realizes hv ha hs α hα z hz
      (fun h => hout ((U.full _).2 h)) p hp')
  obtain ⟨b, hb, n, k', hk, rfl⟩ :=
    exists_parabolic_normalizer_of_oppositeFactor Y.C.redG ha hν hK g
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField F Y.C.G Y.C.redG H a ha.isSplitSubtorus
  obtain ⟨d, -, hd, hconj⟩ := hnorm (n : rationalPoints Y.C.G)⁻¹
    ((SetLike.ext_iff.mp hN _).mp ((normalizerPoints a).inv_mem n.2))
  have hz : (n : rationalPoints Y.C.G) * d ∈ centralizerPoints a := by
    rw [hZ, Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨s, hs'⟩ := SubgroupFunctor.mem_range.mp hy
    have h := hconj s
    rw [show rationalPoints.map a s = y from hs', inv_inv] at h
    calc y * ((n : rationalPoints Y.C.G) * d)
        = (n : rationalPoints Y.C.G) *
          ((n : rationalPoints Y.C.G)⁻¹ * y * (n : rationalPoints Y.C.G)) * d := by group
      _ = (n : rationalPoints Y.C.G) * (d * y * d⁻¹) * d := by rw [h]
      _ = (n : rationalPoints Y.C.G) * d * y := by group
  have hdN : d ∈ normalizerPoints a := by
    have he : d = (n : rationalPoints Y.C.G)⁻¹ * ((n : rationalPoints Y.C.G) * d) := by group
    rw [he]
    exact (normalizerPoints a).mul_mem ((normalizerPoints a).inv_mem n.2)
      (centralizerPoints_le_normalizerPoints a hz)
  refine ⟨d⁻¹, (SetLike.ext_iff.mp hN _).mp ((normalizerPoints a).inv_mem hdN),
    Y.base.model.integralPoints.inv_mem ((Y.base.points d).2 hd), ?_⟩
  refine (J.mem_cell_iff U).2 ⟨_, J.leviRadical.mul_mem (hB hb)
    (hB (centralizerPoints_le_standardParabolicPoints a ν ∅ hz)), ?_⟩
  convert hk using 1
  group

end Langlands.Endoscopy.Weighted.Facet
