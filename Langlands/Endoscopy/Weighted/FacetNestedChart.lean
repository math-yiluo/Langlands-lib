import Langlands.Endoscopy.Weighted.FacetInheritedParabolic
import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.GroupScheme.Torus.SplitCharacterPoint
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.Dynamic.CommutingRefinements
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # Restriction of charts through an intermediate Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie Pointwise

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

namespace Facet.Chart

open GroupScheme.SplitCharacterPoint in
private theorem exists_point_of_equiv {E : Type u} [Field E]
    {A B : CommGroupScheme (Spec (CommRingCat.of E))}
    (ha : IsSplitTorus A.toGrp) (e : characterLattice A ≃ₗ[ℤ] characterLattice B)
    (b : Lie.AffinePoints B.toGrp E) :
    ∃ a : Lie.AffinePoints A.toGrp E, ∀ χ : characterLattice A,
      Lie.characterValue χ a = Lie.characterValue (e χ) b := by
  let f := (valueHom b).comp e.toAddEquiv.toMultiplicative.toMonoidHom
  let φ := AddMonoidAlgebra.lift E E (characterLattice A) ((Units.coeHom E).comp f)
  refine ⟨Lie.affineMap A.toGrp φ (universalPoint ha), ?_⟩
  intro χ
  change value χ _ = value (e χ) b
  apply Units.ext
  rw [value_affineMap, value_universalPoint, monomialUnit_val]
  simp [φ, f]

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {L : Chart T P} {M : Chart S P}
  {h : T ⊆ R} {l : L.G ⟶ C.G}

local notation "K" => SeparableClosure F

/-- Every point on the smaller chart's geometric torus comes from the
ambient chart's torus, with the same value on each labeled character. -/
theorem Restricts.torus_reverse (hl : C.Restricts L h l)
    (b : Lie.AffinePoints L.p.toSplitPinning.torus.toGrp K) :
    ∃ a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K, L.point b ≫ l.hom.hom = C.point a ∧
      ∀ χ : D.X, Lie.characterValue (C.L.weight χ) a = Lie.characterValue (L.L.weight χ) b := by
  obtain ⟨a, ha⟩ := exists_point_of_equiv (A := C.p.toSplitPinning.torus)
    (B := L.p.toSplitPinning.torus) C.p.isSplitTorus (C.L.weight.symm.trans L.L.weight) b
  have hχ (χ : D.X) : Lie.characterValue (C.L.weight χ) a =
      Lie.characterValue (L.L.weight χ) b := by
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using ha (C.L.weight χ)
  obtain ⟨b', hb', he⟩ := hl.torus a
  have hbb : b' = b := by
    apply SplitCharacterPoint.ext_of_isSplitTorus (T := L.p.toSplitPinning.torus) L.p.isSplitTorus
    intro ψ
    obtain ⟨χ, rfl⟩ := L.L.weight.surjective ψ
    exact (he χ).trans (hχ χ)
  exact ⟨a, hbb ▸ hb', hχ⟩

/-- Cancel the common ambient embedding in a nested pair of restrictions. -/
theorem Restricts.of_comp {s : S ⊆ R} {i : M.G ⟶ C.G} {j : M.G ⟶ L.G}
    (hl : C.Restricts L h l) (hi : C.Restricts M s i) (hst : S ⊆ T)
    (hj : j ≫ l = i) : L.Restricts M hst j := by
  subst i
  have : Mono l.hom.hom := hl.closed.mono_overHom
  refine ⟨IsClosedSubgroup.of_comp hl.closed hi.closed, ?_, ?_⟩
  · intro b
    obtain ⟨a, ha, he⟩ := hl.torus_reverse b
    obtain ⟨c, hc, hc'⟩ := hi.torus a
    refine ⟨c, ?_, fun χ => (hc' χ).trans (he χ)⟩
    apply (cancel_mono l.hom.hom).mp
    rw [Category.assoc, ha]
    exact hc
  · intro X z
    apply Lie.targetMapLinear_injective l K
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, hi.expand, hl.expand,
      insertRoots_trans]

end Facet.Chart

namespace LocalParabolics

variable {F : Type u} [Field F] [ValuativeRel F]
  {G M L Q : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}

/-- Every parabolic with a Levi containing the given Levi contains a
chamber from the complete list. -/
theorem exists_chamber (D : LocalParabolics B i) (hG : IsConnectedReductive G)
    {p : Q ⟶ G} {l : L ⟶ Q} (hp : IsParabolicSubgroup p)
    (hl : IsRationalLeviSubgroup l) (hi : SubgroupFunctor.range i ≤
      SubgroupFunctor.range (l ≫ p)) :
    ∃ a, SubgroupFunctor.range (D.chart a).p ≤ SubgroupFunctor.range p := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsSeparated G.X.hom := hG.isSeparated
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨χ, hq, hL⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical hG hp hl
  let A := D.chart 0
  obtain ⟨τ, _, hM⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical hG A.parabolic A.levi
  rw [A.inclusion] at hM
  rw [hM, hL] at hi
  obtain ⟨ψ, hψ⟩ := Dynamic.exists_commuting_refinement χ τ
    ((Dynamic.range_le_centralizer τ).trans hi)
  have hrep : (Dynamic.centralizer ψ).IsRepresentedBy i := by
    refine ⟨?_, ?_⟩
    · rw [← A.inclusion]
      exact (A.levi.isClosedSubgroup.comp A.parabolic.isClosedSubgroup).mono_overHom
    · rw [hψ.2.1, hM]
      apply SubgroupFunctor.ext
      intro X
      exact (inf_eq_right.mpr (hi X)).symm
  let E := fixedLeviParabolicModel hG ψ hrep
  obtain ⟨a, ha⟩ := D.complete E.P E.p E.l E.parabolic E.levi E.comp
  exact ⟨a, by rw [ha, E.parabolic_rep.2, hq]; exact hψ.1⟩

/-- Enlarge the Levi while retaining the compact and Iwasawa covering. -/
def enlarge (D : LocalParabolics B i) (hG : IsConnectedReductive G)
    (p : Q ⟶ G) (l : L ⟶ Q) (hp : IsParabolicSubgroup p)
    (hl : IsRationalLeviSubgroup l)
    (hi : SubgroupFunctor.range i ≤ SubgroupFunctor.range (l ≫ p)) :
    LocalParabolic B (l ≫ p) where
  P := Q
  p := p
  l := l
  parabolic := hp
  levi := hl
  inclusion := rfl
  covering := by
    obtain ⟨a, ha⟩ := D.exists_chamber hG hp hl hi
    have : Mono p.hom.hom := hp.isClosedSubgroup.mono_overHom
    have : Mono (D.chart a).p.hom.hom := (D.chart a).parabolic.isClosedSubgroup.mono_overHom
    obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le ha
    apply Set.eq_univ_iff_forall.mpr
    intro g
    obtain ⟨_, ⟨b, rfl⟩, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp (D.chart a).covering g
    refine ⟨_, ⟨rationalPoints.map f b, rfl⟩, k, hk, ?_⟩
    rw [← hf]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end LocalParabolics

end Langlands.Endoscopy.Weighted
