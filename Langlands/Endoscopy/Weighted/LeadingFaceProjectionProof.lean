import Langlands.Endoscopy.Weighted.LeadingFaceProjection
import Langlands.Endoscopy.Weighted.FacetProjection
import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.Endoscopy.Weighted.FacetSubsystemExpansion
import Langlands.Endoscopy.Weighted.LeadingHeightProof
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.FacetInclusion
import Langlands.GroupScheme.Dynamic.CommutingRefinements
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.SmoothProof
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Rational.SplitTorusLeviProjection
import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.SurjectiveDifferentialLifting
import Langlands.GroupScheme.Lie.AdRangeBaseChange

/-! # Nested rational parabolics: proof

Proof of `NestedParabolicStatement` (Waldspurger 2009, §6.9, between (15) and (16)): nested
rational parabolics of the same inherited data have nested rational points, by the Lie criterion
for dynamic parabolics, and the height of the larger one is the orthogonal projection of the
height of the smaller one, computed through the Levi map `leviHom`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R S T₁ T₂ q₁ q₂ : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {Y : Inherited t S W v₀ e P}

local notation "K" => SeparableClosure F

omit [FiniteDimensional ℝ V] in
/-- Over the separable closure, the tangent image of the first parabolic lies in that of
the second: both are cut out by the vanishing of the root coordinates off `q₁`, resp. `q₂`. -/
theorem range_targetMapLinear_le (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂)
    (hq : q₁ ⊆ q₂) :
    letI := J₁.affineQ; letI := J₂.affineQ
    LinearMap.range (Lie.targetMapLinear J₁.Q.p K) ≤
      LinearMap.range (Lie.targetMapLinear J₂.Q.p K) := by
  let := J₁.affineQ
  let := J₂.affineQ
  intro Z hZ
  obtain ⟨⟨X, z⟩, rfl⟩ := Y.C.expand.surjective Z
  have h₁ := (J₁.lie X z).mp hZ
  exact (J₂.lie X z).mpr fun a ha => h₁ a fun h => ha (hq h)

omit [FiniteDimensional ℝ V] in
/-- The tangent space of the first parabolic lies in that of the second: the containment over
the separable closure descends to `F`. -/
theorem lie_le_via_range (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂) :
    (SubgroupFunctor.range J₁.Q.p).lie F ≤ (SubgroupFunctor.range J₂.Q.p).lie F := by
  let := J₁.affineQ
  let := J₂.affineQ
  have : Smooth J₁.Q.P.X.hom := J₁.Q.parabolic.smooth
  have : Smooth J₂.Q.P.X.hom := J₂.Q.parabolic.smooth
  have hrep₁ : (SubgroupFunctor.range J₁.Q.p).IsRepresentedBy J₁.Q.p :=
    ⟨J₁.Q.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  have hrep₂ : (SubgroupFunctor.range J₂.Q.p).IsRepresentedBy J₂.Q.p :=
    ⟨J₂.Q.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  rw [SubgroupFunctor.lie_eq_range _ F J₁.Q.p hrep₁, SubgroupFunctor.lie_eq_range _ F J₂.Q.p hrep₂]
  rintro _ ⟨w, rfl⟩
  apply Lie.AdBaseChange.mem_range_of_one_tmul_mem_range_baseChange K
  have hx : Lie.kernelScalarExtension Y.C.G K ((1 : K) ⊗ₜ Lie.targetMapLinear J₁.Q.p F w) ∈
      LinearMap.range (Lie.targetMapLinear J₂.Q.p K) := by
    apply range_targetMapLinear_le J₁ J₂ hq
    rw [Lie.kernelScalarExtension_tmul, one_smul, ← GroupScheme.lieKernelHomLinear_map]
    exact LinearMap.mem_range_self _ _
  obtain ⟨w', hw'⟩ := hx
  refine ⟨(Lie.kernelScalarExtension J₂.Q.P K).symm w', ?_⟩
  apply (Lie.kernelScalarExtension Y.C.G K).injective
  rw [← Lie.targetMapLinear_kernelScalarExtension, LinearEquiv.apply_symm_apply, hw']

omit [FiniteDimensional ℝ V] in
/-- The Levi `M` lies in the Levi of every rational parabolic of the inherited data. -/
theorem range_i_le_levi (J : Y.Parabolic T q₁) :
    SubgroupFunctor.range Y.i ≤ SubgroupFunctor.range (J.Q.l ≫ J.Q.p) := by
  rw [← J.inclusion, J.Q.inclusion]
  exact SubgroupFunctor.range_comp_le _ _

omit [FiniteDimensional ℝ V] in
/-- The first parabolic lies in the second. Both are dynamic parabolics of cocharacters
centralizing `M`, so the cocharacter of the second lies in the Levi of the first, and the Lie
criterion for dynamic parabolics applies. -/
theorem range_le_of_roots_subset (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂) :
    SubgroupFunctor.range J₁.Q.p ≤ SubgroupFunctor.range J₂.Q.p := by
  have hG := Y.C.redG
  have : Smooth Y.C.G.X.hom := hG.smooth
  have : IsAffineHom Y.C.G.X.hom := hG.isAffineHom
  have : ConnectedSpace Y.C.G.X.left := hG.connectedSpace
  obtain ⟨χ₁, hP₁, hL₁⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical hG J₁.Q.parabolic J₁.Q.levi
  obtain ⟨χ₂, hP₂, hL₂⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical hG J₂.Q.parabolic J₂.Q.levi
  obtain ⟨τ, -, hM⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical hG (Y.parabolics.chart 0).parabolic
    (Y.parabolics.chart 0).levi
  rw [(Y.parabolics.chart 0).inclusion] at hM
  have hτ : SubgroupFunctor.range τ ≤ Dynamic.centralizer χ₂ := by
    rw [← hL₂]
    exact (Dynamic.range_le_centralizer τ).trans (hM ▸ range_i_le_levi J₂)
  have hχ : SubgroupFunctor.range χ₂ ≤ Dynamic.parabolic χ₁ := by
    refine (Dynamic.range_le_centralizer_symm χ₂ τ hτ).trans ?_
    rw [← hM]
    refine (range_i_le_levi J₁).trans ?_
    rw [hL₁]
    exact Dynamic.centralizer_le_parabolic χ₁
  have hl := lie_le_via_range J₁ J₂ hq
  rw [hP₁, hP₂] at hl ⊢
  exact parabolic_le_parabolic_of_lieKernel dynamicSmooth dynamicConnected lieSubgroupEquality
    χ₁ χ₂ hχ fun X hX => hl (x := Additive.ofMul X) hX

omit [FiniteDimensional ℝ V] in
/-- The inclusion of the parabolic of `J₁` into the parabolic of `J₂`. -/
def nestHom (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂) :
    J₁.Q.P ⟶ J₂.Q.P :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE
    (show (SubgroupFunctor.range J₂.Q.p).IsRepresentedBy J₂.Q.p from
      ⟨J₂.Q.parabolic.isClosedSubgroup.mono_overHom, rfl⟩) J₁.Q.p (range_le_of_roots_subset J₁ J₂ hq)

omit [FiniteDimensional ℝ V] in
theorem nestHom_comp (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂) :
    nestHom J₁ J₂ hq ≫ J₂.Q.p = J₁.Q.p :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

omit [FiniteDimensional ℝ V] in
theorem map_nestHom (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂)
    (b : rationalPoints J₁.Q.P) :
    rationalPoints.map J₂.Q.p (rationalPoints.map (nestHom J₁ J₂ hq) b) =
      rationalPoints.map J₁.Q.p b := by
  conv_rhs => rw [← nestHom_comp J₁ J₂ hq]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

omit [FiniteDimensional ℝ V] in
/-- The rational points of the first parabolic lie in those of the second. -/
theorem rationalPoints_range_le (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂)
    (hq : q₁ ⊆ q₂) :
    (rationalPoints.map J₁.Q.p).range ≤ (rationalPoints.map J₂.Q.p).range := by
  rintro _ ⟨b, rfl⟩
  exact ⟨_, map_nestHom J₁ J₂ hq b⟩

omit [FiniteDimensional ℝ V] in
/-- The Levi of `J₁`, mapped into the parabolic of `J₂` and projected to its Levi. -/
def leviHom (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂) :
    J₁.L.G ⟶ J₂.L.G :=
  J₁.Q.l ≫ nestHom J₁ J₂ hq ≫ J₂.Q.retract

omit [FiniteDimensional ℝ V] in
/-- The two Levi projections of the parabolic of `J₁` to the Levi of `J₂`, through the
parabolic of `J₂` and through the Levi of `J₁`, pull back every rational character in the
same way. -/
theorem retract_comp_character (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂)
    (hq : q₁ ⊆ q₂) (χ : rationalCharacters J₂.L.G) :
    (nestHom J₁ J₂ hq ≫ J₂.Q.retract) ≫ χ.toMul =
      (J₁.Q.retract ≫ leviHom J₁ J₂ hq) ≫ χ.toMul := by
  obtain ⟨U, r, _, hr, hmul, _, _⟩ := J₁.Q.levi.exists_unipotentRadical_retraction
  apply hom_eq_to_splitTorus_of_levi J₁.Q.l r hr.1.isUnipotent hmul isSplitTorus_gm
  simp only [← Category.assoc]
  rw [J₁.Q.retract_spec, Category.id_comp]
  simp only [leviHom, Category.assoc]

omit [FiniteDimensional ℝ V] in
theorem valuationHeight_retract (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂)
    (hq : q₁ ⊆ q₂) (b : rationalPoints J₁.Q.P) :
    valuationHeight J₂.L.G
        (rationalPoints.map J₂.Q.retract (rationalPoints.map (nestHom J₁ J₂ hq) b)) =
      (valuationHeight J₁.L.G (rationalPoints.map J₁.Q.retract b)).comp
        (characterRestrict (leviHom J₁ J₂ hq)) := by
  rw [← valuationHeight_map]
  have h₁ : rationalPoints.map J₂.Q.retract (rationalPoints.map (nestHom J₁ J₂ hq) b) =
      rationalPoints.map (nestHom J₁ J₂ hq ≫ J₂.Q.retract) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have h₂ : rationalPoints.map (leviHom J₁ J₂ hq) (rationalPoints.map J₁.Q.retract b) =
      rationalPoints.map (J₁.Q.retract ≫ leviHom J₁ J₂ hq) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [h₁, h₂]
  unfold valuationHeight
  congr 2
  apply AddMonoidHom.ext
  intro χ
  rw [← Plancherel.rationalCharacterValuation_characterRestrict,
    ← Plancherel.rationalCharacterValuation_characterRestrict]
  congr 1
  exact congrArg Additive.ofMul (retract_comp_character J₁ J₂ hq χ)

omit [FiniteDimensional ℝ V] in
/-- The height of `J₂` is the height of `J₁` restricted along `leviHom`. -/
theorem height_eq_comp_leviHom (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂)
    (g : rationalPoints Y.C.G) :
    J₂.Q.height g = (J₁.Q.height g).comp (characterRestrict (leviHom J₁ J₂ hq)) := by
  obtain ⟨_, ⟨c, rfl⟩, k, hk, hg⟩ := Set.eq_univ_iff_forall.mp J₁.Q.covering g
  have hc : (rationalPoints.map J₁.Q.p c)⁻¹ * g ∈ Y.base.model.integralPoints := by
    rw [← hg, inv_mul_cancel_left]
    exact hk
  rw [J₁.Q.height_eq g c hc, J₂.Q.height_eq g (rationalPoints.map (nestHom J₁ J₂ hq) c)
    (by rwa [map_nestHom]), valuationHeight_retract]

omit [FiniteDimensional ℝ V] in
/-- A torus point of the chart of `J₁`, mapped by `leviHom`, is a torus point of the chart of
`J₂` with the same character values. -/
theorem point_leviHom (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂)
    (z : Lie.AffinePoints J₁.L.p.toSplitPinning.torus.toGrp K) :
    ∃ b : Lie.AffinePoints J₂.L.p.toSplitPinning.torus.toGrp K,
      J₁.L.point z ≫ (leviHom J₁ J₂ hq).hom.hom = J₂.L.point b ∧
      ∀ χ : D.X, Lie.characterValue (J₂.L.L.weight χ) b =
        Lie.characterValue (J₁.L.L.weight χ) z := by
  obtain ⟨a, ha, hχa⟩ := J₁.restricts.torus_reverse z
  obtain ⟨b, hb, hχb⟩ := J₂.restricts.torus a
  refine ⟨b, ?_, fun χ => (hχb χ).trans (hχa χ)⟩
  have : Mono J₂.Q.p.hom.hom := J₂.Q.parabolic.isClosedSubgroup.mono_overHom
  have h : J₁.L.point z ≫ J₁.Q.l.hom.hom ≫ (nestHom J₁ J₂ hq).hom.hom =
      J₂.L.point b ≫ J₂.Q.l.hom.hom := by
    apply (cancel_mono J₂.Q.p.hom.hom).mp
    simp only [Category.assoc, ← Grp.comp_hom_hom, nestHom_comp, J₁.Q.inclusion,
      J₂.Q.inclusion]
    rw [ha, hb]
  simp only [leviHom, Grp.comp_hom_hom]
  rw [← Category.assoc J₁.Q.l.hom.hom, ← Category.assoc, h, Category.assoc,
    ← Grp.comp_hom_hom, J₂.Q.retract_spec, Grp.id_hom_hom, Category.comp_id]

omit [FiniteDimensional ℝ V] in
/-- Restricting a rational character of the Levi of `J₂` along `leviHom` does not change its
image in the character lattice. -/
theorem restrict_leviHom (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂)
    (χ : rationalCharacters J₂.L.G) :
    LeviHeight.restrict J₁.L.p J₁.L.L (characterRestrict (leviHom J₁ J₂ hq) χ) =
      LeviHeight.restrict J₂.L.p J₂.L.L χ := by
  apply J₁.L.L.weight.injective
  apply Chart.character_ext J₁.L.p.isSplitTorus
  intro z
  obtain ⟨b, hb, hχ⟩ := point_leviHom J₁ J₂ hq z
  rw [← hχ (LeviHeight.restrict J₂.L.p J₂.L.L χ), J₁.L.character_point, J₂.L.character_point,
    ← hb, Category.assoc]
  rfl

/-- The height vector of `J₂` is the orthogonal projection of that of `J₁`. -/
theorem heightVector_eq (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂)
    (he : t.Invariant e) (g : rationalPoints Y.C.G) :
    J₂.heightVector g = (t.flat e T₂).orthogonalProjectionOnto (J₁.heightVector g : V) := by
  have hs := (Chart.Restricts.subsystem J₂.restricts).restricts Y.realizes
  apply J₂.height.1
  rw [J₂.eval_heightVector, height_eq_comp_leviHom J₁ J₂ hq, ← J₁.eval_heightVector]
  apply AddMonoidHom.ext
  intro χ
  rw [J₂.L.eval_projection he hs, AddMonoidHom.comp_apply]
  change e (J₁.heightVector g).val (ratMap D.X (LeviHeight.restrict J₁.L.p J₁.L.L
    (characterRestrict (leviHom J₁ J₂ hq) χ))) = _
  rw [restrict_leviHom]

end Inherited.Parabolic

/-- Nested rational parabolics of the same inherited data have nested rational points, and the
height of the larger one is the orthogonal projection of the height of the smaller one. -/
theorem nestedParabolicViaDynamics : NestedParabolicStatement.{i,x,y,r,u,w} := by
  intro D I R S T₁ T₂ q₁ q₂ k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ Y J₁ J₂ he _ hq
  exact ⟨Inherited.Parabolic.rationalPoints_range_le J₁ J₂ hq,
    Inherited.Parabolic.heightVector_eq J₁ J₂ hq he⟩

end Langlands.Endoscopy.Weighted.Facet
