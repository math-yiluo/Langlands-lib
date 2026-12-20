import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryLevi
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Normalized constant terms of auxiliary tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u

variable {F : Type u} [Field F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}

/-- The right action in the twisted chart commutes with projection. -/
theorem Auxiliary.project_right (E : Auxiliary θ φ) (p x : rationalPoints J) :
    E.project ((rationalTwist φ).right p x) =
      (rationalTwist θ).right (E.project p) (E.project x) := by
  change E.project (p * rationalPoints.map φ.hom x) =
    E.project p * rationalPoints.map θ.hom (E.project x)
  rw [map_mul]
  congr 1
  have h := congrArg (fun f : J ⟶ H => x ≫ f.hom.hom) E.intertwines
  simpa only [Auxiliary.project, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

variable [TopologicalSpace F] [IsAffine H.X.left] [IsAffine J.X.left]

/-- Joint continuity follows by pulling back through the open projection in the first variable. -/
theorem Auxiliary.Action.continuous_uncurry [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType J.X.hom] (A : E.Action) :
    Continuous (fun q : rationalPoints H × rationalPoints J => A.act q.1 q.2) := by
  have hπ : IsOpenQuotientMap E.project :=
    ⟨A.surjective, continuous_rationalPointMap F E.π.hom.hom, A.openMap⟩
  have h := hπ.prodMap (IsOpenQuotientMap.id (X := rationalPoints J))
  rw [h.isQuotientMap.continuous_iff]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, A.lifted]
  change Continuous fun q : rationalPoints J × rationalPoints J =>
    q.1⁻¹ * q.2 * rationalPoints.map φ.hom q.1
  exact (continuous_fst.inv.mul continuous_snd).mul
    ((continuous_rationalPointMap F φ.hom.hom.hom).comp continuous_fst)

variable [IsAffine M.X.left] [IsAffine N.X.left]
  (L : AuxiliaryLevi E B)

namespace AuxiliaryLevi

/-- The central inclusion on points respects the chosen identification of tori. -/
theorem chart_i_includeCenter (c : rationalPoints B.C.toGrp) :
    L.up.chart.i (B.includeCenter c) =
      E.includeCenter (rationalPoints.map (CommGroupScheme.groupHom L.center.hom) c) := by
  rw [L.up.points]
  have h := congrArg (fun f : B.C.toGrp ⟶ J => c ≫ f.hom.hom) L.central
  simpa only [Auxiliary.includeCenter, rationalPoints.map_apply, Grp.comp_hom_hom,
    Category.assoc] using h

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType H.X.hom] (S : Stable E)

/-- The point where the upstairs test is evaluated in the constant term. -/
def argument (y : rationalPoints N) (z : L.down.chart.U × L.down.chart.K) : rationalPoints J :=
  S.action.act z.2.val ((rationalTwist φ).right (L.up.chart.j y) (L.radical z.1).val)

theorem constant_eq (f : E.testSpace S.χ) (y : rationalPoints N) :
    L.constant S f y = (L.down.chart.root (B.project y) : ℂ) *
      ∫ z, f.val (L.argument S y z) ∂L.down.chart.du.prod L.down.chart.dk := rfl

theorem continuous_argument [LocallyOfFiniteType J.X.hom] :
    Continuous fun q : rationalPoints N × (L.down.chart.U × L.down.chart.K) =>
      L.argument S q.1 q.2 :=
  S.action.continuous_uncurry.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
      (L.up.chart.product.continuous.comp
        (continuous_fst.prodMk (L.radical.continuous.comp (continuous_fst.comp continuous_snd)))))

theorem project_argument (y : rationalPoints N) (z : L.down.chart.U × L.down.chart.K) :
    E.project (L.argument S y z) = (rationalTwist θ).conj z.2.val
      ((rationalTwist θ).right (L.down.chart.j (B.project y)) z.1.val) := by
  rw [argument, S.action.projects, E.project_right, L.project, L.sectionU]

/-- A single pair of compact sets bounds the projected Levi support and all the
supports in the two integration variables. -/
theorem compact_bounds (f : E.testSpace S.χ) :
    ∃ D : Set (rationalPoints M), IsCompact D ∧
      ∃ W : Set (L.down.chart.U × L.down.chart.K), IsCompact W ∧
        ∀ y z, f.val (L.argument S y z) ≠ 0 → B.project y ∈ D ∧ z ∈ W := by
  obtain ⟨R, hR, hf⟩ := f.property.2.2
  have hQ := L.down.chart.isCompact_conjPreimage hR
  have : CompactSpace L.down.chart.K := isCompact_iff_compactSpace.mp L.down.chart.compact
  refine ⟨_, hQ.image continuous_fst, _, (hQ.image continuous_snd).prod isCompact_univ, ?_⟩
  intro y z h
  have hz := hf _ h
  rw [L.project_argument] at hz
  have hmem := L.down.chart.mem_conjPreimage z.2 hz
  exact ⟨⟨_, hmem, rfl⟩, ⟨_, hmem, rfl⟩, Set.mem_univ _⟩

theorem projected_support (f : E.testSpace S.χ) :
    ∃ D : Set (rationalPoints M), IsCompact D ∧
      ∀ y, L.constant S f y ≠ 0 → B.project y ∈ D := by
  obtain ⟨D, hD, _, _, hb⟩ := L.compact_bounds S f
  refine ⟨D, hD, fun y hy => ?_⟩
  by_contra h
  have hz : ∀ z, f.val (L.argument S y z) = 0 := fun z =>
    not_ne_iff.mp fun hn => h (hb y z hn).1
  apply hy
  simp only [constant_eq, hz, integral_zero, mul_zero]

/-- A locally constant family with uniformly compact support in the second variable
is locally constant as a family of functions. -/
private theorem locallyConstant_family {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (g : X → Z → ℂ) (hg : IsLocallyConstant fun q : X × Z => g q.1 q.2)
    {W : Set Z} (hW : IsCompact W) (hs : ∀ x z, g x z ≠ 0 → z ∈ W) :
    IsLocallyConstant g := by
  apply (IsLocallyConstant.iff_eventually_eq g).mpr
  intro x
  have he : ∀ᶠ x' in 𝓝 x, ∀ z ∈ W, g x' z = g x z := by
    apply hW.eventually_forall_of_forall_eventually
    intro z _
    have h₀ : IsLocallyConstant fun q : X × Z => g x q.2 :=
      hg.comp_continuous (continuous_const.prodMk continuous_snd)
    filter_upwards [hg.eventually_eq (x, z), h₀.eventually_eq (x, z)] with q h h'
    exact h.trans h'.symm
  filter_upwards [he] with x' hx'
  funext z
  by_cases hz : z ∈ W
  · exact hx' z hz
  · rw [not_ne_iff.mp (mt (hs x' z) hz), not_ne_iff.mp (mt (hs x z) hz)]

section Analysis
variable [LocallyOfFiniteType J.X.hom]

/-- Local constancy in the Levi variable, uniformly in the integration variables. -/
theorem isLocallyConstant_constant (f : E.testSpace S.χ) : IsLocallyConstant (L.constant S f) := by
  obtain ⟨_, _, _, hW, hb⟩ := L.compact_bounds S f
  have hg := locallyConstant_family (fun y z => f.val (L.argument S y z))
    (f.property.1.comp_continuous (L.continuous_argument S)) hW (fun y z h => (hb y z h).2)
  have hπ : Continuous B.project := continuous_rationalPointMap F B.π.hom.hom
  exact (L.down.chart.smooth.comp_continuous hπ).comp₂ hg
    (fun r g => (r : ℂ) * ∫ z, g z ∂L.down.chart.du.prod L.down.chart.dk)

/-- The constant term uses an absolutely integrable test on the downstairs product. -/
theorem integrable_constant (f : E.testSpace S.χ) (y : rationalPoints N) :
    Integrable (fun z => f.val (L.argument S y z)) (L.down.chart.du.prod L.down.chart.dk) := by
  let : SecondCountableTopology L.down.chart.U :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology L.down.chart.K :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨_, _, _, hW, hb⟩ := L.compact_bounds S f
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hW ?_)
  · exact f.property.1.continuous.comp
      ((L.continuous_argument S).comp (continuous_const.prodMk continuous_id))
  · intro z hz
    by_contra h
    exact hz (hb y z h).2

end Analysis

/-- Central translation passes through the radical action and lifted conjugation. -/
theorem argument_translate (c : rationalPoints B.C.toGrp) (y : rationalPoints N)
    (z : L.down.chart.U × L.down.chart.K) :
    L.argument S (B.includeCenter c * y) z =
      E.includeCenter (rationalPoints.map (CommGroupScheme.groupHom L.center.hom) c) *
        L.argument S y z := by
  have hj : L.up.chart.j (B.includeCenter c * y) =
      (rationalTwist φ).left (L.up.chart.i (B.includeCenter c)) (L.up.chart.j y) :=
    L.up.chart.left _ _
  rw [argument, hj, TwistedSpace.commute, L.chart_i_includeCenter]
  exact S.action.act_translate _ _ _

variable [LocallyOfFiniteType M.X.hom] (T : Stable B)

/-- The normalizing factor is unchanged and the integral has inverse central character. -/
theorem constant_translate (hχ : L.SameCharacter S T) (f : E.testSpace S.χ)
    (c : rationalPoints B.C.toGrp) (y : rationalPoints N) :
    L.constant S f (B.includeCenter c * y) = ((T.χ c)⁻¹ : ℂˣ).val * L.constant S f y := by
  have hk : B.project (B.includeCenter c) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [T.action.kernel]
    exact ⟨c, rfl⟩
  unfold SameCharacter at hχ
  simp only [constant_eq, map_mul, hk, one_mul, L.argument_translate, f.property.2.1,
    hχ, MonoidHom.comp_apply, integral_const_mul]
  exact mul_left_comm _ _ _

variable [LocallyOfFiniteType J.X.hom]

/-- Normalized parabolic restriction on auxiliary tests, with the downstairs measures. -/
def constantTest (hχ : L.SameCharacter S T) : E.testSpace S.χ →ₗ[ℂ] B.testSpace T.χ where
  toFun f := ⟨L.constant S f, L.isLocallyConstant_constant S f, L.constant_translate S T hχ f,
    L.projected_support S f⟩
  map_add' f g := by
    ext y
    change L.constant S (f + g) y = L.constant S f y + L.constant S g y
    simp only [constant_eq, Submodule.coe_add, Pi.add_apply]
    rw [integral_add (L.integrable_constant S f y) (L.integrable_constant S g y), mul_add]
  map_smul' c f := by
    ext y
    change L.constant S (c • f) y = c * L.constant S f y
    simp only [constant_eq, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact mul_left_comm _ _ _

@[simp]
theorem constantTest_apply (hχ : L.SameCharacter S T) (f : E.testSpace S.χ) (y : rationalPoints N) :
    (L.constantTest S T hχ f).val y = L.constant S f y := rfl

end AuxiliaryLevi

/-- The normalized integral defines a unique complex linear map of auxiliary test spaces. -/
theorem auxiliaryTest : AuxiliaryTestStatement.{u} := by
  intro F _ _ _ _ _ H J M N _ _ _ _ _ _ _ _ θ φ σ ψ E B L S T hχ
  refine ⟨L.constantTest S T hχ, fun _ _ => rfl, fun C hC => ?_⟩
  ext f y
  exact hC f y

end Langlands.Endoscopy.SimultaneousTransfer
