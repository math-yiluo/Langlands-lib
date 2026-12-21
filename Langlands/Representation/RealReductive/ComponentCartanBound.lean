import Langlands.Representation.RealReductive.CayleyChainStep
import Langlands.Representation.RealReductive.CompactCartanRegularOrbit
import Langlands.Representation.RealReductive.RegularCompactConjugation
import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Langlands.Representation.RealReductive.ReductiveRealizationCartanParameters

/-! # Compact Cartan centralizers and stabilizers of component parameters -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Algebra.HarishChandra MeasureTheory
open scoped Classical Langlands.RealReductive TensorProduct ContDiff Manifold
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
open private linear_eq_of_regular_value from Langlands.Representation.RealReductive.CayleyWallWeylAction
open private imaginary_ext from Langlands.Representation.RealReductive.CompactWallOrientation
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000

namespace RealReductiveGroup
variable {t : LieSubalgebra ℝ R.lieAlgebra} {p : t →ₗ[ℝ] ℂ} {g : G}
local notation "W" => rootReflectionGroup (R.cartanSliceSubalgebra t)

/-- A normalizer action on the dual of a compact Cartan which fixes a
regular parameter in an inner-type group is trivial on the whole dual. -/
theorem cartanConjForms_eq_self_of_regular (hI : R.IsInnerType) (ht : R.IsCompactCartan t)
    (hr : R.IsRegularParameter t p) (hg : R.conjSubalgebra g t = t)
    (hp : R.cartanConjForms hg p = p) (b : t →ₗ[ℝ] ℂ) : R.cartanConjForms hg b = b := by
  let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  let : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
  let : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
  obtain ⟨X,hX,_⟩ := R.exists_isDominant_positiveRootsOf ht p
  have hΔ : R.IsPositiveSystem t (R.positiveRootsOf t X) := ⟨X,hX,rfl⟩
  let : Finite W := (R.isSplitCartan_cartanSliceSubalgebra t ht.1).finite_rootReflectionGroup
  let L : (t →ₗ[ℝ] ℂ) →ₗ[ℝ] (R.cartanSliceSubalgebra t →ₗ[ℂ] ℂ) :=
    R.cartanSliceFormLinear.restrictScalars ℝ
  let f (w : W) := (w.val.toLinearMap.restrictScalars ℝ).comp L
  let d := L.comp (R.cartanConjForms hg).toLinearMap
  have hf (a : t →ₗ[ℝ] ℂ) : ∃ w : W, f w a = d a := by
    apply (R.cartanSliceParameterCharacter_eq_iff ht.1 (R.cartanSliceForm t a)
      (R.cartanSliceForm t (R.cartanConjForms hg a))).mp
    rw [R.cartanSliceParameterCharacter_compact ht hΔ,
      R.cartanSliceParameterCharacter_compact ht hΔ,
      R.compactCartanCentralCharacter_cartanConjForms hI ht hΔ hg]
  have h1 : f 1 p = d p := congrArg L hp.symm
  have he : R.cartanSliceForm t b = R.cartanSliceForm t (R.cartanConjForms hg b) :=
    linear_eq_of_regular_value f d hf p (R.injective_cartanSliceForm_orbit ht hr) 1 h1 b
  ext1 Y
  have he' := LinearMap.congr_fun he.symm (R.cartanSliceEquiv t ((1 : ℂ) ⊗ₜ[ℝ] Y))
  simpa only [R.cartanSliceForm_apply_equiv,LinearMap.liftBaseChange_tmul,one_smul] using he'

/-- The stabilizer of a regular parameter is the pointwise centralizer. -/
theorem fixesCartanParameter_iff_of_regular (hI : R.IsInnerType) (ht : R.IsCompactCartan t)
    (hr : R.IsRegularParameter t p) : R.FixesCartanParameter t p g ↔ ∀ X ∈ t, R.adjoint g X = X := by
  refine ⟨fun h => ?_,fun h X => ⟨X,h X X.property,rfl⟩⟩
  have hg : R.conjSubalgebra g t = t := by
    apply conjSubalgebra_eq_of_mapsTo
    intro X hX
    obtain ⟨Y,hY,_⟩ := h ⟨X,hX⟩
    change R.adjoint g X ∈ t
    rw [hY]
    exact Y.property
  have hp : R.cartanConjForms hg p = p := by
    ext1 X
    obtain ⟨Y,rfl⟩ := (R.cartanConjLieEquiv hg).surjective X
    obtain ⟨Z,hZ,he⟩ := h Y
    change R.cartanConjForms hg p (R.cartanConjLieEquiv hg Y) = p (R.cartanConjLieEquiv hg Y)
    rw [R.cartanConjForms_apply_cartanConjLieEquiv,
      show R.cartanConjLieEquiv hg Y = Z from Subtype.ext ((R.coe_cartanConjLieEquiv hg Y).trans hZ),he]
  intro X hX
  let Y : t := ⟨X,hX⟩
  have hy : R.cartanConjLieEquiv hg Y = Y := by
    apply imaginary_ext
    intro a _
    have he := R.cartanConjForms_apply_cartanConjLieEquiv hg a Y
    rw [cartanConjForms_eq_self_of_regular hI ht hr hg hp] at he
    exact congrArg Complex.im he
  exact (R.coe_cartanConjLieEquiv hg Y).symm.trans (congrArg Subtype.val hy)
end RealReductiveGroup

namespace ParabolicPair
variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (U : Subgroup G)
local notation "M" => P.zeroLeviSubgroup

/-- The full Cartan subgroup of a compact Cartan of the zero Levi maps into `U`. -/
def HasComponentCartanBound : Prop :=
  ∃ t : LieSubalgebra ℝ P.zeroLevi.lieAlgebra, P.zeroLevi.IsCompactCartan t ∧
    ∀ g : P.zeroLevi.cartanSubgroup t, ((g : M) : G) ∈ U

theorem HasComponentStabilizerBound.cartanBound {P : ParabolicPair R}
    {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {U : Subgroup G}
    (h : P.HasComponentStabilizerBound σ U) : P.HasComponentCartanBound U := by
  obtain ⟨t,p,_,_,_,ht,_,hs⟩ := h
  refine ⟨t,ht,fun g => hs _ (P.zeroLevi.cartanSubgroup_mem_maximalCompact_of_isCompactCartan ht g) ?_⟩
  exact fun X => ⟨X,g.property X X.property,rfl⟩

theorem hasComponentStabilizerBound_iff (hI : R.IsInnerType)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    P.HasComponentStabilizerBound σ U ↔ P.HasComponentCartanBound U := by
  refine ⟨fun h => h.cartanBound,?_⟩
  rintro ⟨t,ht,hU⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : T2Space M := P.zeroLevi.t2Space
  let : LocallyCompactSpace P.zeroLevi.zeroGroup := P.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure P.zeroLevi.zeroGroup := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure P.zeroLevi.zeroGroup).IsHaarMeasure
  obtain ⟨p,hp⟩ := P.zeroLevi.exists_connectedDiscreteSeriesParameter P.zeroLevi_zeroGroup_eq_top μ ht hd
  refine ⟨t,p,inferInstance,inferInstance,μ,ht,hp,?_⟩
  intro g _ hf
  have hr := P.zeroLevi.isRegularParameter_of_connectedDiscreteSeriesParameter
    P.zeroLevi_zeroGroup_eq_top μ ht hp
  have hM := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  exact hU ⟨⟨g,by rw [P.zeroLevi_zeroGroup_eq_top]; trivial⟩,
    (fixesCartanParameter_iff_of_regular hM ht hr).mp hf⟩

/-- For a normal subgroup it suffices to test any prescribed compact Cartan. -/
theorem hasComponentCartanBound_iff [U.Normal] {t : LieSubalgebra ℝ P.zeroLevi.lieAlgebra}
    (ht : P.zeroLevi.IsCompactCartan t) : P.HasComponentCartanBound U ↔
      ∀ g : P.zeroLevi.cartanSubgroup t, ((g : M) : G) ∈ U := by
  refine ⟨?_,fun h => ⟨t,ht,h⟩⟩
  rintro ⟨t',ht',hb⟩ g
  obtain ⟨k,hk⟩ := P.zeroLevi.exists_conjSubalgebra_eq_of_isCompactCartan ht' ht
  let k₀ : P.zeroLevi.zeroGroup := ⟨k.val,P.zeroLevi.maximalCompact_le_zeroGroup k.property⟩
  have he : P.zeroLevi.cartanSubgroup t =
      (P.zeroLevi.cartanSubgroup t').map (MulAut.conj k₀).toMonoidHom := by
    rw [← P.zeroLevi.cartanSubgroup_conjSubalgebra, show P.zeroLevi.conjSubalgebra k₀.val t' = t from hk]
  have hg := he.le g.property
  obtain ⟨x,hx,he'⟩ := hg
  change (((g.val : M)) : G) ∈ U
  rw [← he']
  exact (inferInstance : U.Normal).conj_mem _ (hb ⟨x,hx⟩) (k.val : G)

variable (Q : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
local notation "B" => Q.zeroLeviParabolic P hle
local notation "E" => ContinuousMulEquiv.symm (Q.zeroLeviParabolicCoefficientEquiv P hle)

/-- The inclusion for the iterated zero Levi is exactly the inclusion
of the compact part of the original Cartan. -/
theorem hasComponentCartanBound_zeroLeviParabolic_iff (V : Subgroup Q.zeroLeviSubgroup) [V.Normal]
    {s : LieSubalgebra ℝ R.lieAlgebra} (hs : R.IsThetaStableCartan s)
    (hp : P.splitPart = (s.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype) :
    (B).HasComponentCartanBound V ↔
      ∀ b : R.cartanCompactPart s, ((b : R.zeroGroup) : G) ∈ V.map Q.zeroLeviSubgroup.subtype := by
  let t := P.zeroLeviCartan RealReductive.zeroLeviLieAlgebra s
  have ht : P.zeroLevi.IsCompactCartan t :=
    P.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hs hp
  obtain ⟨e,he⟩ := P.exists_zeroLeviCartanGroup_equiv RealReductive.zeroLeviLieAlgebra hs hp
  have hE : ∀ g : M, (B).zeroLevi.toUnits (E g) = P.zeroLevi.toUnits g := fun _ => rfl
  have hD : P.zeroLevi.dagger = (B).zeroLevi.dagger := by
    rw [zeroLevi_dagger,zeroLevi_dagger,zeroLevi_dagger]
  let t' := P.zeroLevi.subalgebraOfToUnitsEquiv (B).zeroLevi E hE t
  have ht' : (B).zeroLevi.IsCompactCartan t' :=
    P.zeroLevi.isCompactCartan_subalgebraOfToUnitsEquiv (B).zeroLevi E hE t hD ht
  rw [(B).hasComponentCartanBound_iff V ht']
  let L := P.zeroLevi.lieAlgEquivOfToUnitsEquiv E (B).zeroLevi hE
  constructor
  · intro h b
    obtain ⟨x,rfl⟩ := e.surjective b
    let g : M := x.val.val
    let y : (B).zeroLevi.zeroGroup := ⟨E g,by rw [(B).zeroLevi_zeroGroup_eq_top]; trivial⟩
    have hy : y ∈ (B).zeroLevi.cartanSubgroup t' := by
      rintro _ ⟨X,hX,rfl⟩
      exact (P.zeroLevi.lieAlgEquivOfToUnitsEquiv_adjoint E (B).zeroLevi hE g X).symm.trans
        (congrArg L (x.property X hX))
    exact ⟨(E g).val,h ⟨y,hy⟩,he x⟩
  · intro h y
    obtain ⟨g,hg⟩ := (E).surjective y.val.val
    let x : P.zeroLevi.zeroGroup := ⟨g,by rw [P.zeroLevi_zeroGroup_eq_top]; trivial⟩
    have hx : x ∈ P.zeroLevi.cartanSubgroup t := by
      intro X hX
      apply L.injective
      change L (P.zeroLevi.adjoint g X) = L X
      rw [show L (P.zeroLevi.adjoint g X) = (B).zeroLevi.adjoint (E g) (L X) from
        P.zeroLevi.lieAlgEquivOfToUnitsEquiv_adjoint E (B).zeroLevi hE g X,hg]
      exact y.property (L X) ⟨X,hX,rfl⟩
    obtain ⟨a,ha,hea⟩ := h (e ⟨x,hx⟩)
    have heq : a = (E g).val := Subtype.ext (hea.trans (he ⟨x,hx⟩).symm)
    rw [hg] at heq
    exact heq ▸ ha
end ParabolicPair

namespace RealReductiveGroup.RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
local notation "B" => Q.zeroLeviParabolic P hle
local notation "V" => C.wallLeviExtension hh ht Q hQ

/-- Both tests can be made on the initial Cartan and coefficient. -/
theorem hasInnerWallTest_iff [ConnectedSpace G] (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    {s : LieSubalgebra ℝ R.lieAlgebra} (hs : R.IsThetaStableCartan s)
    (hp : P.splitPart = (s.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign) :
    C.HasInnerWallTest hh ht Q hQ P hle σ ↔
      (∀ b : R.cartanCompactPart s, ((b : R.zeroGroup) : G) ∈ (V).map Q.zeroLeviSubgroup.subtype) ∧
      ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z := by
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  have he : Q.zeroLeviParabolicCoefficientEquiv P hle
      ((B).compactLeviToZeroLevi (C.innerWallSign hh ht Q hQ B)) = c := Subtype.ext hc.symm
  rw [HasInnerWallTest, (B).hasComponentStabilizerBound_iff _ V hI
    (Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hd),
    P.hasComponentCartanBound_zeroLeviParabolic_iff Q hle V hs hp, he]
end RealReductiveGroup.RealCartanRootTriple

end Langlands.RealReductive
