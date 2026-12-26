import Langlands.Endoscopy.Weighted.DistinguishedBase
import Langlands.Endoscopy.Weighted.CellTermEquiv
import Langlands.Endoscopy.Weighted.LocalFaceModel
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Integral orbits on a model of the base Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Langlands.AlgebraicGeometry.PointTopology Nonstandard SimultaneousTransfer
open RationalLie GeometricLie StableOrbit
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F

namespace RationalLie
variable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffine M.X.left]
    (N : IntegralModel ↥𝒪[F] F M) (x : Space M)

/-- Rational Lie vectors conjugate over the separable closure. -/
def GeometricConjugate (y : Space M) : Prop :=
  ∃ a : Points K M, a • (GeometricLie.extend K M x).val = (GeometricLie.extend K M y).val

/-- The distinguished rational orbit meets the lattice, the integral points in
its geometric class form one orbit, and their stabilizers have integral compact subgroups. -/
structure IntegralOrbit : Prop where
  exists_mem : ∃ g : rationalPoints M, g • x ∈ lattice N
  transitive : ∀ y z : Space M, GeometricConjugate x y → GeometricConjugate x z →
    y ∈ lattice N → z ∈ lattice N → ∃ k ∈ N.integralPoints, k • y = z
  bounded : ∀ y : Space M, GeometricConjugate x y → y ∈ lattice N →
    ∀ J : Subgroup (rationalPoints M), IsCompact (J : Set (rationalPoints M)) →
      J ≤ stabilizer (rationalPoints M) y → J ≤ N.integralPoints

variable {N x} [LocallyOfFiniteType M.X.hom]

theorem IntegralOrbit.singleOrbit (ho : IntegralOrbit N x)
    (A : LieClassPoints (Points K M) (GeometricLie.extend K M x))
    (D : LieSumData.{u,u,u,i,j,k} F) (H : OpenSubgroup D.G)
    (i : LeviClasses x ≃ D.C) (p : rationalPoints M ≃ₜ* D.G) (l : Space M → D.L)
    (hinj : Function.Injective l) (hact : ∀ (g : rationalPoints M) (y : Space M), l (g • y) = p g • l y)
    (hpoint : ∀ c, D.point (i c) = l (GeometricLie.endpoint K M x (A.repr c)))
    (hlat : ∀ y, l y ∈ D.U ↔ y ∈ lattice N) (hunit : ∀ g, p g ∈ H ↔ g ∈ N.integralPoints) :
    D.SingleOrbit H (i (LieClassPoints.origin (Points K M) (GeometricLie.extend K M x))) := by
  let c := LieClassPoints.origin (Points K M) (GeometricLie.extend K M x)
  let t : Transporter (Points K M) (GeometricLie.extend K M x) :=
    ⟨1, by rw [one_smul]; exact (GeometricLie.extend K M x).property⟩
  have ht : GeometricLie.endpoint K M x t = x := by
    apply (fixedEquiv K M).injective
    apply Subtype.ext
    exact (GeometricLie.extend_endpoint K M x t).trans (one_smul _ _)
  obtain ⟨m, hm⟩ := (rationalClass_eq_iff K M x (A.repr c) t).mp (A.class_repr c)
  rw [ht] at hm
  let y (d : LeviClasses x) (g : D.G) := p.symm (g⁻¹) • GeometricLie.endpoint K M x (A.repr d)
  have hy (d g) : l (y d g) = g⁻¹ • D.point (i d) := by
    unfold y
    rw [hpoint, hact, p.apply_symm_apply]
  have hmem (d g) : g⁻¹ • D.point (i d) ∈ D.U ↔ y d g ∈ lattice N := by
    rw [← hy, hlat]
  have hgeom (d g) : GeometricConjugate x (y d g) := by
    unfold GeometricConjugate y
    rw [GeometricLie.extend_smul, GeometricLie.extend_endpoint, ← mul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := ho.exists_mem
  let b := (p (a * m⁻¹))⁻¹
  have hb : y c b ∈ lattice N := by
    unfold y b
    rw [inv_inv, p.symm_apply_apply, ← hm, mul_smul, inv_smul_smul]
    exact ha
  refine ⟨⟨b, (hmem c b).mpr hb⟩, ?_, ?_, ?_⟩
  · intro d g hg
    obtain ⟨d, rfl⟩ := i.surjective d
    obtain ⟨k, _, hk⟩ := ho.transitive _ _ (hgeom c b) (hgeom d g) hb ((hmem d g).mp hg)
    apply congrArg i
    refine (A.class_repr d).symm.trans (Eq.trans ?_ (A.class_repr c))
    apply (rationalClass_eq_iff K M x _ _).mpr
    refine ⟨(p.symm (g⁻¹))⁻¹ * (k * p.symm (b⁻¹)), ?_⟩
    unfold y at hk
    rw [mul_smul, mul_smul, hk]
    exact inv_smul_smul _ _
  · intro g g' hg hg'
    obtain ⟨k, hk, he⟩ := ho.transitive _ _ (hgeom c g) (hgeom c g')
      ((hmem c g).mp hg) ((hmem c g').mp hg')
    refine ⟨p k, (hunit k).mpr hk, ?_⟩
    rw [← hy, ← hy, ← hact, he]
  · intro g hg J hJ hfix
    let f := p.symm.toMulEquiv.toMonoidHom
    have hf : J.map f ≤ N.integralPoints := by
      refine ho.bounded _ (hgeom c g) ((hmem c g).mp hg) (J.map f)
        (hJ.image p.symm.continuous) ?_
      rintro _ ⟨j, hj, rfl⟩
      apply mem_stabilizer_iff.mpr
      apply hinj
      change l (p.symm j • y c g) = _
      rw [hact, p.apply_symm_apply, hy]
      exact mem_stabilizer_iff.mp (hfix hj)
    intro j hj
    have hj' := (hunit (p.symm j)).mpr (hf ⟨j, hj, rfl⟩)
    rw [p.apply_symm_apply] at hj'
    exact hj'

end RationalLie

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (b : RegularParameter π ρ S)

local notation "τ" => C.chartVector 0
local notation "ξ" => C.modelVector h (τ)
local notation "ι₀" => C.B.cellLeviHom (ξ)
local notation "K₀" => CentralizerArrangement.unitOn C.B (ι₀) (C.B.cellLeviHom_closed (ξ))
local notation "R₀" => U.faceRow h (τ) (Eq.ge (C.chart_zeros 0)) b

/-- Pass from a closed integral Levi model to the cell used in the base count. -/
theorem singleBaseOrbit_of_integralOrbit (N : IntegralModel ↥𝒪[F] F C.M)
    (φ : N.Hom C.B C.i) (hc : IsClosedSubgroup φ.hom) (ho : IntegralOrbit N (U.y b)) :
    U.SingleBaseOrbit h b (U.distinguished b) := by
  have hs := (C.centralizer_iff _).mpr (C.chart_zeros 0)
  have hr := C.B.isRepresentedBy_cellLeviHom (ξ)
  rw [C.generic_modelVector] at hr
  let f := hs.isoOfIsRepresentedBy hr
  have hf : f.hom ≫ (ι₀) = C.i := hs.isoOfIsRepresentedBy_hom_comp hr
  have hface : f.hom = C.faceMap h (τ) (Eq.ge (C.chart_zeros 0)) := by
    apply hr.hom_ext
    rw [hf, C.faceMap_comp]
  let : Mono C.i.hom.hom := hs.1
  let : Mono f.hom.hom.hom := mono_of_mono_fac (congrArg (fun j => j.hom.hom) hf)
  refine ho.singleOrbit (U.orbit b).A (R₀).row ⟨(K₀).K, (K₀).isOpen⟩
    (Equiv.refl _) (cellPointsEquiv f) (Lie.targetMapLinear f.hom F)
    (Lie.targetMapLinear_injective f.hom F) ?_ ?_ ?_ ?_
  · intro g y
    exact target_smul C.M f.hom g y
  · intro c
    rw [hface]
    rfl
  · intro y
    change Lie.targetMapLinear (ι₀) F (Lie.targetMapLinear f.hom F y) ∈ lattice C.B ↔ _
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, hf]
    exact (φ.mem_lieLattice_iff hc ((GenericLie.equiv ↥𝒪[F] C.M).symm y)).symm
  · intro g
    rw [φ.integralPoints_eq_comap hc]
    change rationalPoints.map (ι₀) (rationalPoints.map f.hom g) ∈ C.B.integralPoints ↔
      rationalPoints.map C.i g ∈ C.B.integralPoints
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hf]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
