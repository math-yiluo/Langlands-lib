import Langlands.Endoscopy.Weighted.SplitToralTransport
import Langlands.Endoscopy.Weighted.CentralizerGoodPosition
import Langlands.Endoscopy.Weighted.ScalarUnits
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectOfSection
import Langlands.LocalField.SuppliedPadicExtension

/-! # Compact stabilizers of integral vectors with unit discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open Nonstandard RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

attribute [local instance] actualDescentPointTop descentPointGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The stabilizer at `x` has all its compact subgroups inside the integral
points of `M`. This is the condition used for maximal compact normalization. -/
def IntegralCompactSubgroups [IsAffine G.X.left] (M : IntegralModel ↥𝒪[F] F G) (x : Space G) :
    Prop :=
  ∀ J : Subgroup (rationalPoints G), IsCompact (J : Set (rationalPoints G)) →
    J ≤ stabilizer (rationalPoints G) x → J ≤ M.integralPoints

/-- On the toral target, every compact stabilizer subgroup comes from
integral points of the torus model. -/
theorem SplitToralTarget.compact_le_integral [IsAffine G.X.left]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ G}
    {z : Space G} (hz : SplitToralTarget j z)
    {M : IntegralModel ↥𝒪[F] F G} {N : IntegralModel ↥𝒪[F] F T.toGrp}
    (hn : RelativeTorus.IsTorus N.group) (φ : N.Hom M j)
    (J : Subgroup (rationalPoints G)) (hc : IsCompact (J : Set (rationalPoints G)))
    (hs : J ≤ stabilizer (rationalPoints G) z) : J ≤ M.integralPoints := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsAffineHom T.toGrp.X.hom := hz.split.isAffineHom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : IsClosedImmersion j.hom.hom.left := hz.maximal.2.1
  have he : _root_.Topology.IsClosedEmbedding (rationalPoints.map j) :=
    isClosedEmbedding_rationalPointMap F j.hom.hom
  have hJ : J.comap (rationalPoints.map j) ≤ N.integralPoints :=
    le_integralPoints_of_isCompact_of_commute N hn.isReductive _ (he.isCompact_preimage hc)
      (fun a _ b _ => hz.split.points_mul_comm a b)
  rw [stabilizer_eq_elementCentralizer, ← hz.centralizer.2] at hs
  intro g hg
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp (hs hg)
  exact φ.map_mem_integralPoints (hJ hg)

variable {E : Type u} [Field E] [Algebra F E]
local notation "GE" => baseChanged F E G
private local instance affine : IsAffineHom (GE).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Equivariance for the canonical extension of rational points and Lie vectors. -/
theorem extend_action (g : rationalPoints G) (x : Space G) :
    extend E (g • x) = rationalExtend F E G g • extend E x := by
  have e : Lie.affineBaseChangeEquiv F E G E
      (AffineWeil.sectionsCoeffEquiv E GE (rationalExtend F E G g)) =
      Lie.affineMap G (Algebra.ofId F E) (AffineWeil.sectionsCoeffEquiv F G g) := by
    have he (q : Lie.AffinePoints GE E) :
        Lie.affineBaseChangeEquiv F E G E q = (affinePointsBaseChangeMulEquiv F E E G).symm q := by
      apply Over.OverMorphism.ext
      rw [Lie.affineBaseChangeEquiv_left, affinePointsBaseChangeMulEquiv_symm_left]
    rw [rationalExtend_eq_baseChangeSectionHom, AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom,
      he, MulEquiv.symm_apply_apply]
    rfl
  change (Lie.kernelBaseChangeLinearEquiv F E G E).symm
      (lieKernelMapLinear G (Algebra.ofId F E)
        (adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x)) =
    adjoint GE E (AffineWeil.sectionsCoeffEquiv E GE (rationalExtend F E G g))
      ((Lie.kernelBaseChangeLinearEquiv F E G E).symm
        (lieKernelMapLinear G (Algebra.ofId F E) x))
  apply (Lie.kernelBaseChangeLinearEquiv F E G E).injective
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
    LinearEquiv.apply_symm_apply, adjoint_naturality, e]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

theorem integer_intersection (he : Continuous (algebraMap F E)) (x : F) :
    algebraMap F E x ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ x ∈ Set.range (algebraMap ↥𝒪[F] F) := by
  have hx : algebraMap F E x ∈ 𝒪[E] ↔ x ∈ 𝒪[F] :=
    LocalField.mem_integers_map_iff_of_continuous (algebraMap F E) he x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨x, hx.mp (hy ▸ y.property)⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, hx.mpr y.property⟩, rfl⟩

variable [Algebra ↥𝒪[F] ↥𝒪[E]] [Algebra ↥𝒪[F] E]
    [IsScalarTower ↥𝒪[F] ↥𝒪[E] E] [IsScalarTower ↥𝒪[F] F E]

private local instance affineSource : IsAffine (GE).X.left := isAffine_of_isAffineHom (GE).X.hom
private local instance finiteType [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType (GE).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F E)))

/-- An integral diagonalizer upstairs suffices to bound compact subgroups downstairs. -/
theorem compact_le_of_toral [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (he : Continuous (algebraMap F E)) (M : IntegralModel ↥𝒪[F] F G) (x : Space G)
    {T : CommGroupScheme (Spec (CommRingCat.of E))} {j : T.toGrp ⟶ GE}
    {N : IntegralModel ↥𝒪[E] E T.toGrp} (hn : RelativeTorus.IsTorus N.group)
    (φ : N.Hom (M.baseChange ↥𝒪[E] E) j) {k : rationalPoints GE}
    (hk : k ∈ (M.baseChange ↥𝒪[E] E).integralPoints)
    (hz : SplitToralTarget j (k • extend E x))
    (J : Subgroup (rationalPoints G)) (hc : IsCompact (J : Set (rationalPoints G)))
    (hs : J ≤ stabilizer (rationalPoints G) x) : J ≤ M.integralPoints := by
  let f := (MulAut.conj k).toMonoidHom.comp (rationalExtend F E G)
  have hf : Continuous f :=
    (continuous_const.mul (continuous_rationalExtend F E G he)).mul continuous_const
  have hJ : J.map f ≤ stabilizer (rationalPoints GE) (k • extend E x) := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_stabilizer_iff.mpr
    change (k * rationalExtend F E G a * k⁻¹) • (k • extend E x) = _
    rw [mul_smul, inv_smul_smul, mul_smul, ← extend_action, mem_stabilizer_iff.mp (hs ha)]
  have hb := hz.compact_le_integral hn φ (J.map f) (hc.image hf) hJ
  intro a ha
  apply (M.mem_integralPoints_rationalExtend_iff ↥𝒪[E] E (integer_intersection he) a).mp
  have h := hb (show f a ∈ J.map f from ⟨a, ha, rfl⟩)
  change k * rationalExtend F E G a * k⁻¹ ∈ (M.baseChange ↥𝒪[E] E).integralPoints at h
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
    (M.baseChange ↥𝒪[E] E).integralPoints.mul_mem
      ((M.baseChange ↥𝒪[E] E).integralPoints.inv_mem hk)
      ((M.baseChange ↥𝒪[E] E).integralPoints.mul_mem h hk)

end RationalLie

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
    {E : Type u} [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [ValuativeExtension F E]
    [Algebra ↥𝒪[F] ↥𝒪[E]] [Algebra ↥𝒪[F] E]
    [IsScalarTower ↥𝒪[F] ↥𝒪[E] E] [IsScalarTower ↥𝒪[F] F E]
local notation "ME" => baseChanged F E C.M

private local instance affine : IsAffineHom (ME).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F E)))

variable {x : Space C.M} (hx : x ∈ RationalLie.lattice A.levi)
    (hu : FML.ord F (lieDiscriminant F x) = 0)
    (g : rationalPoints (baseChanged F E C.M))
    (hs : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj C.P.torus.toGrp))
    (hz : (Lie.elementCentralizer (baseChanged F E C.M)
      (g • RationalLie.extend E x).toMul).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F E)).map C.P.inclusion))

include hx hu hs hz in
/-- The improved diagonalizer lies in the integral points of the Levi model itself. -/
theorem improve_levi :
    ∃ k : rationalPoints ME, k ∈ (A.levi.baseChange ↥𝒪[E] E).integralPoints ∧
      k • RationalLie.extend E x = g • RationalLie.extend E x := by
  obtain ⟨k, hk, he⟩ := A.improve ((A.mem_lattice_iff x).mp hx) hu g hs hz
  refine ⟨k, ?_, he⟩
  rw [(A.inclusion.baseChangeCoefficients ↥𝒪[E] E).integralPoints_eq_comap
    (A.inclusion.isClosedImmersion_baseChangeCoefficients ↥𝒪[E] E A.closed)]
  exact hk

include hx hu hs hz in
/-- Compact subgroups of the stabilizer of an integral diagonalizable vector
with unit discriminant already lie in the integral Levi. -/
theorem compact_le (he : Continuous (algebraMap F E)) :
    IntegralCompactSubgroups A.levi x := by
  intro J hc hfix
  let : Smooth C.M.X.hom := C.redM.smooth
  have h₀ := (maximalTorusBaseChange F (SeparableClosure F) C.M _ C.P.inclusion
    C.P.isTorus_torus C.P.isClosedSubgroup_inclusion).mpr C.P.isMaximalTorus
  have hmax := (maximalTorusBaseChange F E C.M _ C.P.inclusion h₀.1 h₀.2.1).mp h₀
  obtain ⟨k, hk, heq⟩ := A.improve_levi hx hu g hs hz
  refine compact_le_of_toral he A.levi x (T := (CommGroupScheme.baseChange
    (algebraBaseMap F E)).obj C.P.torus) (A.relative.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[E]))
    (A.map.baseChangeCoefficients ↥𝒪[E] E) hk ?_ J hc hfix
  rw [heq]
  exact ⟨hs, hmax, hz⟩

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
