import Langlands.Endoscopy.Weighted.ScalarTangent
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.RepresentedSubgroupTransport
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Matching rational base points and their centralizers over an extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite RationalLie
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  {N : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom N.X.hom]

local notation "ME" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) M
private local instance : IsAffineHom (ME).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F E))
  infer_instance

variable (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj M ≅ N)

/-- Adjust a comparison of groups by an inner automorphism at the target. -/
def conjugated (n : rationalPoints N) : ME ≅ N := i ≪≫ N.innerIso n

theorem scalarLie_conjugated (n : rationalPoints N) (x : Space M) :
    scalarLie (conjugated i n) x = n • scalarLie i x := by
  have h : N.constantPoint n ((algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E E))) =
      AffineWeil.sectionsCoeffEquiv E N n := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left]
    simp [GroupScheme.constantPoint]
    exact Category.id_comp _
  change Lie.targetMapLinear (i.hom ≫ (N.innerIso n).hom) E
    (Additive.ofMul (Lie.kernelFieldExtension (K := E) M x.toMul)) = _
  rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.targetMapLinear_innerIso, h]
  rfl

/-- After aligning one base point by `n`, a match by `m` at another point
is expressed by the relative conjugator `m * n⁻¹`. -/
theorem scalarLie_relative (m n : rationalPoints N) (x : Space M) :
    (m * n⁻¹) • scalarLie (conjugated i n) x = m • scalarLie i x := by
  rw [scalarLie_conjugated, mul_smul, inv_smul_smul]

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of E))}
  [LocallyOfFiniteType M.X.hom] [IsAffineHom T.toGrp.X.hom]
  {x : Space M} {y : Space N}
  (r : T.toGrp ⟶ M) (hr : (Lie.elementCentralizer M x.toMul).IsRepresentedBy r)
  (s : U.toGrp ⟶ N) (hs : (Lie.elementCentralizer N y.toMul).IsRepresentedBy s)
  (hy : scalarLie i x = y)

omit [LocallyOfFiniteType M.X.hom] in
private theorem scalarLie_comap (hy : scalarLie i x = y) :
    (Lie.elementCentralizer N y.toMul).comap i.hom =
      Lie.elementCentralizer ME (Lie.kernelFieldExtension (K := E) M x.toMul) := by
  rw [← hy]
  exact Lie.elementCentralizer_comap_iso i (Lie.kernelFieldExtension (K := E) M x.toMul)

/-- The induced comparison of commutative centralizers at matching base points. -/
def scalarCentralizer : (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T ≅ U :=
  CommGroupScheme.isoOfGroupIso
    ((Lie.elementCentralizer_isRepresentedBy_baseChange (K := E) x.toMul r hr).isoOfComap
      hs i (scalarLie_comap i hy))

theorem scalarCentralizer_hom_comp :
    CommGroupScheme.groupHom (scalarCentralizer i r hr s hs hy).hom ≫ s =
      (GroupScheme.baseChange (algebraBaseMap F E)).map r ≫ i.hom :=
  (Lie.elementCentralizer_isRepresentedBy_baseChange (K := E) x.toMul r hr).isoOfComap_hom_comp
    hs i (scalarLie_comap i hy)

end Langlands.Endoscopy.Weighted.GeometricLie
