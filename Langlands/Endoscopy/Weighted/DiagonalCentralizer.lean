import Langlands.Endoscopy.Weighted.ToralDiagonal
import Langlands.Endoscopy.Weighted.SplitToralTransport
import Langlands.Endoscopy.Weighted.BinaryCorootDiagonal
import Langlands.Endoscopy.Weighted.WeightTwoDescent
import Langlands.Endoscopy.Weighted.GeometricClassDescent
import Langlands.GroupScheme.Lie.SurjectiveDifferentialLifting
import Langlands.GroupScheme.Lie.AdRangeBaseChange
import Langlands.GroupScheme.Lie.ElementCentralizerTorus
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # The full centralizer of a diagonalized vector at an intermediate field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open GroupScheme.GaloisPointComparison CommutingPerturbation
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F E K : Type u} [Field F] [Field E] [Field K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

namespace CommutingPerturbation.ToralCentralizer

theorem smul {x : RationalLie.Space G} (h : ToralCentralizer G x.toMul)
    (g : rationalPoints G) : ToralCentralizer G (g • x).toMul := by
  obtain ⟨T, i, hi, hr⟩ := h
  let e := G.innerIso g
  refine ⟨T, i ≫ e.hom, hi.comp_iso e, ?_⟩
  rw [GradedNilpotent.smul_eq_targetMapLinear_innerIso]
  have he : Lie.targetMap e.symm.hom F (Lie.targetMap e.hom F x.toMul) = x.toMul :=
    congrArg Additive.toMul (Lie.targetMapLinear_hom_inv e F x)
  have hz := Lie.elementCentralizer_comap_iso e.symm (Lie.targetMap e.hom F x.toMul)
  rw [he] at hz
  exact hz ▸ hr.comp_iso e

open GroupScheme.Lie in
/-- Tangency after extending coefficients suffices for a maximal torus to
represent a centralizer already known to be toral. -/
theorem represented_of_extended_tangent [Algebra F K] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    {j : T.toGrp ⟶ G} (hj : IsMaximalTorus j) {x : RationalLie.Space G}
    (h : ToralCentralizer G x.toMul)
    (hx : (extend K G x).val ∈ LinearMap.range (targetMapLinear j K)) :
    (elementCentralizer G x.toMul).IsRepresentedBy j := by
  have hm : x ∈ LinearMap.range (targetMapLinear j F) := by
    apply AdBaseChange.mem_range_of_one_tmul_mem_range_baseChange K
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, rfl⟩ := (kernelScalarExtension T.toGrp K).surjective y
    refine ⟨z, (kernelScalarExtension G K).injective ?_⟩
    rw [← targetMapLinear_kernelScalarExtension, hy, kernelScalarExtension_tmul, one_smul]
    rfl
  obtain ⟨y, hy⟩ := hm
  have ht : SubgroupFunctor.range j ≤ elementCentralizer G x.toMul :=
    range_le_elementCentralizer_of_tangent j ⟨y.toMul, congrArg Additive.toMul hy⟩
  obtain ⟨U, i, hi, hr⟩ := h
  let f := hr.factorHom j ht
  have hf : f ≫ i = j := hr.factorHom_comp j ht
  have : IsIso f := hj.2.2 U i f hi.1 hi.2.1 hf
  refine ⟨hj.2.1.mono_overHom, ?_⟩
  rw [← hf, ← hr.2]
  exact SubgroupFunctor.range_iso_comp (asIso f) i

end CommutingPerturbation.ToralCentralizer

namespace GeometricLie
variable [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
local notation "GE" => baseChanged F E G

/-- Read a point over an intermediate extension as a coefficient point
of the original group over the upper field. -/
def towerPoint (K : Type u) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    (G : GroupScheme (Spec (CommRingCat.of F))) : rationalPoints (baseChanged F E G) →* Points K G :=
  (Lie.affineMap G (IsScalarTower.toAlgHom F E K)).comp (overField E G).toMonoidHom

private local instance affine {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffineHom (baseChanged F E H).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd H.X.hom (baseMap F E)))
private local instance finiteType {H : GroupScheme (Spec (CommRingCat.of F))} [LocallyOfFiniteType H.X.hom] :
    LocallyOfFiniteType (baseChanged F E H).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd H.X.hom (baseMap F E)))

omit [LocallyOfFiniteType G.X.hom] in
theorem towerPoint_smul (g : rationalPoints GE) (x : RationalLie.Space G) :
    Lie.kernelBaseChangeLinearEquiv F E G K
      (extend K GE (g • RationalLie.extend E x)).val =
      towerPoint K G g • (extend K G x).val := by
  have hx : Lie.kernelBaseChangeLinearEquiv F E G E (RationalLie.extend E x) =
      (extend E G x).val := congrArg Additive.ofMul ((Lie.kernelBaseChangeEquiv F E G E).apply_symm_apply _)
  change Lie.kernelBaseChangeLinearEquiv F E G K (lieKernelMapLinear GE (Algebra.ofId E K)
      (adjoint GE E (AffineWeil.sectionsCoeffEquiv E GE g) (RationalLie.extend E x))) = _
  rw [Lie.kernelBaseChangeLinearEquiv_naturality, Lie.kernelBaseChangeLinearEquiv_adjoint, hx,
    adjoint_naturality, extend_tower]
  rfl

end GeometricLie

namespace LocalLevi
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} [Algebra F E] [Algebra E (SeparableClosure F)]
    [IsScalarTower F E (SeparableClosure F)]
local notation "Ω" => SeparableClosure F
local notation "B" => GroupScheme.baseChange (algebraBaseMap F E)
local notation "ME" => baseChanged F E C.M

attribute [local instance] GeometricLie.affine GeometricLie.finiteType

/-- A geometric diagonalization defined at the intermediate field has
the full pinned torus as its scheme centralizer at that field. -/
theorem Diagonalizes.centralizer {x : RationalLie.Space C.M} {Z : ToralPoint D Ω}
    {g : rationalPoints ME} (h : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hr : ToralRegular Z) :
    (Lie.elementCentralizer ME (g • RationalLie.extend E x).toMul).IsRepresentedBy
      ((B).map C.P.inclusion) := by
  have : Smooth C.M.X.hom := C.redM.smooth
  have : LocallyOfFiniteType C.P.torus.toGrp.X.hom := C.P.locallyOfFiniteType_torus
  have h₀ := (maximalTorusBaseChange F Ω C.M _ C.P.inclusion
    C.P.isTorus_torus C.P.isClosedSubgroup_inclusion).mpr C.P.isMaximalTorus
  have hj := (maximalTorusBaseChange F E C.M _ C.P.inclusion h₀.1 h₀.2.1).mp h₀
  obtain ⟨T, i, hi, hrep, -⟩ := h.chart hr
  have hx : ToralCentralizer C.M x.toMul := ⟨T, i, hi, hrep⟩
  have hx' : ToralCentralizer ME (RationalLie.extend E x).toMul := hx.baseChange E
  have : LocallyOfFiniteType ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj
      C.P.torus).toGrp.X.hom := GeometricLie.finiteType (H := C.P.torus.toGrp) (E := E)
  apply ToralCentralizer.represented_of_extended_tangent (K := Ω) hj (hx'.smul g)
  obtain ⟨ξ, -, he⟩ := h
  let y := Lie.kernelBaseChangeLinearEquiv F Ω C.P.torus.toGrp Ω (Additive.ofMul ξ)
  refine ⟨(Lie.kernelBaseChangeLinearEquiv F E C.P.torus.toGrp Ω).symm y, ?_⟩
  apply (Lie.kernelBaseChangeLinearEquiv F E C.M Ω).injective
  refine (Lie.kernelBaseChangeLinearEquiv_target F E Ω C.P.inclusion
    ((Lie.kernelBaseChangeLinearEquiv F E C.P.torus.toGrp Ω).symm y)).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact he.symm.trans (towerPoint_smul (K := Ω) g x).symm

end LocalLevi
end Langlands.Endoscopy.Weighted
