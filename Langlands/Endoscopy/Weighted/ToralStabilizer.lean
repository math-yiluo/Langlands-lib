import Langlands.Endoscopy.Weighted.ToralChartVector
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # Centralizers under simultaneous diagonalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard StableOrbit MulAction
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace GeometricLie
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] {x y : RationalLie.Space M}

/-- If the same geometric conjugator brings both centralizers to a fixed
torus, the rational subgroup functors coincide. -/
theorem FullToralCentralizer.eq_of_common {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ M} {m : Points K M}
    (hx : FullToralCentralizer K j (adjoint M K m (extend K M x).val).toMul)
    (hy : FullToralCentralizer K j (adjoint M K m (extend K M y).val).toMul) :
    Lie.elementCentralizer M x.toMul = Lie.elementCentralizer M y.toMul := by
  obtain ⟨_, _, hi, -⟩ := Lie.elementCentralizer_isClosedRepresentable M x.toMul
  obtain ⟨_, _, hj, -⟩ := Lie.elementCentralizer_isClosedRepresentable M y.toMul
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
  apply SubgroupFunctor.eq_of_isRepresentedBy_baseChange_eq (algebraBaseMap F K) hi hj
  let e := ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).innerIso (sectionOver K m)
  have h := congrArg (SubgroupFunctor.comap e.hom) (hx.2.symm.trans hy.2)
  unfold e at h
  rw [kernelBaseChangeEquiv_symm_adjoint_extend, kernelBaseChangeEquiv_symm_adjoint_extend,
    Lie.elementCentralizer_comap_iso, Lie.elementCentralizer_comap_iso,
    Lie.elementCentralizer_fieldBaseChange, Lie.elementCentralizer_fieldBaseChange] at h
  exact h

omit [LocallyOfFiniteType M.X.hom] in
theorem isotropy_eq_of_centralizer_eq (K : Type u) [Field K] [Algebra F K]
    (h : Lie.elementCentralizer M x.toMul = Lie.elementCentralizer M y.toMul) :
    isotropy (Points K M) (extend K M x) = isotropy (Points K M) (extend K M y) := by
  apply Subgroup.ext
  intro g
  refine (Lie.mem_elementCentralizer_adjoint_iff (A := K) M x.toMul g).symm.trans ?_
  rw [h]
  exact Lie.mem_elementCentralizer_adjoint_iff M y.toMul g

end GeometricLie

namespace LocalLevi
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}
local notation "K" => SeparableClosure F

/-- Two rational Levi vectors with the specified regular coordinates and
one common geometric diagonalizer. -/
def JointDiagonalization (C : LocalLevi π ρ S) (X Y : ToralPoint D K)
    (x y : RationalLie.Space C.M) : Prop :=
  ToralRegular X ∧ ToralRegular Y ∧ ∃ m, C.Diagonalizes x X m ∧ C.Diagonalizes y Y m

variable {x y : RationalLie.Space C.M} {X Y : ToralPoint D (SeparableClosure F)}
    {m : Points (SeparableClosure F) C.M}

theorem Diagonalizes.full (h : C.Diagonalizes x X m) (hreg : ToralRegular X) :
    FullToralCentralizer K C.P.inclusion (adjoint C.M K m (extend K C.M x).val).toMul := by
  obtain ⟨ξ, ht, he⟩ := h
  rw [he]
  exact full_of_pinning C.P (weylUnitCentralizer _ _) C.weylM ξ _ ht (C.L.unit_discriminant hreg)

theorem Diagonalizes.ambient_full (h : C.Diagonalizes x X m) (hreg : ToralRegular X) :
    FullToralCentralizer K C.Q.inclusion (adjoint C.G K (m ≫ C.i.hom.hom)
      (extend K C.G (Lie.targetMapLinear C.i F x)).val).toMul := by
  obtain ⟨ξ, ht, he⟩ := h
  let mi : Points K C.G := m ≫ C.i.hom.hom
  let vP := Lie.targetMapLinear C.P.inclusion K
    (Lie.kernelBaseChangeLinearEquiv F K C.P.torus.toGrp K (Additive.ofMul ξ))
  have hm : adjoint C.G K mi (extend K C.G (Lie.targetMapLinear C.i F x)).val =
      Lie.targetMapLinear C.i K vP := by
    change adjoint C.G K (m ≫ C.i.hom.hom)
      (C.G.lieKernelMapLinear (Algebra.ofId F K) (Lie.targetMapLinear C.i F x)) = _
    rw [lieKernelMapLinear_targetMapLinear, ← lieKernelHomLinear_adjoint]
    exact congrArg (Lie.targetMapLinear C.i K) he
  have := C.isAffineHom_ambientTorus
  let CB := CommGroupScheme.baseChange (algebraBaseMap F K)
  let ξQ : lieKernel C.Q.toSplitPinning.torus.toGrp K :=
    Lie.targetMap (CommGroupScheme.groupHom (CB.map C.torus.hom)) K ξ
  have hw : Lie.targetMapLinear C.i K vP = Lie.targetMapLinear C.Q.inclusion K
      (Lie.kernelBaseChangeLinearEquiv F K C.Q.torus.toGrp K (Additive.ofMul ξQ)) := by
    change (Lie.targetMapLinear C.i K ∘ₗ Lie.targetMapLinear C.P.inclusion K) _ = _
    rw [← Lie.targetMapLinear_comp, C.commutes, Lie.targetMapLinear_comp]
    change Lie.targetMapLinear C.Q.inclusion K (Additive.ofMul
      (Lie.targetMap (CommGroupScheme.groupHom C.torus.hom) K
        (Lie.kernelBaseChangeEquiv F K C.P.torus.toGrp K ξ))) = _
    rw [← Lie.kernelBaseChangeEquiv_target]
    rfl
  have htQ : Ngo.IsToralTangent ξQ (C.A.coordinates X) := by
    intro ψ
    obtain ⟨χ, rfl⟩ := C.A.weight.surjective ψ
    rw [C.A.coordinates_apply]
    change X χ = (Lie.characterValue (C.A.weight χ)
      (ξ.val ≫ (CommGroupScheme.groupHom (CB.map C.torus.hom)).hom.hom) : DualNumber K).snd
    rw [← Lie.characterValue_comp, C.lattice χ, ← ht, C.L.coordinates_apply]
  have hf := full_of_pinning C.Q (weylUnitCentralizer _ _) C.weylG ξQ _
    htQ (C.A.unit_discriminant hreg)
  rw [← hw, ← hm] at hf
  exact hf

namespace JointDiagonalization

theorem centralizer_eq (h : C.JointDiagonalization X Y x y) :
    Lie.elementCentralizer C.M x.toMul = Lie.elementCentralizer C.M y.toMul := by
  obtain ⟨hr, hs, _, hx, hy⟩ := h
  exact (hx.full hr).eq_of_common (hy.full hs)

theorem ambientCentralizer_eq (h : C.JointDiagonalization X Y x y) :
    Lie.elementCentralizer C.G (Lie.targetMapLinear C.i F x).toMul =
      Lie.elementCentralizer C.G (Lie.targetMapLinear C.i F y).toMul := by
  obtain ⟨hr, hs, _, hx, hy⟩ := h
  exact (hx.ambient_full hr).eq_of_common (hy.ambient_full hs)

theorem isotropy_eq (h : C.JointDiagonalization X Y x y) :
    isotropy (Points K C.M) (extend K C.M x) = isotropy (Points K C.M) (extend K C.M y) :=
  isotropy_eq_of_centralizer_eq K h.centralizer_eq

theorem stabilizer_eq (h : C.JointDiagonalization X Y x y) :
    stabilizer (rationalPoints C.G) (Lie.targetMapLinear C.i F x) =
      stabilizer (rationalPoints C.G) (Lie.targetMapLinear C.i F y) := by
  rw [RationalLie.stabilizer_eq_elementCentralizer, RationalLie.stabilizer_eq_elementCentralizer,
    h.ambientCentralizer_eq]

end JointDiagonalization
end LocalLevi
end Langlands.Endoscopy.Weighted
