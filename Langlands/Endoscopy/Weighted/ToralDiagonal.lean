import Langlands.Endoscopy.Weighted.CommutingJet
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof
import Langlands.Endoscopy.Weighted.LocalStabilizerChartProof
import Langlands.Endoscopy.Weighted.ScalarRepresentatives

/-! # Diagonalization of rational representatives in a local Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard CommutingPerturbation
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}

local notation "K" => SeparableClosure F

namespace LocalLevi

/-- Conjugation by the specified geometric Levi point puts the rational
Lie vector in the pinned torus with the specified character values. -/
def Diagonalizes (C : LocalLevi π ρ S) (x : RationalLie.Space C.M) (X : ToralPoint D K)
    (m : Points K C.M) : Prop :=
  ∃ ξ : lieKernel C.P.toSplitPinning.torus.toGrp K, Ngo.IsToralTangent ξ (C.L.coordinates X) ∧
    adjoint C.M K m (extend K C.M x).val = Lie.targetMapLinear C.P.inclusion K
      (Lie.kernelBaseChangeLinearEquiv F K C.P.torus.toGrp K (Additive.ofMul ξ))

variable {x : RationalLie.Space C.M} {X : ToralPoint D (SeparableClosure F)}
  {m : Points (SeparableClosure F) C.M}

/-- The diagonalizer determines the identification of the rational
centralizer torus with the pinned torus over the separable closure. -/
theorem Diagonalizes.chart (h : C.Diagonalizes x X m) (hreg : ToralRegular X) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ C.M),
      IsMaximalTorus j ∧ (Lie.elementCentralizer C.M x.toMul).IsRepresentedBy j ∧
      ∃ d : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅ C.P.toSplitPinning.torus,
        ConjugatesTori K j C.P.inclusion m d ∧
        ToralChart S ρ π.proj X (C.L.weight.trans (chartPullback d)) := by
  obtain ⟨ξ, ht, he⟩ := h
  have hf := full_of_pinning C.P (weylUnitCentralizer _ _) C.weylM ξ _
    ht (C.L.unit_discriminant hreg)
  rw [← he] at hf
  obtain ⟨⟨T, j, hm, hj⟩, hc⟩ := toralConjugation C.M C.P.torus C.P.inclusion
    x m C.P.isMaximalTorus hf
  obtain ⟨d, hd, -⟩ := hc T j hj
  refine ⟨T, j, hm, hj, d, hd, ?_⟩
  have hp : PinnedChart S ρ π.proj C.P C.L.weight := by
    refine ⟨fun i => ⟨_, (C.L.index i).property, fun a => ?_⟩, C.levi.action⟩
    exact (DFunLike.congr_fun (C.L.reflection i).symm (C.L.weight a)).trans
      (C.L.conjugate_apply _ _)
  refine conjugateToralChart S ρ π.proj C.P C.L.weight hp T j hj.1
    (sectionOver K m) d hd x.toMul ξ ?_ X ?_
  · rw [← kernelBaseChangeEquiv_symm_adjoint_extend C.M m x, he]
    apply (Lie.kernelBaseChangeEquiv F K C.M K).injective
    rw [MulEquiv.apply_symm_apply]
    exact Lie.kernelBaseChangeEquiv_target C.P.inclusion ξ
  · intro χ
    rw [← C.L.coordinates_apply X χ]
    exact ht _

/-- Regularity in the ambient root datum gives the full torus
centralizer for the image of the Levi vector. -/
theorem Diagonalizes.ambient (h : C.Diagonalizes x X m) (hreg : ToralRegular X) :
    ToralCentralizer C.G (Lie.targetMapLinear C.i F x).toMul := by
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
  exact (toralConjugation C.G C.Q.torus C.Q.inclusion _ mi C.Q.isMaximalTorus hf).1

end LocalLevi

namespace LocalLieFamily

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
  (b : RegularParameter π ρ S) (a : LeviClasses (U.y b))

theorem diagonalizes {X : ToralPoint D K} (hx : toralOrbit S X = b.val) :
    ∃ m, C.Diagonalizes (U.leviPoint b a) X m := by
  obtain ⟨z, hz, -, _, -, -, -, -, g, hg, -⟩ := U.represents b X hx
  let t := (U.orbit b).A.repr a
  refine ⟨g * t.val⁻¹, z.ξ, hz ▸ z.tangent, ?_⟩
  refine Eq.trans ?_ hg
  change (g * t.val⁻¹) • (extend K C.M (endpoint K C.M (U.y b) t)).val =
    g • (extend K C.M (U.y b)).val
  rw [extend_endpoint, mul_smul, inv_smul_smul]

theorem toralCentralizer :
    ToralCentralizer C.G (Lie.targetMapLinear C.i F (U.leviPoint b a)).toMul := by
  obtain ⟨_, hx, hreg⟩ := b.property.1
  obtain ⟨_, hm⟩ := U.diagonalizes b a hx
  exact LocalLevi.Diagonalizes.ambient hm hreg

theorem uniform_lattice_pow {ϖ : F} (hϖ : ϖ <ᵥ 1) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ (L : Type u) [Field L] [Algebra F L] [ValuativeRel L] [ValuativeExtension F L]
        [Algebra ↥𝒪[F] ↥𝒪[L]] [Algebra ↥𝒪[F] L]
        [IsScalarTower ↥𝒪[F] ↥𝒪[L] L] [IsScalarTower ↥𝒪[F] F L],
        LocalModel.StableLatticeAt C.B ((U.family.data b).point a) L (ϖ ^ n) := by
  have := C.redG.connectedSpace
  exact LocalModel.uniform_lattice_pow C.B _ C.smooth (U.toralCentralizer b a) hϖ

end LocalLieFamily
end Langlands.Endoscopy.Weighted
