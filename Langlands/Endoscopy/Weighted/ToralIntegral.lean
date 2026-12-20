import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.RegularParameter
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.Ngo.ToralTangent
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Toral integrality and support of the Lie unit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open scoped ValuativeRel CategoryTheory.MonObj

universe u v

/-- All geometric character differentials are integral on a toral representative
of an element in the model Lie lattice. -/
def ToralIntegralStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (B : IntegralModel ↥𝒪[F] F G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
    (j : T.toGrp ⟶ G),
    let K := SeparableClosure F
    let TK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T
    IsSplitTorus TK.toGrp →
    IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map j) →
    ∀ x : RationalLie.Space G, x ∈ RationalLie.lattice B →
    ∀ (ξ : lieKernel TK.toGrp K) (g : GeometricLie.Points K G),
      adjoint G K g (GeometricLie.extend K G x).val = Lie.targetMapLinear j K
        (Lie.kernelBaseChangeLinearEquiv F K T.toGrp K (Additive.ofMul ξ)) →
      ∀ χ : characterLattice TK, 0 ≤ LocalField.algebraicExtensionAddValuation F K
        (Lie.characterValue χ ξ.val : DualNumber K).snd

namespace GeometricLie

open RationalLie StableOrbit Nonstandard

variable {F : Type u} [Field F]
  {M G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom M.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom]

/-- Transport a geometric conjugator in the Levi to one in the ambient group
after changing the rational class and applying any rational conjugation. -/
theorem conjugate_point (K : Type u) [Field K] [Algebra F K] [IsGalois F K]
    (i : M ⟶ G) (y : Space M) (A : LieClassPoints (Points K M) (extend K M y))
    (c : RationalClasses (Points K M) (extend K M y)) (g : rationalPoints G)
    (m : Points K M) :
    ∃ h : Points K G, adjoint G K h (extend K G (g • point K M i y A c)).val =
      Lie.targetMapLinear i K (adjoint M K m (extend K M y).val) := by
  let a : Points K G := Lie.affineMap G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G g)
  let d : Points K M := (A.repr c).val
  let r : Points K G := (m * d⁻¹) ≫ i.hom.hom
  have he : (extend K G (g • point K M i y A c)).val =
      a • Lie.targetMapLinear i K (d • (extend K M y).val) := by
    rw [point_eq]
    change lieKernelMapLinear G (Algebra.ofId F K)
      (adjoint G F (AffineWeil.sectionsCoeffEquiv F G g)
        (Lie.targetMapLinear i F (endpoint K M y (A.repr c)))) = _
    rw [adjoint_naturality, lieKernelMapLinear_targetMapLinear]
    exact congrArg (fun z => a • Lie.targetMapLinear i K z) (extend_endpoint K M y (A.repr c))
  refine ⟨r * a⁻¹, ?_⟩
  change (r * a⁻¹) • (extend K G (g • point K M i y A c)).val = _
  rw [he, mul_smul, inv_smul_smul]
  change adjoint G K ((m * d⁻¹) ≫ i.hom.hom) _ = _
  rw [← lieKernelHomLinear_adjoint]
  change Lie.targetMapLinear i K ((m * d⁻¹) • (d • (extend K M y).val)) = _
  rw [mul_smul, inv_smul_smul]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum} {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I}

local notation "K" => SeparableClosure F

/-- One integral conjugate of one rational class suffices for integrality
of the regular parameter attached to the whole stable class. -/
theorem integral_of_point_mem (H : ToralIntegralStatement.{u})
    (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
    (j : T.toGrp ⟶ M)
    (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (hj : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map (j ≫ i)))
    (y : Space M) (A : LieClassPoints (Points K M) (extend K M y))
    (b : RegularParameter π ρ S) (X : ToralPoint D K) (hx : toralOrbit S X = b.val)
    (e : D.X ≃ₗ[ℤ] characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (ξ : lieKernel ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp K)
    (he : ∀ χ, X χ = (Lie.characterValue (e χ) ξ.val : DualNumber K).snd)
    (m : Points K M) (hm : adjoint M K m (extend K M y).val = Lie.targetMapLinear j K
        (Lie.kernelBaseChangeLinearEquiv F K T.toGrp K (Additive.ofMul ξ)))
    (c : RationalClasses (Points K M) (extend K M y)) (g : rationalPoints G)
    (hg : g • point K M i y A c ∈ lattice B) : b.Integral := by
  obtain ⟨h, hh⟩ := conjugate_point K i y A c g m
  rw [hm, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp] at hh
  refine (b.integral_iff hx).mpr fun χ => ?_
  rw [he]
  exact H F G B T (j ≫ i) ht hj _ hg ξ h hh (e χ)

end GeometricLie

end Langlands.Endoscopy.Weighted
