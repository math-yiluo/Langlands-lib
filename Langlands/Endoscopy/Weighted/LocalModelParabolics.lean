import Langlands.Endoscopy.Weighted.LocalVerticesProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.FiniteFieldMaximalTorusTransporterReduction
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.IntegralModel.TorusCocharacterProof

/-! # All rational parabolic charts from one integral torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}

/-- An integral model of a maximal torus of the Levi inside the ambient model
supplies the Iwasawa covering for every rational parabolic with this Levi. -/
theorem LocalParabolics.nonempty_of_integralTorus
    (hG : IsConnectedReductive G)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj B.group))
    (hi : ∃ P : GroupScheme (Spec (CommRingCat.of F)), ∃ (p : P ⟶ G) (l : M ⟶ P),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = i)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {m : T.toGrp ⟶ M} (hm : IsMaximalTorus m)
    {U : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (j : U.toGrp ⟶ B.group)
    (hU : RelativeTorus.IsTorus U.toGrp)
    (t : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj U ≅ T)
    (ht : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ B.genericIso.hom =
      CommGroupScheme.groupHom t.hom ≫ m ≫ i) : Nonempty (LocalParabolics B i) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  suffices hcov : ∀ (P : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (l : M ⟶ P),
      IsParabolicSubgroup p → IsRationalLeviSubgroup l → l ≫ p = i →
      Set.range (rationalPoints.map p) * (B.integralPoints : Set (rationalPoints G)) = Set.univ from
    (localVertices.{u,0} G M B i hG hi hcov).1
  intro P p l hp hl hli
  let : Smooth M.X.hom := hl.isConnectedReductive.smooth
  let : IsAffineHom M.X.hom := hl.isConnectedReductive.isAffineHom
  let : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  let : Mono p.hom.hom := Over.mono_of_mono_left _
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G hG P p hp.isClosedSubgroup).mp hp
  obtain ⟨ψ, hψ, hP⟩ := hl.exists_centralCocharacter_of_dynamicParabolic hG χ ⟨inferInstance, hχ⟩
  obtain ⟨tau, htau⟩ := hψ.exists_factor_of_isMaximalTorus isSplitTorus_gm.isTorus hm
  let : Smooth U.toGrp.X.hom := hU.smooth
  let N : IntegralModel ↥𝒪[F] F T.toGrp :=
    { group := U.toGrp
      affine := hU.isAffineHom
      genericIso :=
        { hom := CommGroupScheme.groupHom t.hom
          inv := CommGroupScheme.groupHom t.inv
          hom_inv_id := congrArg Additive.toMul t.hom_inv_id
          inv_hom_id := congrArg Additive.toMul t.inv_hom_id } }
  obtain ⟨ν, hν⟩ := IntegralModel.torusModelCocharacter F T.toGrp N hU tau
  have hνj : Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) (ν ≫ j) ≫
      B.genericIso.hom = ψ ≫ l ≫ p := by
    rw [Dynamic.baseChangeCocharacter_comp, Category.assoc, ht, ← Category.assoc,
      hν, ← Category.assoc, htau, hli]
  rw [← hνj] at hP
  have hpres := (hP.comp_iso B.genericIso.symm).2.trans
    (Dynamic.parabolic_eq_comap_of_iso _ B.genericIso).symm
  exact (LocalParabolic.ofCocharacter B hG hs p l hp hl hli (ν ≫ j) hpres).covering

end Langlands.Endoscopy.Weighted
