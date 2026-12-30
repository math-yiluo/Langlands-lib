import Langlands.Stabilization.Geometric.Descent.DescendantLevelsLocal
import Langlands.Stabilization.Geometric.Descent.DescendantChangeField
import Langlands.Stabilization.Geometric.Descent.IntegralTameTransport
import Langlands.Stabilization.Geometric.WeylBaseChange
import Langlands.GroupScheme.IntegralModel.CoefficientPoints

/-! # Hyperspecial descendant levels and integral conjugators at a single place -/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ValuativeRel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000
universe u

namespace Langlands.Stabilization.Geometric.Descent
open GroupScheme GaloisPointComparison

section Coordinates
variable {k L : Type u} [Field k] [Field L] [Algebra k L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {D G Q : GroupScheme (Spec (CommRingCat.of k))}

private theorem integral_lift (M : LocalFieldIntegralModel L (baseChanged k L G)) (q : G ⟶ Q)
    (x : rationalPoints Q) (g : G.affinePoints (CommAlgCat.of k L))
    (hg : G.affinePointsTarget q (CommAlgCat.of k L) g *
        GaloisPoint.extend k L Q (rationalCoeffEquiv k Q x) *
        (G.affinePointsTarget q (CommAlgCat.of k L) g)⁻¹ ∈
      (M.coefficientIntegralPoints k L).map (G.affinePointsTarget q (CommAlgCat.of k L))) :
    let q' := (GroupScheme.baseChange (baseMap k L)).map q
    let a := (baseChangeCoeffEquiv k L G).symm g
    ∃ γ₀ ∈ M.integralPoints, rationalPoints.map q' γ₀ =
      rationalPoints.map q' a * rationalExtend k L Q x * (rationalPoints.map q' a)⁻¹ := by
  intro q' a
  obtain ⟨c, hc, hceq⟩ := Subgroup.mem_map.mp hg
  refine ⟨(baseChangeCoeffEquiv k L G).symm c,
    (IntegralModel.mem_coefficientIntegralPoints_iff k L M c).mp hc, ?_⟩
  apply (baseChangeCoeffEquiv k L Q).injective
  have hmap (z : rationalPoints (baseChanged k L G)) :
      baseChangeCoeffEquiv k L Q (rationalPoints.map q' z) =
        G.affinePointsTarget q (CommAlgCat.of k L) (baseChangeCoeffEquiv k L G z) :=
    baseChangeCoeffEquiv_map k L q z
  rw [map_mul, map_mul, map_inv, hmap, hmap, show baseChangeCoeffEquiv k L G a = g from
    MulEquiv.apply_symm_apply _ _, MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_rationalExtend, hceq]

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
private theorem conjugate_inclusion (j : D ⟶ G) (g : G.affinePoints (CommAlgCat.of k L))
    (d : rationalPoints (baseChanged k L D)) :
    let a := (baseChangeCoeffEquiv k L G).symm g
    let j' := (GroupScheme.baseChange (baseMap k L)).map j ≫ ((baseChanged k L G).innerIso a).hom
    baseChangeCoeffEquiv k L G (rationalPoints.map j' d) =
      g * D.affinePointsTarget j (CommAlgCat.of k L) (baseChangeCoeffEquiv k L D d) * g⁻¹ := by
  intro a j'
  let j₀ := (GroupScheme.baseChange (baseMap k L)).map j
  have he : rationalPoints.map j' d = rationalPoints.map ((baseChanged k L G).innerIso a).hom
      (rationalPoints.map j₀ d) := by
    unfold j' j₀
    rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
      Grp.comp_hom_hom, Category.assoc]
  rw [he, rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    map_mul, map_mul, map_inv, show baseChangeCoeffEquiv k L G a = g from MulEquiv.apply_symm_apply _ _]
  exact congrArg (fun z => g * z * g⁻¹) (baseChangeCoeffEquiv_map k L j d)

end Coordinates

set_option maxHeartbeats 1600000 in
/-- Hyperspeciality and the single integral double coset at one place. -/
theorem localDescendantLevels : LocalDescendantLevelsStatement.{u} := by
  intro k _ _ L _ _ _ _ _ Z G Q i q h M hM x hx hu g hg
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let G' := baseChanged k L G
  let Q' := baseChanged k L Q
  let q' := (GroupScheme.baseChange (baseMap k L)).map q
  let h' := h.extendField L
  let H := descendant h.target x q
  let j := descendantι h.target x q
  let a := (baseChangeCoeffEquiv k L G).symm g
  let j' := (GroupScheme.baseChange (baseMap k L)).map j ≫ (G'.innerIso a).hom
  let y := rationalExtend k L Q x
  obtain ⟨γ₀, hγ₀, he⟩ := integral_lift M q x g hg
  change rationalPoints.map q' γ₀ = rationalPoints.map q' a * y * (rationalPoints.map q' a)⁻¹ at he
  have hss : SemisimplePoint.IsSemisimple (rationalPoints.map q' γ₀) := by
    rw [he]
    exact SemisimplePoint.conj (semisimple_rationalExtend L h.target x hx) _
  have hd : ValuativeRel.valuation L (weylDiscriminant h'.target (rationalPoints.map q' γ₀)) = 1 := by
    have hl := weylDiscriminant_localize h.target h'.target (Iso.refl Q') x
    rw [show rationalPoints.map (Iso.refl Q').hom (rationalExtend k L Q x) = y by
      rw [rationalPoints.map_apply]; exact Category.comp_id _] at hl
    have hw : weylDiscriminant h'.target (rationalPoints.map q' γ₀) = weylDiscriminant h'.target y := by
      rw [he, weylDiscriminant, weylPolynomial_conj]
      rfl
    rwa [hw, hl]
  have hj : IsClosedSubgroup j' :=
    ((descendantι_closed h.target x q).baseChange (baseMap k L)).comp_iso (G'.innerIso a)
  have hr : SubgroupFunctor.range j' =
      SubgroupFunctor.range (descendantι h'.target (rationalPoints.map q' γ₀) q') := by
    rw [he]
    exact descendant_extend_conj L h.target h'.target x q a
  obtain ⟨⟨N, hN, hNK⟩, hcoset⟩ := integral_descendant_transport h' M hM hγ₀ hss hd j' hj hr
  have hmap (d : rationalPoints (baseChanged k L H)) :
      baseChangeCoeffEquiv k L G (rationalPoints.map j' d) =
        g * H.affinePointsTarget j (CommAlgCat.of k L) (baseChangeCoeffEquiv k L H d) * g⁻¹ :=
    conjugate_inclusion j g d
  refine ⟨⟨N, hN, ?_⟩, ?_⟩
  · ext d
    rw [IntegralModel.mem_coefficientIntegralPoints_iff]
    change (baseChangeCoeffEquiv k L H).symm d ∈ N.integralPoints ↔ _
    rw [hNK, Subgroup.mem_comap, Subgroup.mem_comap,
      IntegralModel.mem_coefficientIntegralPoints_iff]
    change rationalPoints.map j' ((baseChangeCoeffEquiv k L H).symm d) ∈ M.integralPoints ↔
      (baseChangeCoeffEquiv k L G).symm (g * H.affinePointsTarget j (CommAlgCat.of k L) d * g⁻¹) ∈
        M.integralPoints
    have hd' := hmap ((baseChangeCoeffEquiv k L H).symm d)
    rw [MulEquiv.apply_symm_apply] at hd'
    rw [← hd', MulEquiv.symm_apply_apply]
  · intro g' hg'
    obtain ⟨γ₀', hγ₀', he'⟩ := integral_lift M q x g' hg'
    let a' := (baseChangeCoeffEquiv k L G).symm g'
    have hmem : rationalPoints.map q' ((a * a'⁻¹)⁻¹ * γ₀ * (a * a'⁻¹)) ∈
        M.integralPoints.map (rationalPoints.map q') := by
      refine ⟨γ₀', hγ₀', ?_⟩
      change rationalPoints.map q' γ₀' = rationalPoints.map q' _
      change rationalPoints.map q' γ₀' = rationalPoints.map q' a' * y * (rationalPoints.map q' a')⁻¹ at he'
      rw [he', map_mul, map_mul, map_inv, map_mul, map_inv, he]
      group
    obtain ⟨d, c, hc, hfac⟩ := hcoset _ hmem
    have hfac' := congrArg (baseChangeCoeffEquiv k L G) hfac
    rw [map_mul, map_mul, map_inv, hmap, show baseChangeCoeffEquiv k L G a = g from
      MulEquiv.apply_symm_apply _ _, show baseChangeCoeffEquiv k L G a' = g' from
      MulEquiv.apply_symm_apply _ _] at hfac'
    refine ⟨baseChangeCoeffEquiv k L G c⁻¹, ?_, baseChangeCoeffEquiv k L H d⁻¹, ?_⟩
    · rw [IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]
      exact M.integralPoints.inv_mem hc
    · rw [map_inv, map_inv, map_inv]
      have hfinal := congrArg (fun z => z⁻¹ * g) hfac'
      group at hfinal
      simpa only [zpow_neg_one] using hfinal

end Langlands.Stabilization.Geometric.Descent
