import Langlands.Stabilization.Geometric.Descent.StableCentrality
import Langlands.Stabilization.Geometric.Descent.StableCentralShift
import Langlands.Stabilization.Geometric.Descent.BoundedParts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-! # Bounded central representatives for stable descent -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A}

namespace StableBase

private theorem of_local_class (B : StableBase A e) (j : Q.Index) (x : (Q.component j).points)
    (hx : (Q.component j).Semisimple x) (hc : CentralSection x) (hb : BoundedOutside S x)
    (hl : (⟨Q.indices S j, ConjClasses.mk (Q.rationalAt S j x)⟩ : LocalComponentClasses Q S) =
      ⟨Q.indices S (q.index B.i), ConjClasses.mk B.x⟩) : Nonempty B.CentralOrigin := by
  have hj := Q.oneToOne S T.arch (show Q.indices S j = Q.indices S (q.index B.i) from
    congrArg Sigma.fst hl)
  subst j
  have hm : ConjClasses.mk (Q.rationalAt S (q.index B.i) x) = ConjClasses.mk B.x :=
    eq_of_heq (Sigma.mk.inj hl).2
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hm)
  exact ⟨⟨x, hc, hb, hx, fun v => stableConjugate_of_isConj _
    (isConj_iff.mpr ⟨g v, congrFun hg v⟩)⟩⟩

/-- A bounded rational origin at a class of the block suffices. The rational
 localization already determines the component and all the stable conjugacies. -/
theorem origin_of_bounded (B : StableBase A e) (hb : BoundedGlobalPart χ S e.1)
    (hl : RealizesCentralParts q χ S) (hc : CentralΔE q A e) : Nonempty B.CentralOrigin := by
  obtain ⟨c, hcp, he⟩ := B.block
  obtain ⟨O⟩ := hl e.1 hb c hcp ((centralPart_iff hcp).mp ((central_extended_iff_part e).mp hc))
  have hy : (⟨G.indices S B.i, B.y.val⟩ : G.Points S) ∈ c.val := by
    rw [he]
    exact ⟨1, 1, by simp⟩
  let x := rationalPoints.map (q.map O.i) (O.centre.onPoints O.i O.z.val)
  apply of_local_class B (q.index O.i) x (O.semisimple.map (q.map O.i))
    ((q.toCentralExtension.componentQuotient O.i).central_map O.central)
  · apply (Q.boundedOutside_iff (q.index O.i)).mp
    exact GlobalKGroup.BoundedOutside.map (q.map O.i)
      (O.centre.boundedOutside_onPoints O.z.property O.i)
  · exact O.localizes.trans ((projectClass_eq q c _ hy).symm.trans
      (congrArg (fun p : Q.Points S => (⟨p.1, ConjClasses.mk p.2⟩ : LocalComponentClasses Q S))
        B.projects))

namespace CentralOrigin

variable (Z : B.CentralOrigin) (Y : StableSum W C B)

include Z in
/-- The covering descendant is isomorphic to the ambient group by the actual
 projection of the pullback. Thus its absolute Tamagawa factor cancels. -/
theorem absolute_weight (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) :
    (Y.term d hd).weight Y.choice = 1 := by
  let r := (Q.component (q.index B.i)).reductive
  have hx : CentralSection (Y.rep d).image := by rw [Z.image Y d]; exact Z.central
  have : IsIso (neutralι r (Y.rep d).image) := by rw [← hx.neutralEquiv_hom]; infer_instance
  have : IsIso (descendantι r (Y.rep d).image (q.map B.i)) := by
    change IsIso (pullback.fst (q.map B.i) (neutralι r (Y.rep d).image))
    infer_instance
  let u := asIso (descendantι r (Y.rep d).image (q.map B.i))
  have ht := tamagawaFactor_iso (IsConnectedReductive.of_iso u (G.component B.i).reductive)
    (G.component B.i).reductive (Y.term d hd).choice Y.choice u
  change (Y.rep d).indicator * (tamagawaFactor Y.choice : ℂ) *
    (tamagawaFactor (Y.term d hd).choice : ℂ)⁻¹ = 1
  rw [Z.indicator Y d, one_mul, ht, mul_inv_cancel₀ (tamagawaFactor_ne_zero _)]

include Z in
theorem absolute_iff (R : QuotientChoices Q) : Y.Formula ↔ Y.QuotientFormula R := by
  have he : Y.summand = Y.quotientSummand R := by
    funext d
    have hd : (Y.rep d).indicator ≠ 0 := by rw [Z.indicator Y d]; exact one_ne_zero
    rw [StableSum.summand, StableSum.quotientSummand, dite_eq_left hd, dite_eq_left hd,
      Z.absolute_weight Y d hd, Z.indicator Y d, Z.ratio Y R d, mul_one]
  rw [StableSum.Formula, StableSum.value, he]
  rfl

end CentralOrigin
end StableBase

namespace StableSum

variable (Y : StableSum W C B)

include Y in
theorem central_origin (htr : ∀ V ∈ W.cases, ∀ a, PreservesBoundedParts (V.C.proper.aux a))
    (hl : RealizesCentralParts q χ S) (hc : CentralΔE q A e) (he : e ∈ C.Δell) :
    Nonempty B.CentralOrigin :=
  B.origin_of_bounded ((boundedParts W htr _ Y.ambient).1 e he.1) hl hc

/-- Uniform bounded support and a translation presentation on each
 contributing branch. There is no choice of a distinguished branch here. -/
structure CentralData where
  bounded : ∀ V ∈ W.cases, ∀ a, PreservesBoundedParts (V.C.proper.aux a)
  realizes : RealizesCentralParts q χ S
  transfers : CentralTransfers M
  forms : transfers.InvariantForms W.b
  compare : ∀ d hd, (Y.term d hd).CentralPresentation transfers
  invariant : ∀ d hd, let P := compare d hd
    ∀ f ∈ (Y.term d hd).slice.U.adm, (P.transport.left W.b).invariantForm .elliptic f =
      (P.transport.right W.b).invariantForm .elliptic (P.transport.basis.test f)

variable {Y} (D : Y.CentralData)

include D in
theorem CentralData.formula (R : QuotientChoices Q) (ha : A.admissibleΔE e)
    (hc : CentralΔE q A e) (he : e ∈ C.Δell) : Y.Formula := by
  obtain ⟨Z⟩ := Y.central_origin D.bounded D.realizes hc he
  have hd : (Y.rep Z.fibre).indicator ≠ 0 := by rw [Z.indicator Y]; exact one_ne_zero
  exact (Z.absolute_iff Y R).mpr (Y.quotientFormula_central R Z.fibre hd
    (D.compare Z.fibre hd) D.forms ha (D.invariant Z.fibre hd))

end StableSum
end Langlands.Stabilization.Geometric.Descent
