import Langlands.Global.EisensteinConstantTerm.RationalRadicalUnfolding
import Langlands.Covering.CentralCoverConstantTermBruhat
import Langlands.Covering.CentralCoverUnipotentProductExtension
import Langlands.Global.EisensteinConstantTerm.UnfoldingReduction
import Langlands.Global.EisensteinConstantTerm.UnfoldingStructureProof
import Langlands.GroupScheme.UnipotentClosedSubgroupProof

/-! # The geometric-lemma integrals on a finite central covering

Lifts agree on the intersections used to extend the integrand measurably from
products of unipotent groups. The geometric-lemma calculation on the base then
identifies the covering stabilizer integral with the iterated integral. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

section Compatibility

variable {F : Type u} [Field F] [NumberField F]
  {G U V : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}
  (hπ : IsFiniteCentralCovering π) [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
  (i : U ⟶ G) (hU : IsUnipotent U)

include hπ hU

/-- A lift of a subgroup restricts to the given lift of a contained unipotent image. -/
theorem unipotentLift_eq_of_le
    {N : Subgroup (AdelicGroupPoints F G)}
    (h : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i) ≤ N)
    {jU : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i) →* E} {jN : N →* E}
    (hjU : ∀ a, π (jU a) = a.val) (hjN : ∀ a, π (jN a) = a.val) :
    jU = jN.comp (Subgroup.inclusion h) := by
  have : Finite π.ker := hπ.finite_ker.to_subtype
  refine hπ.eq_of_comp_eq_of_power_surjective
    (pow_surjective_adelicImage_of_isUnipotent i hU inferInstance _ Nat.card_pos) ?_
  apply MonoidHom.ext
  intro a
  exact (hjU a).trans (hjN (Subgroup.inclusion h a)).symm

variable (j : V ⟶ G)
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

/-- Lifts of two closed subgroups are compatible where conjugation sends a point of the
unipotent source to a point of the target. -/
theorem unipotentLift_conj_eq_on_intersection
    (hj : IsClosedSubgroup j)
    {g : E} (hg : π g = innerAdelicPoint F G w)
    {jU : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i) →* E}
    {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}
    (hjU : ∀ a, π (jU a) = a.val) (hjV : ∀ a, π (jV a) = a.val)
    (a : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i))
    (b : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j))
    (hab : innerAdelicPoint F G w * a.val * (innerAdelicPoint F G w)⁻¹ = b.val) :
    g * jU a * g⁻¹ = jV b := by
  let j' := j ≫ (G.innerIso w).inv
  let W := subgroupIntersection i j'
  let k := subgroupIntersectionHom i j'
  let kU := subgroupIntersectionFst i j'
  have hj' : IsClosedSubgroup j' := hj.comp_iso (G.innerIso w).symm
  have hWU : IsClosedSubgroup kU := isClosedSubgroup_subgroupIntersectionFst i hj'
  let : IsClosedImmersion kU.hom.hom.left := hWU
  let : IsAffine W.X.left := isAffine_of_isAffineHom kU.hom.hom.left
  have hftW : LocallyOfFiniteType W.X.hom := by
    rw [← Over.w kU.hom.hom]
    infer_instance
  have : IsAffineHom U.X.hom := isAffineHom_of_isAffine _
  have hW : IsUnipotent W := unipotentClosedSubgroup F U W kU hWU hU
  let C := (AdelicGroupPoints.map F W G k).toMonoidHom.range
  let L := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i)
  let N := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
  let N' := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j')
  have hC : C = L ⊓ N' := by
    change AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range k) = _
    rw [range_subgroupIntersectionHom]
    rfl
  have hCL : C ≤ L := hC.symm ▸ inf_le_left
  let incl := Subgroup.inclusion hCL
  have hconj (z : C) : (MulAut.conj (π g)).toMonoidHom z.val ∈ N := by
    have hz : z.val ∈ N' := (hC.le z.property).2
    rw [hg]
    exact (mem_adelicPoints_range_comp_innerIso_inv F j w z.val).mp hz
  have ha : a.val ∈ C := by
    apply hC.ge
    refine ⟨a.property, (mem_adelicPoints_range_comp_innerIso_inv F j w a.val).mpr ?_⟩
    rw [hab]
    exact b.property
  let aC : C := ⟨a.val, ha⟩
  have hL : incl aC = a := Subtype.ext rfl
  have hN : (⟨(MulAut.conj (π g)).toMonoidHom aC.val, hconj aC⟩ : N) = b := by
    apply Subtype.ext
    change π g * a.val * (π g)⁻¹ = b.val
    rwa [hg]
  have heq := coverUnipotentConjugation F G W k hW hftW E π hπ N (jU.comp incl) jV
    (fun z => hjU (incl z)) hjV g hconj aC
  change g * jU (incl aC) * g⁻¹ = jV ⟨_, hconj aC⟩ at heq
  rw [hL, hN] at heq
  exact heq

end Compatibility

/-- Under the finiteness hypothesis the integral over `(V(F) ∩ wP(F)w⁻¹) \ V(𝔸)`
equals the integral of the lifted `U'`-constant term over
`(V'(F) ∩ wU'(𝔸)w⁻¹) \ V'(𝔸)`, where the constant-term integrand is integrable. -/
def CoverGeometricUnfoldingStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P U Q V P' U' Q' V' : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine V.X.left] [IsAffine P'.X.left]
    [IsAffine U'.X.left] [IsAffine V'.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
    (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (f : P' ⟶ P) (iU' : U' ⟶ P') (g' : Q' ⟶ Q) (iV' : V' ⟶ Q')
    [IsClosedImmersion (f ≫ p).hom.hom.left] [IsClosedImmersion (iU' ≫ f ≫ p).hom.hom.left]
    [IsClosedImmersion (iV' ≫ g' ≫ q).hom.hom.left],
    LeviSubgroup.IsGeometricUnipotentRadical iU → LeviSubgroup.IsGeometricUnipotentRadical iV →
    LeviSubgroup.IsGeometricUnipotentRadical iU' → LeviSubgroup.IsGeometricUnipotentRadical iV' →
    UnfoldingSubgroupStructure F p iU q iV w f iU' g' iV' →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    let Ua' := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU' ≫ f ≫ p))
    let Va' := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV' ≫ g' ≫ q))
    ∀ (jU : Ua →* E) (jV : Va →* E) (jU' : Ua' →* E) (jV' : Va' →* E),
      IsUnipotentLift π σ Ua jU → IsUnipotentLift π σ Va jV →
      IsUnipotentLift π σ Ua' jU' → IsUnipotentLift π σ Va' jV' →
    ∀ (Φ : E → ℂ), Continuous Φ →
      (∀ a : Ua, ∀ e : E, Φ (jU a * e) = Φ e) →
      (∀ a : Ua', ∀ ha : a.val ∈ rationalSubgroup F G, ∀ e : E, Φ (σ ⟨a.val, ha⟩ * e) = Φ e) →
    ∀ e : E,
      (∫⁻ x, ‖coverStabilizerIntegrand p (iV ≫ q) σ jV w Φ e x‖ₑ
        ∂stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G w)) < ∞ →
    let integrand := fun x : LeftCosetSpace
        (intertwiningRationalSubgroup F (f ≫ p) iU' (iV' ≫ g' ≫ q) (innerAdelicPoint F G w)) =>
      coverSubgroupConstantTerm (iU' ≫ f ≫ p) jU' Φ
        ((σ (rationalInnerPoint F G w))⁻¹ * jV' (Quotient.out x) * e)
    let measure := intertwiningMeasure F (f ≫ p) iU' (iV' ≫ g' ≫ q) (innerAdelicPoint F G w)
    Integrable integrand measure ∧
      ∫ x, integrand x ∂measure = ∫ x, coverStabilizerIntegrand p (iV ≫ q) σ jV w Φ e x
        ∂stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G w)

theorem coverGeometricUnfolding : CoverGeometricUnfoldingStatement.{u, v} := by
  intro F _ _ G P U Q V P' U' Q' V' _ _ _ _ _ _ _ _ p _ iU q iV _ w f iU' g' iV' _ _ _
    hU hV hU' hV' hS E _ _ _ π σ hπ hσ Ua Va Ua' Va' jU jV jU' jV' hjU hjV hjU' hjV'
    Φ hΦ hΦU hΦR e hfin integrand measure
  obtain ⟨_, _, _, _, hUle, _⟩ := hS.2.1
  obtain ⟨_, _, _, _, hVle, _⟩ := hS.2.2
  let inclU := Subgroup.inclusion hUle
  let inclV := Subgroup.inclusion hVle
  have : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
  have : IsAffine U.X.left := isAffine_of_isAffineHom iU.hom.hom.left
  have : LocallyOfFiniteType U.X.hom := by let := hU.1.smooth; infer_instance
  have : LocallyOfFiniteType V.X.hom := by let := hV.1.smooth; infer_instance
  have : LocallyOfFiniteType U'.X.hom := by let := hU'.1.smooth; infer_instance
  have hu (a : Ua) : jU a = jU' (inclU a) :=
    DFunLike.congr_fun (unipotentLift_eq_of_le hπ (iU ≫ p) hU.1.isUnipotent hUle hjU.lift hjU'.lift) a
  have hv (a : Va) : jV a = jV' (inclV a) :=
    DFunLike.congr_fun (unipotentLift_eq_of_le hπ (iV ≫ q) hV.1.isUnipotent hVle hjV.lift hjV'.lift) a
  have uclosed : IsClosed (Ua' : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iU' ≫ f ≫ p)
  have vclosed : IsClosed (Va' : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iV' ≫ g' ≫ q)
  have : LocallyCompactSpace Ua' := uclosed.locallyCompactSpace
  have : LocallyCompactSpace Va' := vclosed.locallyCompactSpace
  let t := innerAdelicPoint F G w
  let liftT := σ (rationalInnerPoint F G w)
  have hcompat (a : Ua') (n : Va') (ha : a.val * t⁻¹ = t⁻¹ * n.val) :
      jU' a * liftT⁻¹ = liftT⁻¹ * jV' n := by
    have hb : t * a.val * t⁻¹ = n.val := by rw [mul_assoc, ha, mul_inv_cancel_left]
    have heq := unipotentLift_conj_eq_on_intersection hπ (iU' ≫ f ≫ p) hU'.1.isUnipotent
      (iV' ≫ g' ≫ q) w
      (inferInstance : IsClosedImmersion (iV' ≫ g' ≫ q).hom.hom.left)
      (hσ (rationalInnerPoint F G w)) hjU'.lift hjV'.lift a n hb
    calc
      _ = liftT⁻¹ * (liftT * jU' a * liftT⁻¹) := by group
      _ = _ := by rw [show liftT * jU' a * liftT⁻¹ = jV' n from heq]
  obtain ⟨ψ, hm, hvalue, hinv⟩ :=
    unipotentProductExtension (AdelicGroupPoints F G) E Ua' Va' t⁻¹ liftT⁻¹ jU' jV'
      hjU'.continuous hjV'.continuous hcompat Φ hΦ e
  have hψU (a : AdelicGroupPoints F G) (ha : a ∈ Ua) (z : AdelicGroupPoints F G) :
      ψ (a * z) = ψ z :=
    hinv (inclU ⟨a, ha⟩) (by rw [← hu]; exact hΦU ⟨a, ha⟩) z
  have hψR (a : AdelicGroupPoints F G) (ha : a ∈ Ua') (haR : a ∈ rationalSubgroup F G)
      (z : AdelicGroupPoints F G) : ψ (a * z) = ψ z :=
    hinv ⟨a, ha⟩ (by rw [hjU'.rational _ haR]; exact hΦR ⟨a, ha⟩ haR) z
  have hleft (n : Va) : ψ (t⁻¹ * n.val * 1) = Φ (liftT⁻¹ * jV n * e) := by
    have hn : (inclV n).val = n.val := rfl
    simpa only [Subgroup.coe_one, one_mul, map_one, mul_one, hn, ← hv] using hvalue 1 (inclV n)
  have hright (n : Va') :
      subgroupConstantTerm F (iU' ≫ f ≫ p) ψ (t⁻¹ * n.val * 1) =
        coverSubgroupConstantTerm (iU' ≫ f ≫ p) jU' Φ (liftT⁻¹ * jV' n * e) := by
    unfold subgroupConstantTerm coverSubgroupConstantTerm
    congr 1
    funext x
    simpa only [mul_assoc, mul_one] using hvalue (Quotient.out x) n
  have hfin' : (∫⁻ x, ‖ψ (t⁻¹ * (Quotient.out x : Va).val * 1)‖ₑ
      ∂stabilizerMeasure F p (iV ≫ q) t) < ∞ := by
    simp only [hleft]
    exact hfin
  obtain ⟨hint, heq⟩ :=
    geometricLemmaUnfolding_of_structure_of_rational_radical_invariant F
      p iU q iV w f iU' g' iV' hU hV hU' hV' hS ψ hm hψU hψR 1 hfin'
  change Integrable (fun x => subgroupConstantTerm F (iU' ≫ f ≫ p) ψ
    (t⁻¹ * (Quotient.out x : Va').val * 1)) measure at hint
  change ∫ x, subgroupConstantTerm F (iU' ≫ f ≫ p) ψ (t⁻¹ * (Quotient.out x : Va').val * 1)
      ∂measure = ∫ x, ψ (t⁻¹ * (Quotient.out x : Va).val * 1)
      ∂stabilizerMeasure F p (iV ≫ q) t at heq
  refine ⟨by simpa only [hright] using hint, ?_⟩
  simpa only [hright, hleft, integrand, coverStabilizerIntegrand, liftT, t] using heq

end Langlands.Covering.CentralCover
