import Langlands.CategoryTheory.Renard.ProgeneratorChange
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFrameRealization
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalOrderLocalization

/-! # The actual integer-order action on a realized frame lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Tate (toRational)
open Langlands.Renard.ProgeneratorTransport (endRingEquivOfIso)
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (M : η.LatticeRealization)

local notation "Away" => (fun m : ℕ => Nat.Coprime m p)
local notation "T" => Over.mk a.hom
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))

/-- The prime-local order action transported to the realizing abelian scheme. -/
def transportedAction : Dat.order →ₐ[PrimeLocalIntegers p] EndP p M.abelian where
  __ := (endRingEquivOfIso M.iso.symm).toRingHom.comp X.action.toRingHom
  commutes' r := by
    apply End.ext
    change (M.iso.symm.conj (X.action (algebraMap (PrimeLocalIntegers p) Dat.order r))).asHom = _
    rw [AlgHom.commutes, Iso.conj_apply_asHom, endP_algebraMap, endP_algebraMap]
    have hscalar (B : AbelianScheme S) :
        (r ⊗ₜ[ℤ] 𝟙 B : HomP p B B) = r • idP p B := by
      change _ = (r * 1) ⊗ₜ[ℤ] 𝟙 B
      rw [mul_one]
    change compP p _ _ _ M.iso.hom
      (compP p _ _ _ (r ⊗ₜ[ℤ] 𝟙 X.abelian) M.iso.inv) = r ⊗ₜ[ℤ] 𝟙 M.abelian
    rw [← compP_assoc, hscalar, hscalar, map_smul, compP_idP, map_smul, LinearMap.smul_apply]
    change r • (M.iso.hom ≫ M.iso.inv) = r • (𝟙 _)
    rw [Iso.hom_inv_id]

/-- The prime-to-`p` isomorphism intertwines the transported and original actions. -/
theorem transportedAction_intertwines (b : Dat.order) :
    compP p _ _ _ (M.transportedAction b).asHom M.iso.hom =
      compP p _ _ _ M.iso.hom (X.action b).asHom := by
  change (M.iso.symm.conj (X.action b)).asHom ≫ M.iso.hom = M.iso.hom ≫ (X.action b).asHom
  simp only [Iso.conj_apply_asHom, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem transportedAction_preserves_integralTate (b : Dat.integerOrder)
    (x : Tate.AwayAt M.abelian a.hom p) :
    ∃ y : Tate.AwayAt M.abelian a.hom p,
      Tate.rationalHomMap T Away
        (homPToHom0 p _ _ (M.transportedAction (Dat.integerOrderInclusion b)).asHom)
        (toRational M.abelian.toGrp T Away x) = toRational M.abelian.toGrp T Away y := by
  let e := Tate.rationalIso T Away (Functor.mapIso rat M.iso)
  let v := e (toRational M.abelian.toGrp T Away x)
  let w := Tate.rationalHomMap T Away
    (homPToHom0 p _ _ (X.action (Dat.integerOrderInclusion b)).asHom) v
  have hv := (M.mem_iff v).mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (M.mem_iff w).mp (η.action_mem_lattice b hv)
  refine ⟨y, e.injective ?_⟩
  have hc := congrArg (fun f : HomP p M.abelian X.abelian =>
    Tate.rationalHomMap T Away (homPToHom0 p _ _ f)
      (toRational M.abelian.toGrp T Away x)) (M.transportedAction_intertwines
        (Dat.integerOrderInclusion b))
  have hmap {B₁ B₂ B₃ : AbelianScheme S} (f : HomP p B₁ B₂) (g : HomP p B₂ B₃) :
      Tate.rationalHomMap T Away (homPToHom0 p _ _ (compP p _ _ _ f g)) =
        (Tate.rationalHomMap T Away (homPToHom0 p _ _ g)).comp
          (Tate.rationalHomMap T Away (homPToHom0 p _ _ f)) := by
    rw [homPToHom0_compP]
    exact Tate.rationalHomMap_comp T Away _ _
  simp only [hmap, LinearMap.comp_apply] at hc
  exact hc.trans hy.symm

variable [IsLocallyNoetherian S] [ConnectedSpace S]

private theorem exists_integerOrder_endomorphism (b : Dat.integerOrder) :
    ∃ g : CategoryTheory.End M.abelian, endToEndP p M.abelian g =
      M.transportedAction (Dat.integerOrderInclusion b) := by
  obtain ⟨g, hg⟩ := Tate.exists_homToHomP_eq_of_away_image torsionFiniteEtale
    (awayIndex_isUnit s) a.hom (M.transportedAction (Dat.integerOrderInclusion b)).asHom
    (M.transportedAction_preserves_integralTate b)
  exact ⟨End.of g, End.ext hg⟩

/-- Reflection from the integral Tate image gives an actual action of the integer order. -/
def integerOrderAction : Dat.integerOrder →+* CategoryTheory.End M.abelian := by
  let g (b : Dat.integerOrder) := (M.exists_integerOrder_endomorphism b).choose
  have hg (b : Dat.integerOrder) :
      endToEndP p M.abelian (g b) = M.transportedAction (Dat.integerOrderInclusion b) :=
    (M.exists_integerOrder_endomorphism b).choose_spec
  have hinj := Tate.endToEndP_injective (p := p) M.abelian
  exact
    { toFun := g
      map_one' := hinj (by simp only [hg, map_one])
      map_zero' := hinj (by simp only [hg, map_zero])
      map_add' := fun b c => hinj (by
        rw [RingHom.map_add (endToEndP p M.abelian), hg, hg, hg,
          RingHom.map_add Dat.integerOrderInclusion]
        exact RingHom.map_add M.transportedAction.toRingHom _ _)
      map_mul' := fun b c => hinj (by
        rw [RingHom.map_mul (endToEndP p M.abelian), hg, hg, hg,
          RingHom.map_mul Dat.integerOrderInclusion]
        exact RingHom.map_mul M.transportedAction.toRingHom _ _) }

/-- Localizing the actual action recovers the entire transported prime-local action. -/
theorem localizedIntegerOrderAction_eq_transportedAction :
    Dat.localizedIntegerOrderAction M.abelian M.integerOrderAction = M.transportedAction := by
  apply AlgHom.toLinearMap_injective
  apply Dat.integerOrderLinearMap_ext
  intro b
  change Dat.localizedIntegerOrderAction M.abelian M.integerOrderAction
    (Dat.integerOrderInclusion b) = M.transportedAction (Dat.integerOrderInclusion b)
  rw [Dat.localizedIntegerOrderAction_apply_inclusion]
  exact (M.exists_integerOrder_endomorphism b).choose_spec

#print axioms transportedAction_intertwines
#print axioms transportedAction_preserves_integralTate
#print axioms exists_integerOrder_endomorphism
#print axioms localizedIntegerOrderAction_eq_transportedAction

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization
