import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoublingDivisionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.RelativeRosatiLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalOrderLocalization

/-! # The Rosati locus of a localized integer-order action -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.PrimeLocalIntegers
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

variable {p : ℕ} [Fact p.Prime] {S : Scheme.{u}}

private theorem homToHomP_injective {B C : AbelianScheme S} :
    Function.Injective (homToHomP p (A := B) (B := C)) := by
  let M := (Ideal.span {(p : ℤ)}).primeCompl
  have clearDenominator (m : Module ℤ (PrimeLocalIntegers p)) :
      letI := m
      ∀ f g : B ⟶ C, (1 : PrimeLocalIntegers p) ⊗ₜ[ℤ] f = 1 ⊗ₜ[ℤ] g →
        ∃ d : M, d • f = d • g := by
    rw [Subsingleton.elim m (Algebra.toModule : Module ℤ (PrimeLocalIntegers p))]
    let : Module ℤ (PrimeLocalIntegers p) := Algebra.toModule
    let : Module ℤ (PrimeLocalIntegers p ⊗[ℤ] (B ⟶ C)) := TensorProduct.instModule
    intro f g h
    let : IsLocalizedModule M (TensorProduct.mk ℤ (PrimeLocalIntegers p) (B ⟶ C) 1) :=
      IsLocalization.tensorProduct_isLocalizedModule M (PrimeLocalIntegers p)
    exact (IsLocalizedModule.eq_iff_exists M
      (TensorProduct.mk ℤ (PrimeLocalIntegers p) (B ⟶ C) 1)).mp h
  intro f g h
  obtain ⟨d, hd⟩ := clearDenominator inferInstance f g h
  have hd0 : (d : ℤ) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)}) d.prop)
  have hzero : (d : ℤ) • (f - g) = 0 := by
    rw [smul_sub, show (d : ℤ) • f = (d : ℤ) • g from hd, sub_self]
  apply nsmul_hom_injective (Int.natAbs_pos.mpr hd0)
  simpa only [smul_sub, sub_eq_zero] using natAbs_nsmul_eq_zero.mpr hzero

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
    (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {B : AbelianScheme S} (P : Prerequisites.{u}) (W : DualWitness B)
    (lamB : B ⟶ W.dual P) (a : Dat.integerOrder →+* CategoryTheory.End B)

/-- Localized Rosati compatibility is equivalent to the actual equations on the integer order. -/
theorem rosatiCompatible_localizedIntegerOrderAction_iff :
    W.RosatiCompatible P p Dat.orderInvolution (homToHomP p lamB)
        (Dat.localizedIntegerOrderAction B a).toRingHom ↔
      ∀ x : Dat.integerOrder, (a (Dat.integerOrderInvolution x)).asHom ≫ lamB =
        lamB ≫ W.map P W (a x).asHom := by
  let i := Dat.localizedIntegerOrderAction B a
  let τ := (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
  let τp : Dat.order →ₗ[PrimeLocalIntegers p] Dat.order :=
    { toFun := Dat.orderInvolution
      map_add' := fun x y => Subtype.ext (τ.apply_add (x : A) (y : A))
      map_smul' := fun r x => Subtype.ext (by
        change τ ((r • x : Dat.order) : A) = ((r • Dat.orderInvolution x : Dat.order) : A)
        rw [Dat.coe_smul, Dat.coe_smul]
        exact τ.apply_smul (toRat p r) (x : A)) }
  let φ : Dat.order →ₗ[PrimeLocalIntegers p] HomP p B B :=
    CategoryTheory.End.linearEquiv.toLinearMap.comp i.toLinearMap
  let F : Dat.order →ₗ[PrimeLocalIntegers p] HomP p B (W.dual P) :=
    ((compP p B B (W.dual P)).flip (homToHomP p lamB)).comp (φ.comp τp)
  let G : Dat.order →ₗ[PrimeLocalIntegers p] HomP p B (W.dual P) :=
    ((compP p B (W.dual P) (W.dual P)) (homToHomP p lamB)).comp
      ((W.dualP P p W).comp φ)
  change (∀ b, F b = G b) ↔ _
  have hx (x : Dat.integerOrder) :
      F (Dat.integerOrderInclusion x) = G (Dat.integerOrderInclusion x) ↔
        (a (Dat.integerOrderInvolution x)).asHom ≫ lamB = lamB ≫ W.map P W (a x).asHom := by
    change compP p B B (W.dual P) (i (Dat.orderInvolution (Dat.integerOrderInclusion x))).asHom
      (homToHomP p lamB) = compP p B (W.dual P) (W.dual P) (homToHomP p lamB)
        (W.dualP P p W (i (Dat.integerOrderInclusion x)).asHom) ↔ _
    rw [← Dat.integerOrderInclusion_involution]
    simp only [i, localizedIntegerOrderAction_apply_inclusion, endToEndP_apply,
      DualWitness.dualP_homToHomP, compP_homToHomP]
    exact (homToHomP_injective (p := p)).eq_iff
  exact ⟨fun h x => (hx x).mp (h _), fun h b =>
    LinearMap.congr_fun (Dat.integerOrderLinearMap_ext fun x => (hx x).mpr (h x)) b⟩

/-- An actual equivariant isomorphism carrying the dual-valued map preserves Rosati
compatibility of the localized actions. -/
theorem rosatiCompatible_localizedIntegerOrderAction_iso
    {B' : AbelianScheme S} (W' : DualWitness B') (lamB' : B' ⟶ W'.dual P)
    (a' : Dat.integerOrder →+* CategoryTheory.End B') (c : B' ≅ B)
    (ha : ∀ x, (a' x).asHom ≫ c.hom = c.hom ≫ (a x).asHom)
    (hlam : lamB' = c.hom ≫ lamB ≫ W'.map P W c.hom) :
    W'.RosatiCompatible P p Dat.orderInvolution (homToHomP p lamB')
        (Dat.localizedIntegerOrderAction B' a').toRingHom ↔
      W.RosatiCompatible P p Dat.orderInvolution (homToHomP p lamB)
        (Dat.localizedIntegerOrderAction B a).toRingHom := by
  rw [Dat.rosatiCompatible_localizedIntegerOrderAction_iff P W' lamB' a',
    Dat.rosatiCompatible_localizedIntegerOrderAction_iff P W lamB a]
  apply forall_congr'
  intro x
  let d := W'.mapIso P W c
  have hd : W.map P W (a x).asHom ≫ d.hom = d.hom ≫ W'.map P W' (a' x).asHom := by
    have h := congrArg (W'.map P W) (ha x)
    change W'.map P W ((a' x).asHom ≫ c.hom) = W'.map P W (c.hom ≫ (a x).asHom) at h
    rw [DualWitness.map_comp P W' W' W, DualWitness.map_comp P W' W W] at h
    exact h.symm
  have hl : (a' (Dat.integerOrderInvolution x)).asHom ≫ lamB' =
      (c.hom ≫ ((a (Dat.integerOrderInvolution x)).asHom ≫ lamB)) ≫ d.hom := by
    rw [hlam]
    simpa only [d, DualWitness.mapIso, Category.assoc] using
      congrArg (fun f => f ≫ lamB ≫ d.hom) (ha (Dat.integerOrderInvolution x))
  have hr : lamB' ≫ W'.map P W' (a' x).asHom =
      (c.hom ≫ (lamB ≫ W.map P W (a x).asHom)) ≫ d.hom := by
    change lamB' ≫ W'.map P W' (a' x).asHom = _
    rw [hlam]
    simpa only [d, DualWitness.mapIso, Category.assoc] using
      congrArg (fun f => c.hom ≫ lamB ≫ f) hd.symm
  rw [hl, hr]
  exact (cancel_mono d.hom).trans (cancel_epi c.hom)

/-- The closed scheme imposing the actual Rosati equations for the integer order. -/
def primeLocalRosatiLocus : Over S :=
  relativeRosatiLocus P W lamB Dat.integerOrderBasis
    Dat.integerOrderInvolution.linear.toAddMonoidHom a

instance primeLocalRosatiLocus_isClosedImmersion :
    IsClosedImmersion (Dat.primeLocalRosatiLocus P W lamB a).hom := by
  unfold primeLocalRosatiLocus
  infer_instance

/-- The closed locus classifies the localized Rosati equation on every scheme over the base. -/
theorem primeLocalRosatiLocus_nonempty_iff (T : Over S) :
    Nonempty (T ⟶ Dat.primeLocalRosatiLocus P W lamB a) ↔
      (W.pullback P T.hom).RosatiCompatible P p Dat.orderInvolution
        (homToHomP p (W.pullbackMap P T.hom (W.pullback P T.hom) lamB))
        ((baseChangeEndP p T.hom B).comp (Dat.localizedIntegerOrderAction B a)).toRingHom := by
  rw [primeLocalRosatiLocus, relativeRosatiLocus_nonempty_iff,
    Dat.localizedIntegerOrderAction_baseChange]
  exact (Dat.rosatiCompatible_localizedIntegerOrderAction_iff P (W.pullback P T.hom)
    (W.pullbackMap P T.hom (W.pullback P T.hom) lamB) (baseChangeOrderAction T.hom B a)).symm

#print axioms homToHomP_injective
#print axioms rosatiCompatible_localizedIntegerOrderAction_iff
#print axioms rosatiCompatible_localizedIntegerOrderAction_iso
#print axioms primeLocalRosatiLocus_isClosedImmersion
#print axioms primeLocalRosatiLocus_nonempty_iff

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
