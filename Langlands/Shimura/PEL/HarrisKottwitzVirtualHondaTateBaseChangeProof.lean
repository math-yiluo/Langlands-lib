import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateBaseChange
import Langlands.AbelianScheme.IteratedRelativeFrobenius
import Langlands.AbelianScheme.BaseChangeSurjectiveRigidity

/-! # Closing relative Frobenius over a finite-field model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.GaloisRepresentation
open Langlands.GaloisRepresentation Langlands.Cohomology.EtaleSmoothProperInertia

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

private theorem realize {p : ℕ} [Fact p.Prime] {S : Scheme.{0}} (hS : (p : Γ(S, ⊤)) = 0)
    (r : ℕ) {k : Type} [Field k] [Finite k] (hp : ringChar k = p) (hk : Nat.card k = p ^ r)
    (b : S ⟶ Spec (.of k)) (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) :
    let φ := S.iterateFrobenius Fact.out hS r
    let B := (baseChange b).obj A
    ∃ t : (CoefficientExtension.of ((baseChange φ).obj B) : PrimeToPCategory p S) ≅
        CoefficientExtension.of B,
      endPToEnd0 p B (virtualFrobeniusP φ hS r rfl t) =
        rationalBaseChangeEnd b A (endPToEnd0 p A u * endToEnd0 A (fieldFrobenius A)) := by
  intro φ B
  have hn := iteratedBaseMap_eq_of_finiteField φ hS r rfl b 1 1 r hp hk rfl
  let i : (baseChange φ).obj B ≅ B := baseChangeIterateFixedIso φ b A 1 hn
  have hi : relativeFrobenius Fact.out hS r rfl B ≫ i.hom =
      (baseChange b).map (fieldFrobenius A).asHom := by
    have H := relativeFrobeniusIterate_comp_fixedIso φ hS r rfl b A 1 1 r hn hp hk rfl
    rw [pow_one] at H
    simp only [relativeFrobeniusIterate, Category.id_comp] at H
    exact H
  let w := Units.map (baseChangeEndP p b A).toMonoidHom u
  let t := ((CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso i).trans
    (Aut.unitsEndEquivAut _ w).asIso
  refine ⟨t, ?_⟩
  rw [map_mul]
  apply CategoryTheory.End.ext
  change homPToHom0 p B B (compP p B _ B (homToHomP p (relativeFrobenius Fact.out hS r rfl B))
      (compP p _ B B (homToHomP p i.hom) (baseChangeHomP p b u.val.asHom))) = _
  rw [← compP_assoc, compP_homToHomP, hi, homPToHom0_compP, homPToHom0_homToHomP,
    homPToHom0_baseChangeHomP]
  change _ = comp0 B B B (rationalBaseChangeHom b (homToHom0 (fieldFrobenius A).asHom))
    (rationalBaseChangeHom b (homPToHom0 p A A u.val.asHom))
  simp only [homToHom0, rationalBaseChangeHom_ofHom]
  rfl

theorem virtualFiniteBaseChange {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p)) (r : ℕ)
    {k : Type} [Field k] [Finite k] (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) :
    VirtualFiniteBaseChangeStatement v r A u := by
  intro hr hp hk
  let : CharP k p := hp ▸ ringChar.charP k
  let := FixedTuple.traitGeometricResidueChar (v := v)
  let := ZMod.algebra k p
  let := ZMod.algebra (LocalResidueClosure v.1) p
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed (LocalResidueClosure v.1) :=
    IsAlgClosure.isAlgClosed (IsLocalRing.ResidueField (CMIntegralTraitRing v.1))
  let j : k →ₐ[ZMod p] LocalResidueClosure v.1 := IsAlgClosed.lift
  let b := Spec.map (CommRingCat.ofHom j.toRingHom)
  have : Surjective b := ⟨fun y => ⟨default, Subsingleton.elim _ _⟩⟩
  have hc := FixedTuple.traitGeometricSpectrumChar (v := v)
  obtain ⟨t, ht⟩ := realize hc r hp hk b A u
  let X : VirtualTwist v r := ⟨hr, (baseChange b).obj A, _, rfl, t⟩
  refine ⟨X, rationalBaseChangeEnd b A, ?_, ht.symm.trans X.rational_frobeniusP⟩
  intro x y he
  apply CategoryTheory.End.ext
  exact rationalBaseChangeIsFaithful_of_surjective b A A (congrArg CategoryTheory.End.asHom he)

end Langlands.Shimura.PEL.KottwitzPointCount
