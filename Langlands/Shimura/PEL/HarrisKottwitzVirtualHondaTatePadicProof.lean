import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePadic
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateWittNormProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePullProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod
import Langlands.Geometry.FormalGroup.FiniteDieudonneProof
import Langlands.AbelianScheme.PDivisibleGroupDieudonneRank

/-! # Descent of the commutant on a virtual Dieudonné module -/
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct Padic

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
open Langlands.DieudonneModule MulOpposite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000

private theorem leftDual {L V R : Type} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [Ring R] [Algebra L R] (G : Rᵐᵒᵖ →ₐ[L] Module.End L V)
    (hi : Function.Injective G) :
    ∃ H : R →ₐ[L] Module.End L (Module.Dual L V), Function.Injective H := by
  let H : R →ₐ[L] Module.End L (Module.Dual L V) :=
    { toFun := fun a => (G (op a)).dualMap
      map_zero' := by rw [op_zero, map_zero]; ext; simp
      map_add' := by intro a b; rw [MulOpposite.op_add, _root_.map_add]; ext; simp
      map_one' := by rw [op_one, map_one]; rfl
      map_mul' := by intro a b; rw [op_mul, map_mul]; rfl
      commutes' := by
        intro a
        rw [show op (algebraMap L R a) = algebraMap L Rᵐᵒᵖ a from rfl, G.commutes]
        ext f x
        change f (a • x) = a • f x
        rw [map_smul] }
  refine ⟨H, fun a b h => op_injective (hi ?_)⟩
  ext x
  apply (Module.evalEquiv L V).injective
  ext φ
  exact LinearMap.congr_fun (LinearMap.congr_fun h φ) x

private def scalarAction (L : Type) [Field L] [CharZero L] {B V : Type*} [Ring B] [Algebra ℚ B]
    [Ring V] [Algebra L V] (f : B →+* V) : L ⊗[ℚ] B →ₐ[L] V := by
  letI := Algebra.restrictScalars ℚ L V
  letI : IsScalarTower ℚ L V := IsScalarTower.of_algebraMap_eq fun q => rfl
  exact AlgHom.liftEquiv ℚ L B V f.toRatAlgHom

private theorem scalarAction_tmul (L : Type) [Field L] [CharZero L] {B V : Type*} [Ring B] [Algebra ℚ B]
    [Ring V] [Algebra L V] (f : B →+* V) (a : L) (b : B) :
    scalarAction L f (a ⊗ₜ[ℚ] b) = a • f b := by rfl

private theorem actionPair {L J E M V : Type} [Field L] [CharZero L] [Field J] [CharZero J]
    [Algebra L J] [Ring E] [Algebra ℚ E] [Field M] [Algebra ℚ M] [AddCommGroup V] [Module J V]
    (ρ : M →ₐ[ℚ] E) :
    let C := Subalgebra.centralizer ℚ (Set.range ρ)
    letI := Algebra.restrictScalars L J (Module.End J V)
    ∀ R : (L ⊗[ℚ] E)ᵐᵒᵖ →ₐ[L] Module.End J V, Function.Injective R →
    ∃ (F : (L ⊗[ℚ] C)ᵐᵒᵖ →ₐ[L] Module.End J V) (A : J ⊗[ℚ] M →ₐ[J] Module.End J V),
      Function.Injective F ∧ (∀ c, ∃ t, F c = R t) ∧
      (∀ m, A (1 ⊗ₜ[ℚ] m) = R (op (1 ⊗ₜ[ℚ] ρ m))) ∧
      (∀ c m, Commute (F c) (A (1 ⊗ₜ[ℚ] m))) := by
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  let := Algebra.restrictScalars L J (Module.End J V)
  intro _ R hi
  let j := Algebra.TensorProduct.map (AlgHom.id L L) C.val
  have hj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap
    (M := L) C.val.toLinearMap Subtype.val_injective
  let F := R.comp (AlgHom.op j)
  let i := (Algebra.TensorProduct.includeRight (A := L) (R := ℚ)).comp ρ
  let a := R.toRingHom.comp (i.toRingHom.toOpposite fun x y => (Commute.all x y).map i)
  let A := scalarAction J a
  have ha (m : M) : A (1 ⊗ₜ[ℚ] m) = R (op (1 ⊗ₜ[ℚ] ρ m)) := by
    unfold A
    rw [scalarAction_tmul, one_smul]
    rfl
  refine ⟨F, A, fun x y h => unop_injective (hj (op_injective (hi h))),
    fun c => ⟨_, rfl⟩, ha, ?_⟩
  intro c m
  rw [ha]
  apply Commute.map _ R
  change Commute (op (j c.unop)) (op (1 ⊗ₜ[ℚ] ρ m))
  apply Commute.op
  have h : j c.unop ∈ (Algebra.TensorProduct.map (AlgHom.id ℚ L) C.val).range := ⟨_, rfl⟩
  unfold C at h
  rw [← Subalgebra.centralizer_coe_image_includeRight_eq_center_tensorProduct,
    Subalgebra.mem_centralizer_iff] at h
  exact (show Commute (1 ⊗ₜ[ℚ] ρ m) (j c.unop) from h _ ⟨ρ m, ⟨m, rfl⟩, rfl⟩).symm

theorem virtualPadicCommutant {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (U : FrobeniusExtension.{0} p r) (X : VirtualTwist v r) {M : Type} [Field M] [Algebra ℚ M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M) (d : ℕ) :
    VirtualPadicCommutantStatement U X ρ g d := by
  intro hρ hd hg hn
  let κ := LocalResidueClosure v.1
  let k₀ := ResidueField (CMIntegralTraitRing v.1)
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k₀
  let W := WittVector p κ
  let J := FractionRing W
  let : Algebra ℚ_[p] J := (padicToWittFraction p κ).toAlgebra
  let : CharZero J := Algebra.charZero_of_charZero ℚ_[p] J
  obtain ⟨src⟩ := VirtualDieudonne.FiniteSource.nonempty (p := p) (k := κ) finiteDieudonne
  let Δ := src.data.realization
  let N := Δ.obj (X.abelian.pDivisibleGroup p)
  let V := N.RationalSpace
  let := Algebra.restrictScalars ℚ_[p] J (Module.End J V)
  let D := N.rationalFrobenius.toAddMonoidHom
  let b := X.abelian.dieudonneBasis p Δ hd
  let L : Submodule W V := Submodule.span W (Set.range (b.baseChange J))
  obtain ⟨R, hi, he, hc⟩ := virtualCrystalAction p Δ X.abelian
  obtain ⟨F, A, hF, sub, hA, comm⟩ := actionPair (J := J) (V := V) ρ R hi
  have hd' : Function.Injective D := by
    intro x y heq
    exact smul_right_injective V (WittVector.FractionRing.p_nonzero p κ)
      (by simpa only [D, LinearMap.toAddMonoidHom_coe, N.rationalVF] using
        congrArg N.rationalVerschiebung heq)
  have hspan : Submodule.span J (L : Set V) = ⊤ := by
    apply top_unique
    rw [← (b.baseChange J).span_eq]
    exact Submodule.span_mono Submodule.subset_span
  have hp : D^[r] '' (L : Set V) = A (1 ⊗ₜ[ℚ] g) '' (L : Set V) := by
    rw [hA, hρ, ← X.rational_frobeniusP, he]
    exact src.period (FixedTuple.traitGeometricSpectrumChar (v := v)) r X.period_pos X.arithmetic
      X.abelian X.twist b
  obtain ⟨S, fd, dim, G, hG, _⟩ := virtualWittNorm U κ D L g F A hd'
    (Submodule.fg_span (Set.finite_range _)) hspan hp (fun a x => map_smulₛₗ N.rationalFrobenius a x)
    (fun m x => by rw [hA]; exact hc _ x) hF (fun c x => by obtain ⟨t, ht⟩ := sub c; rw [ht]; exact hc _ x)
    comm hg hn
  let := Module.compHom V (padicToWittFraction p κ)
  refine ⟨Module.Dual ℚ_[p] S, inferInstance, inferInstance, inferInstance, ?_, leftDual G hG⟩
  rw [Subspace.dual_finrank_eq, dim]
  exact N.finrank_rationalSpace.trans (Δ.finrank_eq_height _ _ (X.abelian.pDivisibleGroup_hasHeight p hd))

end Langlands.Shimura.PEL.KottwitzPointCount
