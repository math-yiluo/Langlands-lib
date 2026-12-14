import Langlands.Shimura.PEL.HarrisKottwitzOrderReduction
import Langlands.Shimura.PEL.HarrisKottwitzMatrixUnitGenerator

/-! # The split geometric algebra of the prime-local order -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open scoped TensorProduct Langlands.PrimeLocalIntegers
open NumberField IsLocalRing KottwitzLocal KottwitzUnramified
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

section
variable {Z Y : Type} [Ring Z] [Algebra (PrimeLocalIntegers p) Z] [Ring Y] [Algebra k Y] [Algebra (PrimeLocalIntegers p) k]

/-- Extension of an order action to the geometric residue field. -/
def orderLift (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (PrimeLocalIntegers p) k]
    {Z Y : Type} [Ring Z] [Algebra (PrimeLocalIntegers p) Z] [Ring Y] [Algebra k Y]
    (a : Z →+* Y) : k ⊗[PrimeLocalIntegers p] Z →ₐ[k] Y := by
  letI : Algebra (PrimeLocalIntegers p) Y := Algebra.compHom Y (algebraMap (PrimeLocalIntegers p) k)
  have : IsScalarTower (PrimeLocalIntegers p) k Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a' : Z →ₐ[PrimeLocalIntegers p] Y :=
    { a with
      commutes' := fun x =>
        RingHom.congr_fun (PrimeLocalIntegers.ringHom_ext
          (a.comp (algebraMap (PrimeLocalIntegers p) Z)) (algebraMap (PrimeLocalIntegers p) Y)) x }
  exact AlgHom.liftEquiv (PrimeLocalIntegers p) k Z Y a'

theorem orderLift_tmul (a : Z →+* Y) (x : k) (z : Z) :
    orderLift p k a (x ⊗ₜ[PrimeLocalIntegers p] z) = x • a z := rfl

end
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] {j : L →+* K} {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  (r : ResidueField (geometricIntegers p) →+* k)
  (H : Dat.CompletedOrderChart) (hu : IsUnramifiedAt (rationalPrimePlace p) K)
local notation "V" => ((K →+* ℂ) → Matrix (Fin n) (Fin n) k)

section
variable [Algebra (PrimeLocalIntegers p) k]

include B in
private theorem orderSplit_dimension : Module.finrank k (k ⊗[PrimeLocalIntegers p] Dat.order) =
    Module.finrank k V := by
  have h := B.coordinates.toLinearEquiv.finrank_eq
  rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (PadicAlgCl p) Dat.ratBasis),
    Module.finrank_pi_fintype] at h
  rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis k Dat.basis),
    Module.finrank_pi_fintype]
  simpa only [Module.finrank_matrix, Module.finrank_self] using h

include hu in
private theorem orderSplit_bijective : Function.Bijective (orderLift p k (orderReduction B r H)) := by
  let a := orderLift p k (orderReduction B r H)
  have : Module.Finite k (k ⊗[PrimeLocalIntegers p] Dat.order) := Module.Finite.of_basis
    (Algebra.TensorProduct.basis k Dat.basis)
  have hs : Function.Surjective a := by
    change Function.Surjective a.toLinearMap
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← orderReduction_span B r H hu, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact ⟨1 ⊗ₜ[PrimeLocalIntegers p] z, one_smul k (orderReduction B r H z)⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := a.toLinearMap) (orderSplit_dimension (Dat := Dat) (k := k) B)).mpr hs, hs⟩

/-- The order over the geometric residue field in matrix coordinates. -/
def orderSplit (hu : IsUnramifiedAt (rationalPrimePlace p) K) : k ⊗[PrimeLocalIntegers p] Dat.order ≃ₐ[k] V :=
  AlgEquiv.ofBijective _ (orderSplit_bijective B r H hu)

theorem orderSplit_symm_reduction (z : Dat.order) :
    (orderSplit B r H hu).symm (orderReduction B r H z) = 1 ⊗ₜ[PrimeLocalIntegers p] z := by
  apply (orderSplit B r H hu).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (one_smul k (orderReduction B r H z)).symm

variable {X : Type} [AddCommGroup X] [Module k X]

/-- The extension of a residue action written in the split coordinates. -/
def splitAction (hu : IsUnramifiedAt (rationalPrimePlace p) K)
    (a : Dat.order →+* Module.End k X) : V →ₐ[k] Module.End k X :=
  (orderLift p k a).comp (orderSplit B r H hu).symm.toAlgHom

theorem splitAction_reduction (a : Dat.order →+* Module.End k X) (z : Dat.order) :
    splitAction B r H hu a (orderReduction B r H z) = a z := by
  unfold splitAction
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, orderSplit_symm_reduction]
  exact one_smul k (a z)

open scoped Classical in
theorem orderGenerator_of_rank [NeZero n] [Module.Finite k X]
    (a : Dat.order →+* Module.End k X)
    (hrank : ∀ s, Module.finrank k (LinearMap.range (splitAction B r H hu a
      (splitUnit k s 0 0))) = n) :
    ∃ v : X, Submodule.span k (Set.range fun z => a z v) = ⊤ := by
  simpa only [splitAction_reduction] using
    splitGenerator (splitAction B r H hu a) (orderReduction B r H)
      (orderReduction_span B r H hu) hrank

end
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
