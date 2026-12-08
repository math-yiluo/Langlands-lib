import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDatum
import Langlands.Shimura.Unitary.PadicMatrixCharts
import Langlands.Algebra.CentralSimple.UnitaryMatrixOrder

/-!
# The completed maximal order of the Harris prime-local datum
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct Langlands.PrimeLocalIntegers
  Langlands.Shimura.KottwitzUnramified.PadicCharts

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open KottwitzUnramified KottwitzUnramified.PadicCharts FiniteUnitary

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
  {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)

local notation "v" => rationalPrimePlace p
local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)

/-- The `ℤ_[p]`-span of the prime-local order in the completed algebra. -/
def completedOrderSpan : Submodule ℤ_[p] B :=
  Submodule.span ℤ_[p] ((fun a : A => (1 : ℚ_[p]) ⊗ₜ[ℚ] a) '' (Dat.order : Set A))

/-- Place-wise charts that put the completed order in standard matrix form. -/
structure CompletedOrderChart where
  charts : PlaceCharts K A v n
  mem_iff (x : B) : padicMatrixChart charts x ∈ integralMatrixOrder p K n ↔
    x ∈ Dat.completedOrderSpan

variable {Dat}

private def primeLocalToPadic (p : ℕ) [Fact p.Prime] :
    PrimeLocalIntegers p →+* ℤ_[p] :=
  PrimeLocalIntegers.lift fun _ hm =>
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hm.symm)

private def orderMatrix (w : FinitePlacesAbove K v)
    (φ : ((Lw w) ⊗[K] A) ≃ₐ[Lw w] Matrix (Fin n) (Fin n) (Lw w)) :
    A →ₐ[ℚ] Matrix (Fin n) (Fin n) (Lw w) :=
  (φ.toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[K] (Lw w) ⊗[K] A).toRingHom).toRatAlgHom

private theorem orderMatrix_expansion (w : FinitePlacesAbove K v)
    (φ : ((Lw w) ⊗[K] A) ≃ₐ[Lw w] Matrix (Fin n) (Fin n) (Lw w))
    (b : Dat.order) :
    ∃ a : Fin Dat.rank → Ow w, orderMatrix w φ (b : A) =
      ∑ i, (a i : Lw w) • orderMatrix w φ (Dat.basis i : A) := by
  let r := Dat.basis.repr b
  let ι := (algebraMap ℤ_[p] (Ow w)).comp (primeLocalToPadic p)
  have hι (x : PrimeLocalIntegers p) :
      (ι x : Lw w) = algebraMap ℚ (Lw w) (toRat p x) :=
    congrArg (fun h : PrimeLocalIntegers p →+* Lw w => h x)
      (PrimeLocalIntegers.ringHom_ext ((algebraMap (Ow w) (Lw w)).comp ι)
        ((algebraMap ℚ (Lw w)).comp (toRat p)))
  refine ⟨fun i => ι (r i), ?_⟩
  have hb : ∑ i, toRat p (r i) • (Dat.basis i : A) = (b : A) := by
    simp_rw [← Dat.coe_smul]
    rw [← AddSubmonoidClass.coe_finsetSum, Dat.basis.sum_repr]
  calc
    orderMatrix w φ (b : A) = orderMatrix w φ (∑ i, toRat p (r i) • (Dat.basis i : A)) :=
      congrArg (orderMatrix w φ) hb.symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hι, IsScalarTower.algebraMap_smul]

set_option maxHeartbeats 850000 in
/-- Conjugate the charts to put a maximal completed order in standard matrix form. -/
theorem nonempty_completedOrderChart (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (φ : PlaceCharts K A v n) : Nonempty Dat.CompletedOrderChart := by
  classical
  have existsP (w : FinitePlacesAbove K v) :
      ∃ P : (Matrix (Fin n) (Fin n) (Lw w))ˣ,
        ∀ i r s, ((↑P⁻¹ : Matrix (Fin n) (Fin n) (Lw w)) *
          orderMatrix w (φ w) (Dat.basis i : A) * (P : Matrix (Fin n) (Fin n) (Lw w))) r s ∈ Ow w := by
    apply Langlands.CentralSimple.UnitaryMatrixOrder.exists_integral_basisChange (Ow w)
      (fun i => orderMatrix w (φ w) (Dat.basis i : A))
    intro i j
    obtain ⟨c, hc⟩ := orderMatrix_expansion w (φ w) (Dat.basis i * Dat.basis j)
    refine ⟨c, ?_⟩
    rw [← map_mul]
    exact hc
  choose P hP using existsP
  let ψ : PlaceCharts K A v n := fun w => (φ w).trans (matrixBasisChange (R := Lw w) (P w))
  let e := (padicMatrixChart ψ).restrictScalars ℤ_[p]
  let M := integralMatrixOrder p K n
  let S := M.comap e.toAlgHom
  have hfg : S.toSubmodule.FG := by
    apply Submodule.fg_of_fg_map_injective (f := e.toLinearMap) e.injective
    have hmap : S.toSubmodule.map e.toLinearMap = M.toSubmodule := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y, show e (e.symm y) ∈ M from (e.apply_symm_apply y).symm ▸ hy,
          e.apply_symm_apply y⟩
    rw [hmap]
    exact integralMatrixOrder_fg p K n
  have hbasis (w : FinitePlacesAbove K v) (i : Fin Dat.rank) (r s : Fin n) :
      orderMatrix w (ψ w) (Dat.basis i : A) r s ∈ Ow w :=
    hP w i r s
  have hgen (b : A) (hb : b ∈ Dat.order) : (1 : ℚ_[p]) ⊗ₜ[ℚ] b ∈ S := by
    change padicMatrixChart ψ ((1 : ℚ_[p]) ⊗ₜ[ℚ] b) ∈ M
    apply (mem_integralMatrixOrder _).mpr
    intro w r s
    obtain ⟨c, hc⟩ := orderMatrix_expansion (Dat := Dat) w (ψ w) ⟨b, hb⟩
    have hentry : padicMatrixChart ψ ((1 : ℚ_[p]) ⊗ₜ[ℚ] b) w = orderMatrix w (ψ w) b := by
      change padicMatrixChart ψ ((1 : ℚ_[p]) ⊗ₜ[ℚ] b) w = ψ w ((1 : Lw w) ⊗ₜ[K] b)
      simpa only [map_one] using padicMatrixChart_tmul ψ (1 : ℚ_[p]) b w
    rw [hentry, hc, Matrix.sum_apply]
    exact (Ow w).sum_mem fun i _ => mul_mem (c i).property (hbasis w i r s)
  refine ⟨⟨ψ, fun x => ⟨Dat.order_maximal S hgen hfg x, ?_⟩⟩⟩
  have hspan : Dat.completedOrderSpan ≤ S.toSubmodule :=
    Submodule.span_le.mpr (by rintro _ ⟨a, ha, rfl⟩; exact hgen a ha)
  exact fun hx => hspan hx

/-- Choose place-wise charts for the completed maximal order. -/
def completedOrderChart (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (φ : PlaceCharts K A v n) : Dat.CompletedOrderChart :=
  (nonempty_completedOrderChart Dat φ).some

/-- Stability under the prime-local order extends to stability under its completed span. -/
theorem mul_mem_of_completedOrderSpan (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (Λ : Submodule ℤ_[p] B)
    (hstable : ∀ a ∈ Dat.order, ∀ y ∈ Λ, ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * y ∈ Λ)
    {x y : B} (hx : x ∈ Dat.completedOrderSpan) (hy : y ∈ Λ) : x * y ∈ Λ := by
  unfold completedOrderSpan at hx
  refine Submodule.span_induction (p := fun b _ => b * y ∈ Λ) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    exact hstable a ha y hy
  · rw [zero_mul]
    exact Λ.zero_mem
  · intro a b _ _ ha hb
    rw [add_mul]
    exact Λ.add_mem ha hb
  · intro r a _ ha
    rw [smul_mul_assoc]
    exact Λ.smul_mem r ha

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
