import Langlands.Shimura.PEL.HarrisKottwitzTateScalarSplit
import Langlands.Shimura.PEL.ScalarExtensionRegular

/-! # The lattice carried by a prime Tate frame -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Langlands.AbelianScheme Langlands.Shimura.PEL

section RestrictScalars

variable (p : ℕ) [Fact p.Prime] {S : Scheme.{u}} (X : AbelianScheme S) (T : Over S)
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End X)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]

/-- A prime Tate frame linear for the tensor algebra is linear for its
scalar field. -/
def primeTateFrameLinearEquiv :
    letI := scalarExtensionAlgebraModule B V ℚ_[p]
    letI := primeTateAlgebraModule p B X T i
    ((ℚ_[p] ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] ℚ_[p]] Tate.PrimeAdic.Rational X T p) →
      ((ℚ_[p] ⊗[ℚ] V) ≃ₗ[ℚ_[p]] Tate.PrimeAdic.Rational X T p) := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := primeTateAlgebraModule p B X T i
  intro frame
  refine { frame.toAddEquiv with map_smul' := ?_ }
  intro c x
  change frame (c • x) = c • frame x
  have he := frame.map_smul ((1 : B) ⊗ₜ[ℚ] c) x
  rw [scalarExtensionAlgebraModule_one_tmul_smul] at he
  change frame (c • x) =
    Tate.PrimeAdic.rationalEndAction T p X (i 1) (c • frame x) at he
  simpa only [map_one, Module.End.one_apply] using he

@[simp] theorem primeTateFrameLinearEquiv_apply :
    let := scalarExtensionAlgebraModule B V ℚ_[p]
    let := primeTateAlgebraModule p B X T i
    ∀ (frame : (ℚ_[p] ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] ℚ_[p]] Tate.PrimeAdic.Rational X T p)
      (x : ℚ_[p] ⊗[ℚ] V),
    primeTateFrameLinearEquiv p X T B i V frame x = frame x := by
  intro _ _ frame x
  rfl

end RestrictScalars

section Lattice

open NumberField

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {S : Scheme.{u}} (X : AbelianScheme S) (T : Over S)
    (i : A →ₐ[ℚ] Rationalization.End X)

set_option quotPrecheck false in
local notation "Frame" =>
  letI := scalarExtensionAlgebraModule A A ℚ_[p]
  letI := primeTateAlgebraModule p A X T i
  (ℚ_[p] ⊗[ℚ] A) ≃ₗ[A ⊗[ℚ] ℚ_[p]] Tate.PrimeAdic.Rational X T p

/-- Transport the reference lattice by the prime frame as a submodule
over the `p`-adic integers. -/
def primeFrameLattice (frame : Frame) : Submodule ℤ_[p] (Tate.PrimeAdic.Rational X T p) :=
  Dat.lattice.map ((primeTateFrameLinearEquiv p X T A i A frame).toLinearMap.restrictScalars ℤ_[p])

omit [IsCMField K] in
@[simp] theorem coe_primeFrameLattice (frame : Frame) :
    (primeFrameLattice D C p Dat X T i frame : Set (Tate.PrimeAdic.Rational X T p)) =
      (fun x => frame x) '' (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A)) := rfl

omit [IsCMField K] in
/-- The prime frame carries the finite generating set of the reference lattice
to a finite generating set of the image. -/
theorem primeFrameLattice_fg (frame : Frame) : (primeFrameLattice D C p Dat X T i frame).FG :=
  Dat.lattice_fg.map _

omit [IsCMField K] in
/-- The prime frame lattice spans the prime rational Tate space. -/
theorem primeFrameLattice_span (frame : Frame) :
    Submodule.span ℚ_[p]
      (primeFrameLattice D C p Dat X T i frame : Set (Tate.PrimeAdic.Rational X T p)) = ⊤ := by
  let e := primeTateFrameLinearEquiv p X T A i A frame
  change Submodule.span ℚ_[p] (e.toLinearMap '' (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A))) = ⊤
  rw [← Submodule.map_span, Dat.lattice_span, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

omit [IsCMField K] in
/-- The rational endomorphism action of the order preserves the prime
lattice carried by the frame. -/
theorem primeFrameLattice_order_stable (frame : Frame)
    {a : A} (ha : a ∈ Dat.order) {y : Tate.PrimeAdic.Rational X T p}
    (hy : y ∈ primeFrameLattice D C p Dat X T i frame) :
    Tate.PrimeAdic.rationalEndAction T p X (i a) y ∈ primeFrameLattice D C p Dat X T i frame := by
  let := scalarExtensionAlgebraModule A A ℚ_[p]
  let := primeTateAlgebraModule p A X T i
  rcases hy with ⟨x, hx, rfl⟩
  refine ⟨((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * x, Dat.order_mul_mem_lattice a ha x hx, ?_⟩
  change frame (((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * x) =
    Tate.PrimeAdic.rationalEndAction T p X (i a) (frame x)
  have he := frame.map_smul (a ⊗ₜ[ℚ] (1 : ℚ_[p])) x
  rw [scalarExtensionRegular_smul] at he
  change frame (((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * x) =
    Tate.PrimeAdic.rationalEndAction T p X (i a) ((1 : ℚ_[p]) • frame x) at he
  simpa only [one_smul] using he

end Lattice

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
