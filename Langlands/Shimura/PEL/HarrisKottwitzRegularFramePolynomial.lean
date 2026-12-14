import Langlands.Shimura.Unitary.RegularFrameEmbedding
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum
import Langlands.AbelianVariety.FiniteField.RationalTateInjective

/-! # Characteristic polynomial of a framed prime Tate operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory NumberField Module
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount
open AbelianScheme AbelianScheme.Tate.PrimeAdic KottwitzLocal KottwitzUnramified
open Global.AdelicFunctoriality PlaceTensor

variable {k : Type} [Field k] (B : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]
    {A S : Type} [Ring A] [Algebra ℚ A] [CommRing S] [Algebra ℚ S]
    (a : A →ₐ[ℚ] End0 B) (b : S →ₐ[ℚ] End0 B)

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "ρ" => rationalEndAction pt ℓ B
local notation "V" => Rational B pt ℓ

/-- The frame intertwines the left action and realizes the specified operator by
right multiplication by the given element after completion comparison. -/
structure PrimeOperatorFrame (s : S) (x : BaseField ℓ ⊗[ℚ] A) where
  frame : ℚ_[ℓ] ⊗[ℚ] A ≃ₗ[ℚ_[ℓ]] V
  left : ∀ u y, ρ (a u) (frame y) = frame ((1 ⊗ₜ[ℚ] u) * y)
  right : ρ (b s) (frame 1) = frame (AlgebraInvolution.changeCoefficients
    (baseFieldEquiv ℓ).toAlgHom x)

variable [IsAlgClosed k]

theorem tate_lift_injective (hℓ : (ℓ : k) ≠ 0) (hb : Function.Injective b) :
    Function.Injective (((ρ).comp b).toLinearMap.liftBaseChange ℚ_[ℓ]) := by
  let E : End0 B ≃ₗ[ℚ] Hom0 B B := CategoryTheory.End.linearEquiv
  let g := E.toLinearMap.comp b.toLinearMap
  have hg : Function.Injective g := E.injective.comp hb
  have hL : Function.Injective (g.lTensor ℚ_[ℓ]) :=
    Module.Flat.lTensor_preserves_injective_linearMap g hg
  let t := extendRationalTateHomMapAt B B ℓ pt
  have he (z : ℚ_[ℓ] ⊗[ℚ] S) :
      ((ρ).comp b).toLinearMap.liftBaseChange ℚ_[ℓ] z = t (g.lTensor ℚ_[ℓ] z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [_root_.map_add,hx,hy,_root_.map_add,_root_.map_add]
    | tmul l s => rfl
  intro x y h
  rw [he,he] at h
  exact hL (extendRationalTateHomMapAt_injective_at_identity B B ℓ hℓ h)

variable {K : Type} [Field K] [NumberField K] [Algebra K A] [IsScalarTower ℚ K A]
    [Algebra K S] [IsScalarTower ℚ K S] [FiniteDimensional K S]
    {n : ℕ} [NeZero n]

local notation "v" => rationalPrimePlace ℓ

/-- One regular chart forces the degree of the generator and determines all chart polynomials. -/
theorem primeOperatorPolynomial (hℓ : (ℓ : k) ≠ 0) (hb : Function.Injective b)
    (hcomm : ∀ s u, Commute (b s) (a u))
    (hc : ∀ z : K, b (algebraMap K S z) = a (algebraMap K A z))
    (s : S) (hs : Algebra.adjoin K {s} = ⊤) (x : BaseField ℓ ⊗[ℚ] A)
    (e : PrimeOperatorFrame B ℓ a b s x) (c : PlaceCharts K A v n)
    (w : FinitePlacesAbove K v) (hr : (chartEquiv c x w).charpoly.Separable) :
    finrank K S = n ∧ ∀ u : FinitePlacesAbove K v, (chartEquiv c x u).charpoly =
      (minpoly K s).map (algebraMap K (u.1.adicCompletion K)) := by
  let r : RegularFrame ((ρ).comp a) ((ρ).comp b) :=
    ⟨e.frame,e.left,fun y z => (hcomm y z).map (ρ)⟩
  have hz : ∀ z : K, ((ρ).comp b) (algebraMap K S z) = ((ρ).comp a) (algebraMap K A z) :=
    fun z => congrArg (ρ) (hc z)
  let f := r.centerMap (𝔭 := v) (baseFieldEquiv ℓ) hz
  have hf : Function.Injective f.hom := r.centerMap_injective (𝔭 := v) (baseFieldEquiv ℓ) hz
    (tate_lift_injective B ℓ b hℓ hb)
  have hx : f.hom (1 ⊗ₜ[ℚ] s) = x := r.centerMap_eq (𝔭 := v) (baseFieldEquiv ℓ) hz s x e.right
  have hm (u : FinitePlacesAbove K v) : f.matrix u (c u) s = chartEquiv c x u := by
    rw [CenterMap.matrix,hx]; rfl
  rw [← hm] at hr
  have hd := f.regular_degree hf w (c w) s hs hr
  refine ⟨hd,fun u => ?_⟩
  rw [← hm,f.charpoly_eq hf u (c u) s hs hd]

end Langlands.Shimura.PEL.KottwitzPointCount
