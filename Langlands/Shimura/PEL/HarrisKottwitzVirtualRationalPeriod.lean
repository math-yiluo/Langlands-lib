import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrobeniusPeriod
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDieudonne
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The period equation on the rational Dieudonné lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

open AbelianScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

/-- The finite realization and comparisons over a single field needed for
the virtual realization and the period calculation. -/
structure FiniteSource (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] where
  D : FiniteDieudonneRealization p k
  frobenius : D.CompatibleWithFrobenius
  dual : D.CompatibleWithDual
  cotangent : D.CompatibleWithCotangent
  affine : FinitePGroupScheme.AffineCotangentComparison p k

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "SpecK" => Spec (CommRingCat.of k)

namespace FiniteSource

theorem nonempty (hf : FiniteDieudonneStatement.{0}) : Nonempty (FiniteSource p k) := by
  obtain ⟨D, hF, hd, -, hc⟩ := hf p
  exact ⟨D k, hF k, hd k, (hc k).1, (hc k).2⟩

variable (d : FiniteSource p k)

/-- Keep the same realization for duality, cotangent comparison and Frobenius. -/
def data : VirtualDieudonne p k :=
  ofDuality d.D.integral (d.D.integral_cotangent d.cotangent d.affine) (d.D.integral_dual d.dual)

private theorem lattice_eq (M : DieudonneModule p k) {I : Type} (b : Module.Basis I W M.X) :
    (Submodule.span W (Set.range (b.baseChange QW)) : Set M.RationalSpace) =
      Set.range (fun x : M.X => (1 : QW) ⊗ₜ[W] x) := by
  let j := TensorProduct.mk W QW M.X 1
  have he : Set.range (b.baseChange QW) = j '' Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => b.baseChange_apply QW i)
  rw [he, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  rfl

private theorem rational_image (M : DieudonneModule p k) {I : Type} (b : Module.Basis I W M.X)
    (f : M.X →ₗ[W] M.X) (n : ℕ) (h : Set.range (M.F^[n]) = Set.range f) :
    M.rationalFrobenius^[n] '' (Submodule.span W (Set.range (b.baseChange QW)) : Set M.RationalSpace) =
    f.baseChange QW '' (Submodule.span W (Set.range (b.baseChange QW)) : Set M.RationalSpace) := by
  let j := fun x : M.X => (1 : QW) ⊗ₜ[W] x
  have he (m : ℕ) : M.rationalFrobenius^[m] ∘ j = j ∘ M.F^[m] := by
    ext x
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Function.comp_apply, Function.iterate_succ_apply'] at ih ⊢
      rw [ih]
      simp only [j, DieudonneModule.rationalFrobenius_tmul, map_one]
  rw [lattice_eq, ← Set.range_comp, ← Set.range_comp, he,
    show f.baseChange QW ∘ j = j ∘ f from funext (fun x => LinearMap.baseChange_tmul f (1 : QW) x),
    Set.range_comp, Set.range_comp, h]

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)

/-- The equality of Frobenius and virtual pullback images on the Witt lattice
in the rational module, expressed in the base change of any integral basis. -/
theorem period (hS : (p : Γ(SpecK, ⊤)) = 0) (n : ℕ) (hn : 0 < n)
    {φ : SpecK ⟶ SpecK} (hφ : φ = (SpecK).iterateFrobenius Fact.out hS n)
    (A : AbelianScheme SpecK) (e : loc ((baseChange φ).obj A) ≅ loc A)
    {I : Type} (b : Module.Basis I W (d.data.realization.obj (A.pDivisibleGroup p)).X) :
    let M := d.data.realization.obj (A.pDivisibleGroup p)
    let L : Set M.RationalSpace := Submodule.span W (Set.range (b.baseChange QW))
    M.rationalFrobenius^[n] '' L = d.data.pull p k A A
      (endPToEnd0 p A (virtualFrobeniusP φ hS n hφ e)).asHom '' L := by
  let f := (virtualFrobeniusP φ hS n hφ e).asHom
  have he : d.data.pull p k A A (homPToHom0 p A A f) =
      (virtualPull d.D hS n hφ A e).baseChange QW := by
    unfold pull virtualTowerMap
    erw [rationalPDivisibleGroupFunctor_map_primeToPRationalization, d.data.realization.rationalMap_ofHom]
    rfl
  exact (rational_image _ b _ n (virtualPull_range d.D d.frobenius hS n hn hφ A e)).trans
    (congrArg (fun l => l '' (Submodule.span W (Set.range (b.baseChange QW)) : Set _))
      (congrArg DFunLike.coe he.symm))

end FiniteSource
end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
