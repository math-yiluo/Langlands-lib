import Langlands.Shimura.PEL.HarrisKottwitzCrystalPeriodBasis
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPRational

/-! # A Dieudonné period basis for the virtual Frobenius -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct nonZeroDivisors
namespace Langlands.Shimura.PEL.KottwitzPointCount

open private VirtualDieudonne.FiniteSource.lattice_eq from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod

variable {p : ℕ} [Fact p.Prime]

namespace CrystalPeriod

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)

/-- The basis equation on the rationalization, with the change of basis over Witt integers. -/
theorem exists_period (M : DieudonneModule p k) (r : ℕ) (hr : 0 < r)
    {I : Type} [Fintype I] (b : Module.Basis I W M.X)
    (P : M.RationalSpace →ₗ[QW] M.RationalSpace) (hi : Function.Injective P)
    (he : let L : Set M.RationalSpace := Submodule.span W (Set.range (b.baseChange QW))
          M.rationalFrobenius^[r] '' L = P '' L) :
    ∃ c : Module.Basis I W M.X, ∀ i,
      M.rationalFrobenius^[r] (c.baseChange QW i) = P (c.baseChange QW i) := by
  let j := TensorProduct.mk W QW M.X 1
  let F : AddMonoid.End M.RationalSpace := M.rationalFrobenius.toAddMonoidHom
  let f := (F ^ r).comp j.toAddMonoidHom
  let g := P.toAddMonoidHom.comp j.toAddMonoidHom
  have hf (a : W) (x : M.X) : f (a • x) = sigma p k r a • f x := by
    change M.rationalFrobenius^[r] (j (a • x)) = sigma p k r a • M.rationalFrobenius^[r] (j x)
    rw [map_smul]
    suffices ∀ n : ℕ, M.rationalFrobenius^[n] (a • j x) =
        sigma p k n a • M.rationalFrobenius^[n] (j x) from this r
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', sigma_succ,
        ← algebraMap_smul QW, map_smulₛₗ, ← algebraMap_smul QW (WittVector.frobeniusEquiv p k _)]
      exact congrArg (fun z : QW => z • M.rationalFrobenius (M.rationalFrobenius^[n] (j x)))
        (IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) _)
  have hg (a : W) (x : M.X) : g (a • x) = a • g x := by
    change P (j (a • x)) = a • P (j x)
    rw [map_smul, ← algebraMap_smul QW, map_smul, algebraMap_smul]
  have hij : Function.Injective g := hi.comp (Module.Flat.tensorProduct_mk_injective W M.X QW)
  have heq : Set.range f = Set.range g := by
    dsimp only at he
    rw [VirtualDieudonne.FiniteSource.lattice_eq, ← Set.range_comp, ← Set.range_comp] at he
    exact he
  obtain ⟨c,hc⟩ := exists_basis r hr b f g hf hg hij heq
  refine ⟨c,fun i => ?_⟩
  rw [c.baseChange_apply QW i]
  exact hc i

end CrystalPeriod

namespace VirtualTwist

variable {K : Type} [Field K] [NumberField K]
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
local notation "κ" => LocalResidueClosure v.1
local notation "W" => WittVector p κ
local notation "QW" => FractionRing (WittVector p κ)
variable [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
    (X : VirtualTwist v r) (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1))
local notation "M" => d.data.realization.obj (X.abelian.pDivisibleGroup p)
local notation "π" => d.data.pull p κ X.abelian X.abelian X.frobenius.asHom

theorem pull_frobenius_injective : Function.Injective (π) := by
  let Q := d.data.pull p κ X.abelian X.abelian X.frobeniusIso.inv
  have h : Q.comp (π) = LinearMap.id := by
    rw [← d.data.pull_comp]
    change d.data.pull p κ X.abelian X.abelian (X.frobeniusIso.inv ≫ X.frobeniusIso.hom) = _
    rw [Iso.inv_hom_id]
    change d.data.pull p κ X.abelian X.abelian (homToHom0 (𝟙 X.abelian)) = _
    rw [d.data.pull_ofHom, CategoryTheory.Functor.map_id, d.data.realization.map_id,
      LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (g := Q) fun x => DFunLike.congr_fun h x

/-- The integral period equation in a basis of the Dieudonné module of `X`. -/
def PeriodBasis {I : Type} (b : Module.Basis I W (M).X) : Prop :=
  ∀ i, (M).rationalFrobenius^[r] (b.baseChange QW i) = (π) (b.baseChange QW i)

theorem exists_periodBasis {I : Type} [Fintype I] (b : Module.Basis I W (M).X) :
    ∃ c : Module.Basis I W (M).X, X.PeriodBasis d c := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  apply CrystalPeriod.exists_period (M) r X.period_pos b (π) (X.pull_frobenius_injective d)
  rw [← X.rational_frobeniusP]
  exact d.period (FixedTuple.traitGeometricSpectrumChar (v := v)) r X.period_pos X.arithmetic
    X.abelian X.twist b

end VirtualTwist
end Langlands.Shimura.PEL.KottwitzPointCount
