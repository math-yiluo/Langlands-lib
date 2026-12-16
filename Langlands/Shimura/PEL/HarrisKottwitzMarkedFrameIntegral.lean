import Langlands.Shimura.PEL.HarrisKottwitzMarkedPeriod
import Langlands.Shimura.PEL.HarrisKottwitzDualPeriodLattice

/-! # Detecting integral vectors with a marked period frame -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

namespace CrystalPeriod

section
variable {W L J X V I : Type} [CommRing W] [Field L] [Field J] [Algebra W L]
    [IsFractionRing W L] [AddCommGroup X] [Module W X] [AddCommGroup V] [Module J V]
    [FiniteDimensional J V] [Fintype I] [DecidableEq I]
local notation "S" => L ⊗[W] X

/-- When a semilinear family of functionals has full dimension and takes its
values on a basis in the coefficient field, it contains the entire dual basis. -/
theorem exists_dualBasis_preimage [Module L X] (b : Module.Basis I L X)
    (ι : J →+* L) (f : V →+ Module.Dual L X) (hf : Function.Injective f)
    (hs : ∀ a : J, ∀ u, f (a • u) = ι a • f u)
    (he : ∀ x i, f x (b i) ∈ ι.range) (hd : Module.finrank J V = Fintype.card I)
    (i : I) : ∃ x, f x = b.dualBasis i := by
  choose g hg using (show ∀ x j, ∃ a, ι a = f x (b j) from he)
  let c : V →ₗ[J] (I → J) :=
    { toFun := g
      map_add' := by
        intro x y
        funext j
        apply ι.injective
        simp only [Pi.add_apply, hg, map_add, LinearMap.add_apply]
      map_smul' := by
        intro a x
        funext j
        apply ι.injective
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hg, map_mul, hs,
          LinearMap.smul_apply] }
  have hinj : Function.Injective c := by
    intro x y hxy
    apply hf
    apply b.ext
    intro j
    rw [← hg, ← hg]
    exact congrArg ι (congrFun (show g x = g y from hxy) j)
  have hsur : Function.Surjective c :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := c) (by rw [hd, Module.finrank_pi])).mp hinj
  obtain ⟨x, hx⟩ := hsur (fun j => if i = j then 1 else 0)
  refine ⟨x, b.ext fun j => ?_⟩
  rw [← hg, show g x j = _ from congrFun hx j]
  simp [Finsupp.single_apply, eq_comm]

/-- Integral values against the integral members of a period frame detect the
original lattice, assuming descent of all its coordinates in the chosen basis. -/
theorem integral_of_period_tests [IsDomain W] (b : Module.Basis I W X) (ι : J →+* L)
    (f : V →+ Module.Dual L S) (hf : Function.Injective f)
    (hs : ∀ a : J, ∀ u, f (a • u) = ι a • f u)
    (he : ∀ x i, f x (b.baseChange L i) ∈ ι.range)
    (hd : Module.finrank J V = Fintype.card I) (z : S)
    (hz : ∀ x, (∀ w, f x (1 ⊗ₜ[W] w) ∈ (algebraMap W L).range) →
      f x z ∈ (algebraMap W L).range) : ∃ w, z = 1 ⊗ₜ[W] w := by
  let c := b.baseChange L
  have h (i : I) : c.repr z i ∈ (algebraMap W L).range := by
    obtain ⟨x, hx⟩ := exists_dualBasis_preimage c ι f hf hs he hd i
    rw [← Module.Basis.dualBasis_apply, ← hx]
    apply hz
    rw [← dual_baseChange_iff L, dual_integral_span b, hx]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose a ha using (show ∀ i, ∃ w, algebraMap W L w = c.repr z i from h)
  refine ⟨∑ i, a i • b i, ?_⟩
  rw [← c.sum_repr z, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha, algebraMap_smul, TensorProduct.tmul_smul]
  dsimp only [c]
  rw [Module.Basis.baseChange_apply]

end
end CrystalPeriod

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}

namespace VirtualDatum.CrystalFrame

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {d : ℕ} {U : FrobeniusExtension.{0} p d}
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B}
  {Δ : VirtualDieudonne p k}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
variable {δ : D.rationalInvolution.Points U.field.Carrier}
  {action₀ : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}
  (e : CrystalFrame (C := C) U B Y Δ δ action₀ π μ)

variable {B' : AbelianScheme (Spec (CommRingCat.of k))}
  (l : Rationalization.of B' ≅ Rationalization.of B)
local notation "N" => Δ.realization.obj (B'.pDivisibleGroup p)
local notation "α" => Δ.pull p k B B' l.inv
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "Φ" => virtualPhi U δ

/-- The frame on the source of the marking, obtained by evaluating the old
covectors after crystalline pullback along the inverse marking. -/
def inverseCovectors : V →+ Module.Dual QW (N).RationalSpace where
  toFun x := (e.η x).comp (α)
  map_zero' := by rw [map_zero, LinearMap.zero_comp]
  map_add' x y := by rw [map_add, LinearMap.add_comp]

/-- Tests on the common object recover the integral crystal of the source
of a marking whenever the source has an integral period basis. -/
theorem integral_of_inverse_tests [IsAlgClosed k] {I : Type} [Fintype I] [DecidableEq I]
    (hdim : HarrisTaylor.PrescribedRelativeDimension E B' n)
    (b : Module.Basis I W (N).X) (π' : End0 B')
    (hb : ∀ i, (N).rationalFrobenius^[d] (b.baseChange QW i) =
      Δ.pull p k B' B' π'.asHom (b.baseChange QW i))
    (hl : comp0 _ _ _ π.asHom l.inv = comp0 _ _ _ l.inv π'.asHom)
    (z : (N).RationalSpace)
    (hz : ∀ x : V, (∀ w : (N).X, e.η x (α (1 ⊗ₜ[W] w)) ∈ (algebraMap W QW).range) →
      e.η x (α z) ∈ (algebraMap W QW).range) : ∃ w : (N).X, z = 1 ⊗ₜ[W] w := by
  let : FiniteDimensional K A := D.finite
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  refine CrystalPeriod.integral_of_period_tests b e.ι (e.inverseCovectors l) ?_ ?_ ?_ ?_ z hz
  · intro x y hxy
    apply e.inj
    apply LinearMap.ext; intro u
    obtain ⟨w, rfl⟩ := (pullEquiv Δ l).symm.surjective u
    exact DFunLike.congr_fun hxy w
  · intro a x
    change (e.η (a • x)).comp (α) = _
    rw [e.smul, LinearMap.smul_comp]
    rfl
  · intro x i
    let u := b.baseChange QW i
    have hF : Function.Semiconj (α) (N).rationalFrobenius (M).rationalFrobenius := by
      intro w
      exact (Δ.realization.rationalMap_intertwines
        (virtualTowerMap p k (X := B) (Y := B') l.inv) w).symm
    have hp : (M).rationalFrobenius^[d] (α u) = Δ.pull p k B B π.asHom (α u) := by
      have h := congrArg (Δ.pull p k B B') hl
      rw [Δ.pull_comp, Δ.pull_comp] at h
      rw [← hF.iterate_right d, show (N).rationalFrobenius^[d] u = _ from hb i]
      exact (DFunLike.congr_fun h u).symm
    have hs (n : ℕ) : e.η ((Φ)^[n] x) ((M).rationalFrobenius^[n] (α u)) =
        (σ)^[n] (e.η x (α u)) := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', e.phi, ih]
    apply (e.fixed _).mpr
    change (σ)^[d] (e.η x (α u)) = e.η x (α u)
    rw [← hs, hp, e.descent]
  · rw [Module.finrank_baseChange, ← Module.finrank_eq_card_basis b, HarrisTaylor.harris_algebra_finrank D]
    exact (Δ.realization.finrank_eq_height _ _ (B'.pDivisibleGroup_hasHeight p hdim)).symm

end VirtualDatum.CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
