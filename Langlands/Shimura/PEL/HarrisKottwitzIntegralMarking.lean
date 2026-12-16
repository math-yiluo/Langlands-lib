import Langlands.Shimura.PEL.HarrisKottwitzMarkingWeil
import Langlands.AbelianScheme.DieudonneLatticeRealizationStatement

/-! # Transport of integral lattice conditions along a rational marking -/

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open scoped TensorProduct

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {P : Prerequisites.{0}} (Δ : VirtualDieudonne p k)
  (B : AbelianScheme (Spec (CommRingCat.of k)))
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)

/-- A rational isomorphism to a fixed abelian variety for which inverse
pullback carries the integral Dieudonné module exactly onto `N`. -/
structure IntegralMarking (N : Submodule W (M).RationalSpace) where
  source : AbelianScheme (Spec (CommRingCat.of k))
  iso : Rationalization.of source ≅ Rationalization.of B
  integral : Set.range (fun w : (Δ.realization.obj (source.pDivisibleGroup p)).X =>
    Δ.pull p k B source iso.inv (1 ⊗ₜ[W] w)) = (N : Set (M).RationalSpace)

namespace IntegralMarking

omit [CharP k p] [PerfectRing k p]

theorem nonempty_of_stable (h : DieudonneLatticeRealizationStatement.{0})
    (N : Submodule W (M).RationalSpace) (hN : Submodule.IsLattice QW N)
    (hF : ∀ z ∈ N, (M).rationalFrobenius z ∈ N)
    (hV : ∀ z ∈ N, (M).rationalVerschiebung z ∈ N) : Nonempty (IntegralMarking Δ B N) := by
  let := Δ.charP
  let := Δ.perfect
  obtain ⟨B',i,hi⟩ := h p k Δ.realization B N hN hF hV
  exact ⟨⟨B',i,hi⟩⟩

variable {Δ B} {N : Submodule (WittVector p k) (Δ.realization.obj (B.pDivisibleGroup p)).RationalSpace}
  (m : IntegralMarking Δ B N)
local notation "A" => m.source
local notation "M'" => Δ.realization.obj ((A).pDivisibleGroup p)
local notation "U" => (pullEquiv Δ m.iso).symm
local notation "I" => Set.range (fun w : (M').X => (1 : QW) ⊗ₜ[W] w)

theorem image : U '' (I) = (N : Set (M).RationalSpace) := by
  rw [← Set.range_comp]
  exact m.integral

theorem integral_iff (z : (M').RationalSpace) :
    U z ∈ N ↔ ∃ w : (M').X, z = 1 ⊗ₜ[W] w := by
  let := Δ.charP
  let := Δ.perfect
  change U z ∈ (N : Set (M).RationalSpace) ↔ _
  rw [← m.image]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,h⟩
    exact ⟨w, (U).injective h.symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩

theorem functional_iff (l : Module.Dual QW (M).RationalSpace) :
    (∀ w : (M').X, l (Δ.pull p k B A m.iso.inv (1 ⊗ₜ[W] w)) ∈ (algebraMap W QW).range) ↔
      ∀ z ∈ N, l z ∈ (algebraMap W QW).range := by
  let := Δ.charP
  let := Δ.perfect
  refine ⟨fun h z hz => ?_, fun h w => h _ ((m.integral_iff _).mpr ⟨w,rfl⟩)⟩
  change z ∈ (N : Set (M).RationalSpace) at hz
  rw [← m.integral] at hz
  obtain ⟨w,rfl⟩ := hz
  exact h w

theorem intertwine (f : Hom0 B B) (g : Hom0 A A)
    (h : comp0 B B A f m.iso.inv = comp0 B A A m.iso.inv g) :
    Function.Semiconj (U) (Δ.pull p k A A g) (Δ.pull p k B B f) := by
  have he := congrArg (Δ.pull p k B A) h
  rw [Δ.pull_comp, Δ.pull_comp] at he
  exact fun z => (DFunLike.congr_fun he z).symm

theorem transport_order (f : Hom0 B B) (g : Hom0 A A)
    (h : comp0 B B A f m.iso.inv = comp0 B A A m.iso.inv g)
    (hf : ∀ z ∈ N, Δ.pull p k B B f z ∈ N) (w : (M').X) :
    ∃ z : (M').X, Δ.pull p k A A g (1 ⊗ₜ[W] w) = 1 ⊗ₜ[W] z := by
  rw [← m.integral_iff, m.intertwine f g h _]
  exact hf _ ((m.integral_iff _).mpr ⟨w,rfl⟩)

theorem transport_period (d : ℕ) (f : Hom0 B B) (g : Hom0 A A)
    (h : comp0 B B A f m.iso.inv = comp0 B A A m.iso.inv g)
    (hp : (M).rationalFrobenius^[d] '' (N : Set (M).RationalSpace) =
      Δ.pull p k B B f '' (N : Set (M).RationalSpace)) :
    (M').rationalFrobenius^[d] '' (I) = Δ.pull p k A A g '' (I) := by
  let := Δ.charP
  let := Δ.perfect
  have hF : Function.Semiconj (U) (M').rationalFrobenius (M).rationalFrobenius := by
    intro z
    exact (Δ.realization.rationalMap_intertwines
      (virtualTowerMap p k (X := B) (Y := A) m.iso.inv) z).symm
  apply (U).injective.image_injective
  rw [Set.image_image, Set.image_image, funext (hF.iterate_right d), funext (m.intertwine f g h)]
  rw [← m.image, Set.image_image, Set.image_image] at hp
  exact hp

/-- Perfection on the prescribed lattice implies perfection on the integral
module of the source for the pulled-back rational form. -/
theorem transport_perfect (Y : DualWitness B) (Y' : DualWitness A)
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (i' : (Y'.dual P).pDivisibleGroup p ≅ ((A).pDivisibleGroup p).dual Δ.exactness)
    (hi : IsWeilDual (P := P) B Y Δ i) (hi' : IsWeilDual (P := P) A Y' Δ i')
    (μ : Hom0 B (Y.dual P))
    (hμ : ∀ l : Module.Dual QW (M).RationalSpace,
      (∀ z ∈ N, l z ∈ (algebraMap W QW).range) ↔ frameOperator i μ l ∈ N)
    (l : Module.Dual QW (M').RationalSpace) :
    (∀ w : (M').X, l (1 ⊗ₜ[W] w) ∈ (algebraMap W QW).range) ↔
    ∃ w : (M').X, frameOperator i' (Y'.rationalPullback P Y m.iso.hom μ) l = 1 ⊗ₜ[W] w := by
  obtain ⟨u,rfl⟩ := (U).dualMap.surjective l
  rw [← m.integral_iff, pullEquiv_frameOperator i' i hi' hi m.iso μ, ← hμ]
  exact m.functional_iff u

end IntegralMarking
end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
