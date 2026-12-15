import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAway
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePrimeActionProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCentralizerProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLocalEndProof
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof

/-! # Local splitting by virtual Tate comparison -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open Langlands.AbelianVariety
open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

set_option maxHeartbeats 800000 in
private theorem virtualTateChart {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M] (ρ : M →ₐ[ℚ] End0 X.abelian)
    (g : M) (hg : ρ g = X.frobenius) (ℓ : ℕ) [Fact ℓ.Prime] (hne : ℓ ≠ p)
    (d : ℕ) (hd : X.abelian.HasRelativeDimension d) :
    let C := Subalgebra.centralizer ℚ (Set.range ρ)
    let T := Over.mk (𝟙 (Spec (.of (LocalResidueClosure v.1))))
    let V := Rational X.abelian T ℓ
    FiniteDimensional ℚ_[ℓ] V ∧ Module.finrank ℚ_[ℓ] V = 2 * d ∧
      ∃ F : ℚ_[ℓ] ⊗[ℚ] C →ₐ[ℚ_[ℓ]] Module.End ℚ_[ℓ] V, Function.Injective F ∧
        (∀ (a : ℚ_[ℓ]) (c : C), F (a ⊗ₜ[ℚ] c) = a • rationalEndAction T ℓ X.abelian c.val) ∧
        ∀ y, (∀ a, Commute (rationalEndAction T ℓ X.abelian (ρ a)) y) → y ∈ F.range := by
  let κ := LocalResidueClosure v.1
  let k₀ := ResidueField (CMIntegralTraitRing v.1)
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k₀
  let T := Over.mk (𝟙 (Spec (.of κ)))
  let V := Rational X.abelian T ℓ
  have fin : FiniteDimensional ℚ_[ℓ] V ∧ Module.finrank ℚ_[ℓ] V = 2 * d := by
    have hℓ : (ℓ : κ) ≠ 0 := by
      intro h
      exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
        ((CharP.cast_eq_zero_iff κ p ℓ).mp h)).symm
    have hu : IsUnit (ℓ : Γ(Spec (CommRingCat.of κ), ⊤)) := by
      let f : κ →+* Γ(Spec (CommRingCat.of κ), ⊤) := (Scheme.ΓSpecIso (.of κ)).inv.hom
      rw [← map_natCast f ℓ]
      exact (isUnit_iff_ne_zero.mpr hℓ).map f
    exact (geometricPrimeAdicRank _ X.abelian d hd ℓ hu κ (𝟙 _)).2
  let ψ := AlgHom.liftEquiv ℚ ℚ_[ℓ] (End0 X.abelian) (Module.End ℚ_[ℓ] V)
    (rationalEndAction T ℓ X.abelian)
  obtain ⟨inj, full⟩ := virtualTwistTate X ℓ hne
  obtain ⟨e, he⟩ := virtualFieldCentralizer ρ g ψ inj (by
    intro y hy
    apply full
    simpa only [hg, ψ, AlgHom.liftEquiv_tmul, one_smul] using hy)
  let D := Subalgebra.centralizer ℚ_[ℓ] (Set.range fun a => ψ (1 ⊗ₜ[ℚ] ρ a))
  let F := D.val.comp e.toAlgHom
  refine ⟨fin.1, fin.2, F, fun _ _ h => e.injective (Subtype.ext h), fun a c => he a c, ?_⟩
  intro y hy
  have mem : y ∈ D := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    simpa only [ψ, AlgHom.liftEquiv_tmul, one_smul] using (hy a).eq
  exact ⟨e.symm ⟨y, mem⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, mem⟩)⟩

set_option maxHeartbeats 800000 in
theorem virtualAwaySplitting {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M] (ρ : M →ₐ[ℚ] End0 X.abelian)
    (g : M) : VirtualAwaySplittingStatement X ρ g := by
  intro hg
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  let j : M →ₐ[ℚ] C := ρ.codRestrict C fun a => by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  let alg : Algebra M C := j.toRingHom.toAlgebra' fun a c => by
    apply Subtype.ext
    have h := c.property
    rw [Subalgebra.mem_centralizer_iff] at h
    exact h _ ⟨a, rfl⟩
  have tower : IsScalarTower ℚ M C := IsScalarTower.of_algebraMap_eq fun q => (j.commutes q).symm
  refine ⟨alg, tower, fun _ => rfl, ?_⟩
  intro ℓ _ hne W _ _ _
  have : ConnectedSpace X.abelian.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton X.abelian.X.hom
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ X.abelian.X.hom inferInstance inferInstance
  obtain ⟨fin, _, F, hi, he, full⟩ := virtualTateChart X ρ g hg ℓ hne d hd
  apply virtualLocalEnd (M := M) F W hi
  intro y hy
  apply full y
  intro a
  have ha := hy a
  rw [he, one_smul] at ha
  exact ha

end Langlands.Shimura.PEL.KottwitzPointCount
