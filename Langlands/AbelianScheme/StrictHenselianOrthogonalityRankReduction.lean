import Langlands.AbelianScheme.StrictHenselianOrthogonalityRankStatement
import Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement
import Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveStatement
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.LinearAlgebra.AugmentationSubmoduleRank

/-! # The rank inequality of the orthogonality theorem from its kernel form -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- The surjectivity of `ℓ`-adic Tate module maps of Chevalley quotients
(`ChevalleyQuotientTateSurjectiveStatement`) and the kernel form of the orthogonality
theorem (`StrictHenselianOrthogonalityKernelStatement`) imply the rank inequality of the
orthogonality theorem (`StrictHenselianOrthogonalityRankStatement`), at the same universe. -/
def StrictHenselianOrthogonalityRankReductionStatement : Prop :=
  ChevalleyQuotientTateSurjectiveStatement.{u} →
    StrictHenselianOrthogonalityKernelStatement.{u} →
      StrictHenselianOrthogonalityRankStatement.{u}

/-- Proof of `StrictHenselianOrthogonalityRankReductionStatement`: the specialization
isomorphism followed by the rational Tate map of `q` is a surjection from `V` onto a space of
dimension `2 a` that vanishes on `V ∩ I`. -/
theorem strictHenselianOrthogonalityRankReduction :
    StrictHenselianOrthogonalityRankReductionStatement.{u} := by
  intro hsurj hker W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ J i hi B a ha q hqs hqsurj hks hka hkc
    Ω _ _ s hu
  -- `ℓ` is nonzero in the algebraically closed residue field.
  have hℓk : (ℓ : AlgebraicClosure (ResidueField W)) ≠ 0 := by
    have h := (hℓ.map (residue W)).map
      (algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W)))
    simp only [map_natCast] at h
    exact h.ne_zero
  have hℓB : IsUnit ((ℓ : ℕ) :
      Γ(Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))), ⊤)) := by
    simpa using (Ne.isUnit hℓk).map
      (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure (ResidueField W)))).inv.hom
  have hℓL : IsUnit ((ℓ : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)) := by
    simpa using hu 1
  -- The rational Tate module of `A` at `s` is finite dimensional.
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  have hA := Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hℓL Ω s
  have : FiniteDimensional ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) := hA.2.1
  -- The rational Tate module of `B` has dimension `2 a`.
  have hB := Tate.PrimeAdic.geometricPrimeAdicRank _ B a ha ℓ hℓB
    (AlgebraicClosure (ResidueField W)) (𝟙 _)
  -- The surjection `V → V_ℓ(B)`.
  let π := (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom q)).comp
    (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).toLinearMap
  have hmap : Function.Surjective (GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom q)) :=
    hsurj _ ℓ hℓk J B q hqs hqsurj hks hka hkc
  have hπ : Function.Surjective π := by
    have h1 : Function.Surjective (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
        (CommGroupScheme.groupHom q)) := by
      change Function.Surjective ((GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) ℓ
        (CommGroupScheme.groupHom q)).baseChange ℚ_[ℓ])
      rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_surjective _ hmap
    exact h1.comp (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).surjective
  have key := LinearAlgebra.finrank_inf_add_finrank_le_of_vanishing
    (V := Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu)
    (I := ⨆ g : FundamentalGroup s (geometricFiberFinite s),
      LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
        (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1))
    π hπ (fun v hv => hker W L A N ℓ hℓ J i hi B q Ω s hu v hv)
  rw [hB.2.2] at key
  rw [add_comm]
  exact key

end Langlands.AbelianScheme
