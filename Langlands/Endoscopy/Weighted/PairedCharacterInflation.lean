import Langlands.Endoscopy.Weighted.PairedCharacterCohomology
import Langlands.Endoscopy.Weighted.PairedDiagonalLift
import Langlands.Endoscopy.Cover.FiniteWeilMap

/-! # Continuous character cohomology for the two generic actions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction
open scoped ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 16000

namespace CharacterCohomology
open TwistedConjugacy StableOrbit LocalDuality
section
variable {Γ Δ M : Type*} [Group Γ] [Group Δ] [Group M] [TopologicalSpace Δ]
    [MulDistribMulAction Γ M] [MulDistribMulAction Δ M]
    (π : Δ →* Γ) (ha : ∀ g : Δ, ∀ x : M, g • x = π g • x)

private def pull (z : Cocycle Γ M) : Cocycle Δ M :=
  ⟨z.val ∘ π, fun g h => by simp only [Function.comp_apply, map_mul, z.property, ha]⟩

private def inflate (hc : IsLocallyConstant π) : H1 Γ M → LocallyConstantH1 Δ M :=
  Quotient.lift (fun z => lcClass (pull π ha z) (hc.comp z.val)) (by
    rintro z w ⟨a, h⟩
    apply Subtype.ext
    refine Quotient.sound ⟨a, fun g => ?_⟩
    change w.val (π g) = a⁻¹ * z.val (π g) * g • a
    rw [ha, h])

include ha in
private theorem descends [CompactSpace Δ] [IsMulTorsionFree M]
    (z : Cocycle Δ M) (hz : IsLocallyConstant z.val) {g h : Δ} (he : π g = π h) :
    z.val g = z.val h := by
  let f : π.ker →* M := MonoidHom.mk' (fun k => z.val k.val) (by
    intro x y
    change z.val (x.val * y.val) = _
    rw [z.property, ha, show π x.val = 1 from x.property, one_smul])
  have hf : (f.range : Set M).Finite := hz.range_finite.subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩)
  have : Finite f.range := hf.to_subtype
  let k : π.ker := ⟨h⁻¹ * g, by rw [MonoidHom.mem_ker, map_mul, he, map_inv, inv_mul_cancel]⟩
  have hk : z.val k.val = 1 := by
    apply (pow_eq_one_iff_left (Nat.card_pos (α := f.range)).ne').mp
    exact congrArg (fun v : f.range => v.val) (pow_card_eq_one' (x := f.rangeRestrict k))
  calc
    z.val g = z.val (h * k.val) := by simp [k]
    _ = z.val h := by rw [z.property, hk, smul_one, mul_one]

private theorem bijective [CompactSpace Δ] [IsMulTorsionFree M] (hp : Function.Surjective π)
    (hc : IsLocallyConstant π) : Function.Bijective (inflate π ha hc) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ z =>
    induction b using Quotient.inductionOn with | _ w =>
    intro h
    have e : Quotient.mk (cohomologySetoid Δ M) (pull π ha z) = Quotient.mk _ (pull π ha w) :=
      congrArg Subtype.val h
    obtain ⟨m, hm⟩ := Quotient.exact e
    refine Quotient.sound ⟨m, fun g => ?_⟩
    obtain ⟨y, rfl⟩ := hp g
    rw [← ha]
    exact hm y
  · rintro ⟨_, z, hz, rfl⟩
    choose s hs using fun g => hp g
    let b : Γ → M := z.val ∘ s
    have hb (x : Δ) : b (π x) = z.val x := descends π ha z hz (hs _)
    have h (g k : Γ) : b (g * k) = b g * g • b k := by
      obtain ⟨y, rfl⟩ := hp g
      obtain ⟨x, rfl⟩ := hp k
      rw [← map_mul, hb, hb, hb, z.property, ha]
    refine ⟨Quotient.mk _ ⟨b, h⟩, Subtype.ext ?_⟩
    exact congrArg (Quotient.mk _) (show pull π ha ⟨b, h⟩ = z from Subtype.ext (funext hb))
end

/-- First cohomology with locally constant representatives on the acting group. -/
abbrev ContinuousClasses {D : BasedDatum} {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    (ρ : Δ →* D.datum.Aut) :=
  letI := action ρ
  LocallyConstantH1 Δ (Multiplicative D.X)

theorem card_continuous {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Finite Γ] [Group Δ]
    [TopologicalSpace Δ] [CompactSpace Δ] (ρ : Γ →* D.datum.Aut)
    (π : Δ →* Γ) (hp : Function.Surjective π) (hc : IsLocallyConstant π) :
    Nat.card (ContinuousClasses (ρ.comp π)) =
      Nat.card (AddCommGroup.torsion (D.Y ⧸ centerRelations D ρ ∅)) := by
  let _ := action ρ
  let _ := action (ρ.comp π)
  have : HasUniqueDiv D.X := .of_isTorsionFree ℤ _
  have ha : ∀ g : Δ, ∀ x : Multiplicative D.X, g • x = π g • x := fun _ _ => rfl
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective π ha hp hc))).symm.trans (card_classes ρ)

universe v
variable {K N : Type v} [Field K] [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N]

/-- Pull back a finite character action to the absolute Galois group along an embedding. -/
def absolute {D : BasedDatum} (ρ : Gal(N/K) →* D.datum.Aut) (j : N →ₐ[K] SeparableClosure K) :
    Gal(SeparableClosure K/K) →* D.datum.Aut := by
  let _ : Algebra N (SeparableClosure K) := j.toRingHom.toAlgebra
  have : IsScalarTower K N (SeparableClosure K) := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  exact ρ.comp (AlgEquiv.restrictNormalHom N)

theorem card_absolute {D : BasedDatum} (ρ : Gal(N/K) →* D.datum.Aut) (j : N →ₐ[K] SeparableClosure K) :
    Nat.card (ContinuousClasses (absolute ρ j)) =
      Nat.card (AddCommGroup.torsion (D.Y ⧸ centerRelations D ρ ∅)) := by
  let _ : Algebra N (SeparableClosure K) := j.toRingHom.toAlgebra
  have : IsScalarTower K N (SeparableClosure K) := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  apply card_continuous ρ (AlgEquiv.restrictNormalHom N)
    (AlgEquiv.restrictNormalHom_surjective (SeparableClosure K))
  exact (IsLocallyConstant.of_discrete (id : Gal(N/K) → Gal(N/K))).comp_continuous
    (Cover.continuous_restrictNormalHom_of_finiteDimensional K N (SeparableClosure K))
end CharacterCohomology

namespace PairedCut.JointLift
open CharacterCohomology
universe u
variable {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
    {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
    {r : ℕ} [NeZero r] {D : (trivial M.levi₁).DiagonalModel π r}
    {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair} (G : JointLift D x)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A} (hd : LeviDirections ρ.first M.first)
    (he : InvariantFrame ρ.first e)

/-- Both torsion factors of the generic lift are orders of continuous Galois cohomology. -/
theorem character_orders (hp : ψ.LatticeCompatible p)
    (j : G.first.T →ₐ[G.fields.F] SeparableClosure G.fields.F) :
    Nat.card (ContinuousClasses (absolute G.first.lift.descent.datumAction j)) =
      (G.relations₁ hd he).order ∧
    Nat.card (ContinuousClasses (absolute G.second.descent.datumAction j)) =
      (G.relations₂ hd he hp).order :=
  ⟨card_absolute G.first.lift.descent.datumAction j, card_absolute G.second.descent.datumAction j⟩

end PairedCut.JointLift
end Langlands.Endoscopy.Weighted
