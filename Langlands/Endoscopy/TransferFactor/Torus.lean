import Langlands.Endoscopy.TransferFactor.DeltaIIITwo
import Langlands.Endoscopy.TransferFactor.SplittingInvariant
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Ordinary transfer on a torus

The empty root system on the geometric lattices and the comparison of the
Weil sections for the torus case of Langlands–Shelstad §§3.2–3.7.
-/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.LocalDuality
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
namespace Langlands.Endoscopy.TransferFactor
namespace TorusCase

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- The rootless integral pairing on the actual geometric lattices. -/
def pairing : RootPairing Empty ℤ (splitCharacters F K a.torus) (a.lattice K) where
  toLinearMap := latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
  isPerfPair_toLinearMap := (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := K) a.torus a.isMaximal.1).isPerfPair_latticePairing
  root := ⟨Empty.elim, fun i => i.elim⟩
  coroot := ⟨Empty.elim, fun i => i.elim⟩
  root_coroot_two := fun i => i.elim
  reflectionPerm := Empty.elim
  reflectionPerm_root := fun i => i.elim
  reflectionPerm_coroot := fun i => i.elim

/-- The unique choice of simple roots for the empty system. -/
def base : (pairing F K a).Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := fun i => i.elim
  coroot_mem_or_neg_mem := fun i => i.elim

/-- The root subgroup family of a dual torus. -/
def rootHom (n : ℕ) : Empty → Multiplicative ℂ →* ComplexGL n := Empty.elim

/-- The ordinary five-term product evaluated using characters of the fixed
points in the dual of the simply connected preimage torus. -/
def PairingProduct {Γ Y : Type u} [Group Γ] [AddCommGroup Y] (ρ : Representation ℤ Γ Y)
    (s : Multiplicative Y →* ℂˣ) (dII : ℂ) (dIII₂ : ℂˣ) (dIV : ℝ) (value : ℂˣ) : Prop :=
  ∀ (κ : fixedDual ρ), κ.val = s → ∀ eI eIII : fixedDual ρ →* ℂˣ,
    (eI κ : ℂ) * dII * (eIII κ : ℂ)⁻¹ * dIII₂ * dIV = (value : ℂ)

end TorusCase

open TorusCase in
/-- The Weil coordinate of `ξ` is a cocycle and gives the entire ordinary
transfer factor. The last assertion uses the nonarchimedean local duality
setting of `deltaI` and `deltaIIIOne`. -/
def TorusTransferStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G), IsTorus G →
    ∀ {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
      {z : W → ComplexGL L.n} (D : EndoscopicDatum L z) (q : W →* (K ≃ₐ[F] K))
      (j : (Multiplicative (a.lattice K) →* ℂˣ) →* ComplexGL L.n)
      (s₀ sH : W → ComplexGL L.n),
    let P := pairing F K a
    let b := base F K a
    let x := rootHom L.n
    let ρX := characterLattice.galoisRepresentation F K a.torus
    let ρY := cocharacterLattice.galoisRepresentation F K a.torus
    IsDualSplitting L.group P b j x s₀ → IsDualSplitting D.group P b j x sH →
    (∀ w t, s₀ w * j t * (s₀ w)⁻¹ = j (dualAct q ρY w t)) →
    (∀ w t, sH w * j t * (sH w)⁻¹ = j (dualAct q ρY w t)) →
    rootSet K a.inclusion = ∅ ∧ (∀ sT, scRestriction F K a sT = 1) ∧
    ∃ c : W → Multiplicative (a.lattice K) →* ℂˣ,
      (∀ w, sH w = j (c w) * s₀ w) ∧
      (∀ c', (∀ w, sH w = j (c' w) * s₀ w) → c' = c) ∧ IsDualCocycle q ρY c ∧
      ∀ (pair : (W → Multiplicative (a.lattice K) →* ℂˣ) → Lie.AffinePoints a.torus.toGrp F →* ℂˣ),
      IsTorusPairing q ρY pair →
      ∀ (γT : Lie.AffinePoints a.torus.toGrp F) (vF : AbsoluteValue F ℝ)
        (aData : splitCharacters F K a.torus → Kˣ) (χ : splitCharacters F K a.torus → Kˣ → ℂˣ)
        (χW : splitCharacters F K a.torus → W → ℂˣ),
      let dII := deltaIIOf K a.inclusion a.inclusion (𝟙 a.torus) aData χ γT
      let dIII₂ := deltaIIITwo D P b P b ρX ρY q pair γT χW j x x s₀ sH
      let dIV := deltaIVOf K vF a.inclusion a.inclusion (𝟙 a.torus) γT
      dII = 1 ∧ dIV = 1 ∧
      IsDeltaIIITwoValue D P b P b ρX ρY q pair γT χW j x x s₀ sH (pair c γT) ∧
      dIII₂ = pair c γT ∧
      (∀ sT, PairingProduct (torusAction F K a.scTorus) (scRestriction F K a sT)
        dII dIII₂ dIV (pair c γT)) ∧
      ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
        [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
        (d : GaloisPinningData F K a.cover) (sT : Multiplicative (a.lattice K) →* ℂˣ),
      let dI := deltaI F K a d aData sT
      let dIII₁ := deltaIIIOne F K a (torusPoints F F a γT) γT sT
      dI = 1 ∧ dIII₁ = 1 ∧ (dI : ℂ) * dII * dIII₁ * dIII₂ * dIV = (pair c γT : ℂ)

end Langlands.Endoscopy.TransferFactor
