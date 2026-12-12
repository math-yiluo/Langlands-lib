import Langlands.Algebra.EnvelopingRadialReduction
import Langlands.Representation.RealReductive.ChamberRadialRoots
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # The enveloping algebra on the open positive chamber -/

noncomputable section

open Langlands.Algebra.UniversalEnveloping Langlands.Shimura
open scoped TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Real compact generators viewed in the complexified Lie algebra. -/
def RealReductiveGroup.compactRadialGenerators (R : RealReductiveGroup 𝔸 G) :
    Set R.complexLieAlgebra :=
  Set.range fun X : R.realKAlgebra => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))
local notation "Ω" => Subtype (fun H : P.splitPart => H ∈ P.openPositiveChamber)
local notation "Q" => P.simpleRestrictedRoots → ℂ

/-- Scalar functions on the open chamber represented by functions of the
simple-root exponentials that are complex differentiable on `s`. -/
def chamberRadialCoefficientsOn (s : Set Q) : Subalgebra ℂ (Ω → ℂ) where
  carrier := {f | ∃ b : Q → ℂ, DifferentiableOn ℂ b s ∧
    f = fun H => b (P.simpleRootExponential H.1)}
  add_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨b + c, hb.add hc, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨b * c, hb.mul hc, rfl⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, differentiableOn_const c, rfl⟩
  zero_mem' := ⟨fun _ => 0, differentiableOn_const 0, rfl⟩
  one_mem' := ⟨fun _ => 1, differentiableOn_const 1, rfl⟩

/-- Scalar functions on the open chamber that extend holomorphically to the unit
polydisc in the simple-root exponentials. -/
def chamberRadialCoefficients : Subalgebra ℂ (Ω → ℂ) :=
  P.chamberRadialCoefficientsOn {z | ‖z‖ < 1}

/-- A real root vector viewed in the ambient Lie algebra. -/
def rootLieMap (α : Module.Dual ℝ P.splitPart) : P.rootSpace α →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion fun _ h => (P.mem_rootSpace.mp h).1

/-- Real root generators for the positive roots, viewed in the complexification. -/
def positiveRadialGenerators : Set R.complexLieAlgebra :=
  {Z | ∃ α : P.positiveRoots, ∃ X : P.rootSpace α.val,
    (1 : ℂ) ⊗ₜ[ℝ] P.rootLieMap α.val X = Z}

/-- Real split generators viewed in the complexified Lie algebra. -/
def splitRadialGenerators : Set R.complexLieAlgebra :=
  Set.range fun H : P.splitPart => (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H

theorem span_radialGenerators_eq_top (hP : P.IsMinimal) :
    Submodule.span ℂ
      (P.positiveRadialGenerators ∪ P.splitRadialGenerators ∪ R.compactRadialGenerators) = ⊤ := by
  let S := Submodule.span ℂ
    (P.positiveRadialGenerators ∪ P.splitRadialGenerators ∪ R.compactRadialGenerators)
  let j : R.lieAlgebra →ₗ[ℝ] R.complexLieAlgebra :=
    TensorProduct.mk ℝ ℂ R.lieAlgebra (1 : ℂ)
  let T := (S.restrictScalars ℝ).comap j
  have hnil : P.nilradical ≤ T.map R.lieAlgebra.toSubmodule.subtype := by
    refine iSup₂_le fun α ha X hX => ?_
    exact ⟨P.rootLieMap α ⟨X, hX⟩,
      Submodule.subset_span (Or.inl (Or.inl ⟨⟨α, ha⟩, ⟨X, hX⟩, rfl⟩)), rfl⟩
  have hreal (W : R.lieAlgebra) : j W ∈ S := by
    obtain ⟨Z, hZ, H, hH, N, hN, hw⟩ := P.exists_eq_add_add hP W
    rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hZ
    obtain ⟨V, hV, rfl⟩ := hZ
    obtain ⟨X, hX, rfl⟩ := hnil hN
    have he : W = V + P.splitLieMap ⟨H, hH⟩ + X := Subtype.ext hw
    rw [he, map_add, map_add]
    exact S.add_mem (S.add_mem
      (Submodule.subset_span (Or.inr ⟨⟨V, hV⟩, rfl⟩))
      (Submodule.subset_span (Or.inl (Or.inr ⟨⟨H, hH⟩, rfl⟩)))) hX
  change S = ⊤
  apply top_unique
  intro W hW
  clear hW
  induction W using TensorProduct.inductionOn with
  | tmul c W =>
    have hm := S.smul_mem c (hreal W)
    change c • ((1 : ℂ) ⊗ₜ[ℝ] W) ∈ S at hm
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hm
  | add X Y hX hY => exact S.add_mem hX hY

/-- The pointwise enveloping automorphism used on the first compact block. -/
def chamberRadialAdjoint (H : Ω) : AlgEquiv ℂ U U :=
  R.envelopingAdjoint (P.splitPartExp (-H.1) : G)

private theorem tmul_real_smul (t : ℝ) (Z : R.lieAlgebra) :
    (1 : ℂ) ⊗ₜ[ℝ] (t • Z) = (t : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
    Complex.real_smul, smul_eq_mul]

theorem hasRadialGeneratorReductionOn {s : Set Q} (hs : s ⊆ P.radialRootRegularDomain) :
    HasRadialGeneratorReduction ℂ R.complexLieAlgebra P.chamberRadialAdjoint
      (P.chamberRadialCoefficientsOn s) R.compactRadialGenerators P.positiveRadialGenerators := by
  rintro _ ⟨α, X, rfl⟩
  let V := (P.compactRootDirection X : R.lieAlgebra)
  let q : P.chamberRadialCoefficientsOn s :=
    ⟨fun H => P.radialRootMonomial α (P.simpleRootExponential H.1),
      ⟨_, (P.differentiable_radialRootMonomial α).differentiableOn, rfl⟩⟩
  let b : P.chamberRadialCoefficientsOn s :=
    ⟨fun H => P.radialRootInverse α (P.simpleRootExponential H.1),
      ⟨_, (P.differentiableOn_radialRootInverse_regularDomain α).mono hs, rfl⟩⟩
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] V, ⟨P.compactRootDirection X, rfl⟩, -(b * q), b, fun H => ?_⟩
  let a := (P.splitPartExp (-H.1) : G)
  let t := Real.exp (-α.val H.1)
  let d := (1 - t ^ 2)⁻¹
  have hq : q.val H = (t : ℂ) := P.radialRootMonomial_simpleRootExponential α H.1
  have hb : b.val H = (d : ℂ) := by
    change (1 - q.val H ^ 2)⁻¹ = (d : ℂ)
    rw [hq]
    simp only [d, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hreal : P.rootLieMap α.val X = d • (V - t • R.adjoint a V) := by
    have he := P.rootVector_eq_compact_directions H.2 α X
    change (X : 𝔸) = d • ((V : 𝔸) - t • R.ad a V) at he
    apply Subtype.ext
    change (X : 𝔸) = d • ((V : 𝔸) - t • (R.adjoint a V : 𝔸))
    simpa only [R.coe_adjoint_apply, R.ad_apply] using he
  change gen ((1 : ℂ) ⊗ₜ[ℝ] P.rootLieMap α.val X) =
    (-(b.val H * q.val H)) • R.envelopingAdjoint a (gen ((1 : ℂ) ⊗ₜ[ℝ] V)) +
      b.val H • gen ((1 : ℂ) ⊗ₜ[ℝ] V)
  rw [hq, hb, R.envelopingAdjoint_ι, R.complexAdjoint_tmul, hreal, tmul_real_smul,
    TensorProduct.tmul_sub, tmul_real_smul, map_smul, map_sub, map_smul, smul_sub,
    smul_smul, sub_eq_add_neg, neg_smul, add_comm]

theorem hasRadialGeneratorReduction :
    HasRadialGeneratorReduction ℂ R.complexLieAlgebra P.chamberRadialAdjoint
      P.chamberRadialCoefficients R.compactRadialGenerators P.positiveRadialGenerators :=
  P.hasRadialGeneratorReductionOn P.unitPolydisc_subset_radialRootRegularDomain

/-- Radial words with given total and split degree bounds and coefficients
represented by complex differentiable functions on `s`. -/
def chamberRadialFiltrationOn (s : Set Q) (n d : ℕ) : Submodule ℂ (Ω → U) :=
  radialWordFiltration ℂ R.complexLieAlgebra P.chamberRadialAdjoint
    (P.chamberRadialCoefficientsOn s) P.splitRadialGenerators R.compactRadialGenerators n d

/-- Radial words on the chamber with given total and split degree bounds and
coefficients holomorphic on the unit polydisc. -/
def chamberRadialFiltration (n s : ℕ) : Submodule ℂ (Ω → U) :=
  P.chamberRadialFiltrationOn {z | ‖z‖ < 1} n s

theorem constant_mem_chamberRadialFiltrationOn {s : Set Q}
    (hs : s ⊆ P.radialRootRegularDomain) (hP : P.IsMinimal) {d : ℕ} {Y : U}
    (hY : Y ∈ degreeFiltration ℂ R.complexLieAlgebra d) :
    (fun _ : Ω => Y) ∈ P.chamberRadialFiltrationOn s d d :=
  degreeFiltration_le_comap_radialWordFiltration ℂ R.complexLieAlgebra P.chamberRadialAdjoint
    (P.chamberRadialCoefficientsOn s) P.splitRadialGenerators R.compactRadialGenerators
    P.positiveRadialGenerators (P.span_radialGenerators_eq_top hP) (P.hasRadialGeneratorReductionOn hs)
    d hY

theorem constant_mem_chamberRadialFiltration (hP : P.IsMinimal) {d : ℕ} {Y : U}
    (hY : Y ∈ degreeFiltration ℂ R.complexLieAlgebra d) :
    (fun _ : Ω => Y) ∈ P.chamberRadialFiltration d d :=
  P.constant_mem_chamberRadialFiltrationOn P.unitPolydisc_subset_radialRootRegularDomain hP hY

theorem constant_root_mul_mem_chamberRadialFiltrationOn {s : Set Q}
    (hs : s ⊆ P.radialRootRegularDomain) (hP : P.IsMinimal) {d : ℕ} {x : R.complexLieAlgebra}
    (hx : x ∈ P.positiveRadialGenerators) {Y : U} (hY : Y ∈ degreeFiltration ℂ R.complexLieAlgebra d) :
    (fun _ : Ω => gen x * Y) ∈ P.chamberRadialFiltrationOn s (d + 1) d :=
  constant_root_mul_mem_radialWordFiltration ℂ R.complexLieAlgebra P.chamberRadialAdjoint
    (P.chamberRadialCoefficientsOn s) P.splitRadialGenerators R.compactRadialGenerators
    P.positiveRadialGenerators (P.hasRadialGeneratorReductionOn hs)
    (fun _ hY => P.constant_mem_chamberRadialFiltrationOn hs hP hY) hx hY

theorem constant_root_mul_mem_chamberRadialFiltration (hP : P.IsMinimal) {d : ℕ} {x : R.complexLieAlgebra}
    (hx : x ∈ P.positiveRadialGenerators) {Y : U} (hY : Y ∈ degreeFiltration ℂ R.complexLieAlgebra d) :
    (fun _ : Ω => gen x * Y) ∈ P.chamberRadialFiltration (d + 1) d :=
  P.constant_root_mul_mem_chamberRadialFiltrationOn
    P.unitPolydisc_subset_radialRootRegularDomain hP hx hY

end ParabolicPair
end Langlands.RealReductive
