import Langlands.Stabilization.Geometric.Descent.GermTransport
import Langlands.Stabilization.Geometric.AdmissibleTests
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Changing the normalization of invariant distributions -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S}

attribute [local instance] GeometricTests.partTopology

namespace DistributionBasis

variable (D : DistributionBasis ζ S T) (w : D.Γ → ℂˣ)

/-- Change the scale of each invariant vector, preserving the endoscopic basis. -/
def rescale : DistributionBasis ζ S T where
  stablyNull := D.stablyNull
  U := D.U
  gamma := D.gamma
  delta := D.delta
  A p := (D.A p).unitsSMul (fun i => w ⟨p, i⟩)
  B := D.B
  semisimple := D.semisimple
  liesOver := D.liesOver
  supported g := by
    obtain ⟨s, hs, hc, hv⟩ := D.supported g
    refine ⟨s, hs, hc, fun f hf => ?_⟩
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul_of_tower,
      LinearMap.smul_apply, hv f hf, smul_zero]
  orbital := D.orbital
  orbitalPart := D.orbitalPart
  orbitalSupport c f hf := by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul_of_tower,
      LinearMap.smul_apply, D.orbitalSupport c f hf, smul_zero]

theorem rescale_invariant (g : D.Γ) :
    (D.rescale w).invariant g = (w g : ℂ) • D.invariant g := by
  unfold invariant rescale
  rw [Module.Basis.unitsSMul_apply]
  rfl

theorem rescale_repr (p : ζ.Part S) (x : D.U p) (i : D.gamma p) :
    ((D.rescale w).A p).repr x i = ((w ⟨p,i⟩)⁻¹ : ℂˣ).val * (D.A p).repr x i :=
  Module.Basis.repr_unitsSMul (D.A p) (fun a => w ⟨p,a⟩) x i

theorem rescale_transfer (δ : D.ΔE) (g : D.Γ) :
    (D.rescale w).transfer δ g = ((w g)⁻¹ : ℂˣ).val * D.transfer δ g := by
  by_cases h : g ∈ Set.range (Function.Embedding.sigmaMk (β := D.gamma) δ.1)
  · obtain ⟨i, rfl⟩ := h
    unfold transfer
    erw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
    exact D.rescale_repr w _ _ _
  · unfold transfer
    erw [Finsupp.embDomain_of_notMem_range _ _ _ h, Finsupp.embDomain_of_notMem_range _ _ _ h,
      mul_zero]

theorem rescale_inverse (g : D.Γ) (δ : D.ΔE) :
    (D.rescale w).inverse g δ = (w g : ℂ) * D.inverse g δ := by
  by_cases h : δ ∈ Set.range (Function.Embedding.sigmaMk (β := D.delta) g.1)
  · obtain ⟨i, rfl⟩ := h
    unfold inverse
    erw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
    change (D.B g.1).repr (((D.A g.1).unitsSMul (fun i => w ⟨g.1,i⟩)) g.2) i = _
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · unfold inverse
    erw [Finsupp.embDomain_of_notMem_range _ _ _ h, Finsupp.embDomain_of_notMem_range _ _ _ h,
      mul_zero]

theorem rescale_transfer_support (δ : D.ΔE) :
    ((D.rescale w).transfer δ).support = (D.transfer δ).support := by
  ext g
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, rescale_transfer]
  exact ⟨fun h he => h (by erw [he, mul_zero]), mul_ne_zero ((w g)⁻¹).ne_zero⟩

theorem rescale_admissibleΔE (δ : D.ΔE) :
    (D.rescale w).admissibleΔE δ ↔ D.admissibleΔE δ := by
  unfold admissibleΔE semisimplePart
  rw [rescale_transfer_support]
  rfl

theorem rescale_ratio {j : G.Indices S} {x : Z.domain S j} {m : OrbitalLift.QuotientMeasure x}
    {c : ζ.OrbitalClass S} {a : ℂˣ} (ha : D.OrbitalRatio c m a) :
    (D.rescale w).OrbitalRatio c m (a * (w (D.orbital c))⁻¹) := by
  refine ⟨ha.represents, ha.integrable, fun f => ?_⟩
  rw [ha.value_eq, rescale_invariant, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  change _ = ((a * (w (D.orbital c))⁻¹ * w (D.orbital c) : ℂˣ) : ℂ) * _
  rw [inv_mul_cancel_right]
  rfl

/-- The scalars are trivial on every ordinary member of each regular stable class. -/
def FixesRegular : Prop :=
  ∀ δ : ζ.RegularStableClass S, ∀ c ∈ δ.orbits, w (D.orbital c) = 1

variable {D w} (hw : D.FixesRegular w)

include hw in
theorem FixesRegular.invariant (δ : ζ.RegularStableClass S) (c : ζ.OrbitalClass S)
    (hc : c ∈ δ.orbits) :
    (D.rescale w).invariant (D.orbital c) = D.invariant (D.orbital c) := by
  rw [rescale_invariant, hw δ c hc, Units.val_one, one_smul]

/-- The original quotient measures and common ratios still work on the regular set. -/
def FixesRegular.normalization (hw : D.FixesRegular w) (N : D.RegularNormalization) :
    (D.rescale w).RegularNormalization where
  lifts := N.lifts
  integrable := N.integrable
  null := N.null
  ratio δ k hk δ' e h₁ h₂ h₃ := by
    obtain ⟨a, ha⟩ := N.ratio δ k hk δ' e h₁ h₂ h₃
    refine ⟨a, fun c f => ?_⟩
    exact (ha c f).trans (congrArg (fun z => (a : ℂ) * z)
      (LinearMap.congr_fun (hw.invariant δ' _ (e c).property) f).symm)

end DistributionBasis

namespace Descent

variable {D : DistributionBasis ζ S T} {w : D.Γ → ℂˣ}

theorem RegularPoint.rescale_form {p : G.Points S} (a : RegularPoint ζ p)
    (hw : D.FixesRegular w) (kind : OrbitalKind) :
    a.form (D.rescale w) kind = a.form D kind := by
  cases kind with
  | ordinary => exact hw.invariant a.stable _ a.orbit.property
  | stable =>
    unfold form DistributionBasis.regularStableSum
    exact Finset.sum_congr rfl fun c hc => hw.invariant a.stable c hc

namespace JordanSlice

variable {j : G.Indices S} {k : H.Indices S} {q : GlobalCentralExtension G Q}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {d : LocalDescendant q x k}
    {W : GlobalCentralTorus H} {ω : W.Character} {χ : q.globalKernel.Character}
    {V : GeometricTests χ S} {U : GeometricTests ω S}
    {A : DistributionBasis χ S V} {B : DistributionBasis ω S U}
    {v : A.Γ → ℂˣ} {J : JordanSlice d χ ω} {kind : OrbitalKind}

theorem rescale_ambient (hv : A.FixesRegular v) (f : V.space) :
    J.ambientGerm (A.rescale v) kind f = J.ambientGerm A kind f := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun a => LinearMap.congr_fun (a.ambient.rescale_form hv kind) f

theorem rescale_matches (hv : A.FixesRegular v) (f : V.space) (t : U.space) :
    J.Matches (A.rescale v) B kind f t ↔ J.Matches A B kind f t := by
  unfold Matches
  rw [rescale_ambient hv]

/-- Keep the matching of tests and the regular measures during a singular change of scale. -/
def GermTransport.rescale (R : J.GermTransport A B kind) (hv : A.FixesRegular v) :
    J.GermTransport (A.rescale v) B kind where
  sampled := R.sampled
  ambient := hv.normalization R.ambient
  descendant := R.descendant
  detects := R.detects
  descend f := by
    obtain ⟨t, ht⟩ := R.descend f
    exact ⟨t, (rescale_matches hv f t).mpr ht⟩
  lift t := by
    obtain ⟨f, hf⟩ := R.lift t
    exact ⟨f, (rescale_matches hv f t).mpr hf⟩

theorem GermTransport.rescale_transport (R : J.GermTransport A B kind)
    (hv : A.FixesRegular v) {E : U.space →ₗ[ℂ] ℂ} (hE : E ∈ coordinates B kind k) :
    (R.rescale hv).transport hE = R.transport hE := by
  apply LinearMap.ext
  intro f
  obtain ⟨t, ht⟩ := R.exists_test f
  exact ((R.rescale hv).transport_eval hE ((rescale_ambient hv f).trans ht)).trans
    (R.transport_eval hE ht).symm

end JordanSlice
end Descent
end Langlands.Stabilization.Geometric
