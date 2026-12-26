import Langlands.Stabilization.Geometric.TorusRegularClasses
import Langlands.Stabilization.Geometric.TorusLeviTrace

/-! # Normalized orbital values determine the test function on a torus -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {i : G.Index} (ht : IsTorus (G.component i).G) (hG : Subsingleton G.Index)

attribute [local instance] GeometricTests.partTopology

include ht hG

theorem OrbitalLift.torus_value {j : G.Indices V} {x : Z.domain V j}
    (m : OrbitalLift.QuotientMeasure x) (f : T.space) :
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
    OrbitalLift.value m f = (m.ν.real Set.univ : ℂ) * f.val ⟨j, x⟩ := by
  let _ := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
  have he : twistedOrbitFunction (MonoidHom.id _) x (fun y => f.val ⟨j, y⟩) =
      fun _ => f.val ⟨j, x⟩ := by
    funext q
    refine Quotient.inductionOn q ?_
    intro g
    have hc : g⁻¹ * x = x * g⁻¹ := Subtype.ext
      (GlobalKGroup.commute_of_torus ht hG (g⁻¹).val x.val).eq
    change f.val ⟨j, g⁻¹ * x * g⟩ = _
    rw [hc, inv_mul_cancel_right]
  unfold OrbitalLift.value orbitalIntegral twistedOrbitalIntegral
  rw [he, integral_const, Complex.real_smul]

theorem GeometricTests.torus_translate {j l : G.Indices V} {x : Z.domain V j} {y : Z.domain V l}
    (hy : (⟨l, y.val⟩ : G.Points V) ∈ Z.orbit (Z.domain V) j x.val) (T : GeometricTests ζ V) :
    ∃ u : ℂˣ, ∀ f : T.space, f.val ⟨l, y⟩ = (u : ℂ) * f.val ⟨j, x⟩ := by
  obtain ⟨z, g, hg⟩ := hy
  obtain rfl := (Sigma.mk.inj hg).1
  have he : MulAut.conj g.val x.val = x.val := by
    rw [MulAut.conj_apply, (GlobalKGroup.commute_of_torus ht hG g.val x.val).eq,
      mul_inv_cancel_right]
  rw [he] at hg
  have hy' : y = (⟨Z.embedAt V l z, T.center_mem l z⟩ : Z.domain V l) * x :=
    Subtype.ext (Sigma.mk.inj hg).2.eq
  subst y
  exact ⟨(ζ.onPlaces V z)⁻¹, fun f => by simpa using T.equivariant f l x z⟩

namespace DistributionBasis.RegularNormalization

variable (N : D.RegularNormalization)
include N

theorem torus_ratio (p : Z.Domain V) :
    ∃ b : ℂˣ, ∀ f : T.space,
      D.invariant (D.orbital (ζ.orbitalOfTorus ht hG p.2)) f = (b : ℂ) * f.val p := by
  let c := ζ.orbitalOfTorus ht hG p.2
  let δ := GlobalCentralTorus.Character.stableOfTorus ht hG c
  let d : ↥δ.orbits := ⟨c, Finset.mem_singleton_self _⟩
  let L := N.lifts δ
  let y := L.point d
  have hy : (⟨L.component d, y.val⟩ : G.Points V) ∈ Z.orbit (Z.domain V) p.1 p.2.val := by
    change _ ∈ d.val.val
    rw [← L.represents]
    exact Z.mem_orbit _ _ _
  obtain ⟨u, hu⟩ := GeometricTests.torus_translate ht hG hy T
  obtain ⟨a, ha⟩ := N.orbitalRatio δ
  let _ := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) y))
  let b := (a : ℂ)⁻¹ * ((L.measure d).ν.real Set.univ : ℂ) * (u : ℂ)
  have he (f : T.space) : D.invariant (D.orbital c) f = b * f.val p := by
    have h : (a : ℂ) * D.invariant (D.orbital c) f = OrbitalLift.value (L.measure d) f :=
      ((ha d).value_eq f).symm
    rw [OrbitalLift.torus_value ht hG, hu] at h
    rw [← inv_mul_cancel_left₀ a.ne_zero (D.invariant (D.orbital c) f), h]
    simp only [b, mul_assoc]
  have hb : b ≠ 0 := by
    intro h
    apply D.invariant_ne_zero (D.orbital c)
    exact LinearMap.ext fun f => (he f).trans (by rw [h, zero_mul]; rfl)
  exact ⟨Units.mk0 b hb, he⟩

/-- The factor converting evaluation at the specified lift into the
ordinary orbital coordinate, with the chosen basis normalization. -/
def torusFactor (p : Z.Domain V) : ℂˣ := (N.torus_ratio ht hG p).choose

theorem invariant_torus (p : Z.Domain V) (f : T.space) :
    D.invariant (D.orbital (ζ.orbitalOfTorus ht hG p.2)) f =
      (N.torusFactor ht hG p : ℂ) * f.val p :=
  (N.torus_ratio ht hG p).choose_spec f

/-- Recover the test function on the height domain from its ordinary
orbital values. Only its restriction to the image is an inverse. -/
def torusReconstruct : (D.Γ → ℂ) →ₗ[ℂ] (Z.Domain V → ℂ) :=
  LinearMap.pi fun p => (N.torusFactor ht hG p : ℂ)⁻¹ •
    LinearMap.proj (D.orbital (ζ.orbitalOfTorus ht hG p.2))

theorem torusReconstruct_apply (f : T.space) :
    N.torusReconstruct ht hG (LinearMap.pi D.invariant f) = f.val := by
  funext p
  change (N.torusFactor ht hG p : ℂ)⁻¹ *
    D.invariant (D.orbital (ζ.orbitalOfTorus ht hG p.2)) f = _
  rw [N.invariant_torus ht hG, inv_mul_cancel_left₀ (Units.ne_zero _)]

theorem stablyNull_of_torus : D.stablyNull = ⊥ := by
  apply le_bot_iff.mp
  intro f hf
  rw [N.kernel, DistributionBasis.mem_regularStableKernel] at hf
  change f = 0
  apply Subtype.ext
  funext p
  let c := ζ.orbitalOfTorus ht hG p.2
  have hc : D.invariant (D.orbital c) f = 0 := by
    have h := hf (GlobalCentralTorus.Character.stableOfTorus ht hG c)
    simpa only [DistributionBasis.regularStableSum, GlobalCentralTorus.Character.stableOfTorus,
      Finset.sum_singleton] using h
  unfold c at hc
  rw [N.invariant_torus ht hG p f] at hc
  exact (mul_eq_zero.mp hc).resolve_left (Units.ne_zero _)

end DistributionBasis.RegularNormalization

omit ht hG in
theorem TraceExpansion.hatStable_of_torus_normalization
    {A : CoefficientCase.{u,v,w,r} F} {I : Type*} (Y : TraceExpansion A I)
    {j : A.G.Index} (hj : IsTorus (A.G.component j).G) (hA : Subsingleton A.G.Index)
    (N : A.D.RegularNormalization) (hy : Y.InvariantInput)
    (h : A.G.toMultipleGroup.IsQuasiSplit) (φ : ↥A.D.Δ → ℂ)
    (hφ : ∃ g ∈ TraceProducts.cuspidal Y.tests, ∀ δ : ↥A.D.Δ, A.D.endoscopic δ.val g = φ δ) :
    Y.hatStable h φ = ∑ᶠ δ, A.C.stable .orbital h δ * φ δ :=
  Y.hatStable_of_torus j hj hy h (N.stablyNull_of_torus hj hA) φ hφ

end Langlands.Stabilization.Geometric
