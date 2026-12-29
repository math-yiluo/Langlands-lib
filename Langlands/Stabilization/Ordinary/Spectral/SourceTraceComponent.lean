import Langlands.Stabilization.Ordinary.Spectral.SourceHeightTrace
import Langlands.Stabilization.Ordinary.Spectral.SourceOrbitSpectrum
import Langlands.Stabilization.Ordinary.Spectral.TorusScalar

/-! # Central actions on components cut out by admissible traces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation
universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (q : SourceHeightQuotient C)

/-- Virtual traces with prescribed central character on the period group
and a common scalar for inverse central points of valuation zero. -/
def sourceTraceSpan (ω : centralPoints X.G → ℂ) : Submodule ℂ (C.compactTests →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {U | ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V)
    (π : Representation ℂ (rationalPoints X.G) V) (hπ : IsAdmissible π),
      (∀ z : C.Z, ∀ v, π z.val v = (C.ζ z : ℂ) • v) ∧
      (∀ k ∈ (sourceCentralChart X).kernel, ∀ v, π k.val⁻¹ v = ω k • v) ∧
      U = sourceHeightTrace C hα q π hπ}

theorem sourceTraceSpan_pull {ω : centralPoints X.G → ℂ} {U : C.compactTests →ₗ[ℂ] ℂ}
    (hu : U ∈ sourceTraceSpan.{v} C hα q ω) (k : centralPoints X.G)
    (hk : k ∈ (sourceCentralChart X).kernel) (f : C.compactTests) :
    U (sourcePull C k f) = ω k * U f := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨V, _, _, π, hπ, _, ha, rfl⟩ := h
    exact sourceHeightTrace_pull C hα q π hπ k hk (ha k hk) f
  | zero => simp
  | add u w _ _ hu hw => simp only [LinearMap.add_apply, hu, hw, mul_add]
  | smul a u _ hu => simp only [LinearMap.smul_apply, smul_eq_mul, hu, mul_left_comm]

/-- Support in the prescribed valuation class and vanishing of the
specified spectral rows outside the component. -/
def sourceTraceComponent (outside : Set (C.compactTests →ₗ[ℂ] ℂ)) : Submodule ℂ C.compactTests where
  carrier := {f | (∀ x, sourceHeightClass C x ≠ q → f.val.val x = 0) ∧ ∀ U ∈ outside, U f = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨hf, h₁⟩ ⟨hg, h₂⟩
    refine ⟨fun x hx => ?_, fun U hu => by rw [map_add, h₁ U hu, h₂ U hu, add_zero]⟩
    change f.val.val x + g.val.val x = 0
    rw [hf _ hx, hg _ hx, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, h⟩
    refine ⟨fun x hx => ?_, fun U hu => by rw [map_smul, h U hu, smul_zero]⟩
    change c • f.val.val x = 0
    rw [hf _ hx, smul_zero]

variable {outside : Set (C.compactTests →ₗ[ℂ] ℂ)}

theorem sourceTraceComponent_pull
    (ho : ∀ U ∈ outside, ∃ ω, U ∈ sourceTraceSpan.{v} C hα q ω)
    (k : centralPoints X.G) (hk : k ∈ (sourceCentralChart X).kernel)
    (f : sourceTraceComponent C q outside) :
    sourcePull C k f.val ∈ sourceTraceComponent C q outside := by
  constructor
  · intro x hx
    rw [sourcePull_apply]
    apply f.property.1
    change (ordinaryChart X.D.reductive).linear (Additive.ofMul k.val) = 0 at hk
    unfold sourceHeightClass at *
    rwa [height_mul_left, hk, add_zero]
  · intro U hu
    obtain ⟨ω, hω⟩ := ho U hu
    rw [sourceTraceSpan_pull C hα q hω k hk, f.property.2 U hu, mul_zero]

theorem sourcePull_periodic (k : centralPoints X.G) (hk : k ∈ (sourceCentralChart X).kernel)
    (f : C.compactTests) : ∃ n : ℕ, 0 < n ∧ (sourcePull C k)^[n] f = f := by
  obtain ⟨B, hb⟩ := f.val.property.1
  let K := (sourceCentralChart X).kernel.toSubgroup
  let U := B.toSubgroup.comap (centralPoints X.G).subtype
  have ho : IsOpen (U : Set (centralPoints X.G)) := B.val.isOpen.preimage continuous_subtype_val
  have : CompactSpace K := isCompact_iff_compactSpace.mp (sourceCentralChart_compact X)
  have : Finite (K ⧸ U.subgroupOf K) :=
    Subgroup.quotient_finite_of_isOpen _ (Subgroup.subgroupOf_isOpen K U ho)
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := U.subgroupOf K)) (show k ∈ K from hk)
  have hk' : k.val ^ n ∈ B.toSubgroup := (Subgroup.mem_inf.mp hmem).1
  have he (m : ℕ) (x : rationalPoints X.G) :
      ((sourcePull C k)^[m] f).val.val x = f.val.val (k.val ^ m * x) := by
    induction m generalizing x with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', sourcePull_apply, ih, pow_succ, mul_assoc]
  refine ⟨n, hn, Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
  rw [he]
  simpa only [mul_one] using hb _ hk' _ B.toSubgroup.one_mem x

private theorem scalar_on_space {E T : Type*} [AddCommGroup E] [Module ℂ E]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [PreconnectedSpace T]
    (A : Submodule ℂ E) (r : Module.End ℂ E) (hs : ∀ f : A, r f ∈ A)
    (hr : ∀ f, ∃ n : ℕ, 0 < n ∧ r^[n] f = f) (φ : T → E →ₗ[ℂ] ℂ)
    (hp : ∀ f : A, Torus.IsCharacterSum (fun t => φ t f))
    (ha : ∀ t, ∃ c : ℂ, ∀ f, φ t (r f) = c * φ t f) :
    ∃ c : ℂ, ∀ t (f : A), φ t (r f) = c * φ t f := by
  let s : A → A := fun f => ⟨r f, hs f⟩
  refine Torus.common_scalar_of_periodic (fun t => (φ t).comp A.subtype) hp s ?_ ?_
  · intro f
    obtain ⟨n, hn, he⟩ := hr f
    refine ⟨n, hn, Subtype.ext ?_⟩
    have hc : Function.Semiconj A.subtype s r := fun _ => rfl
    exact ((hc.iterate_right n) f).trans he
  · intro t
    obtain ⟨c, hc⟩ := ha t
    exact ⟨c, fun f => hc f.val⟩

variable {T Y : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [PreconnectedSpace T]
  (φ : Y → C.compactTests →ₗ[ℂ] ℂ) (e : T → Y)

/-- Spectrum of a test on the specified component. -/
def sourceTraceTransform (outside : Set (C.compactTests →ₗ[ℂ] ℂ)) :
    sourceTraceComponent C q outside →ₗ[ℂ] Y → ℂ :=
  LinearMap.pi fun y => (φ y).comp (sourceTraceComponent C q outside).subtype

theorem sourceOrbitExpansion_of_traces [MeasurableSpace T] (dt : Measure T)
    (meas : ∀ z : centralPoints X.G, Measures X z)
    {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))
    (ho : ∀ U ∈ outside, ∃ ω, U ∈ sourceTraceSpan.{v} C hα q ω)
    (hi : ∀ t, ∃ ω, φ (e t) ∈ sourceTraceSpan.{v} C hα q ω)
    (hp : ∀ f : sourceTraceComponent C q outside, Torus.IsCharacterSum (fun t => φ (e t) f.val))
    (hd : (∃ z : centralPoints X.G, sourceHeightClass C z.val = q) →
      ∃ z : centralPoints X.G, sourceHeightClass C z.val = q ∧
        ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceTraceComponent C q outside)
          dt e (sourceTraceTransform C q φ outside) (sourceOrbitForm C meas b z j) ρ) :
    SourceOrbitExpansion C meas b (sourceCentralChart X) q dt e
      (sourceTraceTransform C q φ outside) := by
  have hs := sourceTraceComponent_pull C hα q ho
  refine ⟨fun f => f.property.1, hs, ?_, hd⟩
  have he (k : centralPoints X.G) : ∃ c : ℂ, k ∈ (sourceCentralChart X).kernel →
      ∀ t (f : sourceTraceComponent C q outside), φ (e t) (sourcePull C k f.val) =
        c * φ (e t) f.val := by
    by_cases hk : k ∈ (sourceCentralChart X).kernel
    · obtain ⟨c, hc⟩ := scalar_on_space (E := ↥C.compactTests) (sourceTraceComponent C q outside)
        (sourcePull C k) (hs k hk) (sourcePull_periodic C k hk) (fun t => φ (e t)) hp
        (fun t => by
          obtain ⟨ω, hw⟩ := hi t
          exact ⟨ω k, sourceTraceSpan_pull C hα q hw k hk⟩)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose ω hω using he
  refine ⟨ω, fun _ _ => 1, fun _ => rfl, fun k hk f t => ?_⟩
  rw [mul_one]
  exact hω k hk t f

end Langlands.Stabilization.Ordinary.Spectral
