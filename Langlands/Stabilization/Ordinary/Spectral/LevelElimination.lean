import Langlands.Stabilization.Ordinary.Spectral.SliceElimination
import Langlands.Stabilization.Ordinary.Spectral.SeparationInduction

/-! # Elimination across enlarged levels in the rank induction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open AdelicDiscrete DiscreteCoverage TestRestrictions

universe w u v y
variable {F : Type} [Field F] [NumberField F]

namespace DiscreteDomain.Model

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {L M : D.Level}
  (N : Model L) (N' : Model M) (e : Refines L M)

/-- Evaluation after insertion of the outside units is in the span of the
regular stable orbital sums at the original level. -/
def ExtendsRows : Prop :=
  ∀ δ, (N'.stableRow δ).comp e.enlarge ∈ Submodule.span ℂ (Set.range N.stableRow)

variable {N N' e}

theorem ExtendsRows.of_factor
    (h : ∀ δ, (∀ f, N'.stableRow δ (e.enlarge f) = 0) ∨
      ∃ δ₀ c, ∀ f, N'.stableRow δ (e.enlarge f) = c * N.stableRow δ₀ f) :
    N.ExtendsRows N' e := by
  intro δ
  rcases h δ with hz | ⟨δ₀, c, hc⟩
  · rw [show (N'.stableRow δ).comp e.enlarge = 0 from LinearMap.ext hz]
    exact Submodule.zero_mem _
  · rw [show (N'.stableRow δ).comp e.enlarge = c • N.stableRow δ₀ from LinearMap.ext hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨δ₀, rfl⟩)

theorem ExtendsRows.unstable (h : N.ExtendsRows N' e)
    (hN : N.basis.stablyNull = N.basis.regularStableKernel)
    (hN' : N'.basis.stablyNull = N'.basis.regularStableKernel)
    {f : L.Tests} (hf : f ∈ N.unstable) : e.enlarge f ∈ N'.unstable := by
  let ev : (L.Tests →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := LinearMap.applyₗ f
  have hker : Submodule.span ℂ (Set.range N.stableRow) ≤ LinearMap.ker ev := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨δ, rfl⟩
    exact (N.mem_unstable hN f).mp hf δ
  exact (N'.mem_unstable hN' _).mpr fun δ => hker (h δ)

end DiscreteDomain.Model

namespace DiscreteInduction.Diagram.Parameters

open DiscreteDomain DiscretePowers Multiplier

variable {ι : Type u} {A : Diagram.{w,u} F ι} {P : Parameters.{w,u,v} A}
  {i : ι} {L M : (A.site i).data.Level} {τ : ℝ}

private theorem extend_eq (e : Refines L M) (f : L.Tests) :
    extend M (e.enlarge f) = extend L f := funext fun j => e.adelic_enlarge f j

theorem differenceSliceAt_enlarge (P : Parameters.{w,u,v} A)
    (e : Refines L M) (t : ℝ) (f : L.Tests) (ω : P.Ω i) :
    P.differenceSliceAt i t M (e.enlarge f) ω = P.differenceSliceAt i t L f ω := by
  rw [differenceSliceAt, differenceSliceAt, extend_eq e]

theorem stableSliceAt_enlarge (P : Parameters.{w,u,v} A)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (e : Refines L M) (t : ℝ) (f : L.Tests) (ω : P.Ω i) :
    P.stableSliceAt i hq t M (e.enlarge f) ω = P.stableSliceAt i hq t L f ω := by
  rw [stableSliceAt, stableSliceAt, extend_eq e]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (Z : Representatives ρ (P.Ω i))

/-- The restricted analytic input before using the induction hypothesis on
proper transfer kernels. -/
def TransportAt (M : (A.site i).data.Level) (τ : ℝ) (L : ℝ → M.Tests → ℂ) (f : M.Tests) : Prop :=
  ∃ (size : ∀ j, P.Ω j → ℝ) (r k : ℝ) (u : (V → ℂ) → M.Tests),
    0 ≤ r ∧ 0 < k ∧ P.Supported size i r (extend M f) ∧
    (∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ) ∧ Transports Z M f u ∧
    LeviEstimate ρ r k τ (fun t g => L t (u g))

theorem TransportAt.separation {Z : Representatives ρ (P.Ω i)} {E : ℝ → M.Tests → ℂ}
    {f : M.Tests} (h : TransportAt Z M τ E f) (hn : P.NullThrough (A.rank i)) :
    SeparationAt Z M τ E f := by
  obtain ⟨s, r, k, u, hr, hk, hs, hz, ht, he⟩ := h
  exact ⟨s, r, k, u, hr, hk, hs, hz, ht.actsOn hn, he⟩

namespace Radii

variable [Fintype W] (R : P.Radii) {I : Type*} {M : I → (A.site i).data.Level}
  {B : I → Type*} [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
  {H : ∀ j, B j → Type*} [∀ j v, AddCommGroup (H j v)] [∀ j v, Module ℂ (H j v)]
  {p : ∀ j, MultilinearMap ℂ (H j) (M j).Tests} {allowed : ∀ j, (∀ v, H j v) → Prop}

/-- The product spaces at the enlarged levels may depend on the choice of
auxiliary place. Their preimages need only span the original test space. -/
theorem difference_of_cover (e : ∀ j, Refines L (M j))
    (Q : ∀ j, ProductConditions (p j) (allowed j) (fun _ : Empty => 0))
    (hcover : (⊤ : Submodule ℂ L.Tests) ≤
      ⨆ j, (products (p j) (allowed j)).comap (e j).enlarge)
    (hsep : ∀ j, ∀ f ∈ (Q j).restricted ⊤,
      TransportAt Z (M j) τ (fun t => A.differenceAt i t (M j)) f)
    (hloc : ∀ j ω, R.height i ω = τ → (Q j).Spectra (P.differenceForm i τ (M j) ω))
    (hn : P.NullThrough (A.rank i)) (f : L.Tests) (ω : P.Ω i) (hω : R.height i ω = τ) :
    P.differenceSliceAt i τ L f ω = 0 := by
  suffices (⊤ : Submodule ℂ L.Tests) ≤ LinearMap.ker (P.differenceForm i τ L ω) from
    LinearMap.mem_ker.mp (this (Submodule.mem_top (x := f)))
  refine hcover.trans (iSup_le fun j g hg => ?_)
  change P.differenceSliceAt i τ L g ω = 0
  rw [← P.differenceSliceAt_enlarge (e j)]
  exact difference_on_products Z R (Q j) (fun x hx => (hsep j x hx).separation hn)
    ω hω (hloc j ω hω) _ hg

/-- In the quasisplit comparison the spanning condition is inside the
geometric unstable space. The row condition passes instability to each
enlarged level. -/
theorem vanishes_of_cover (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (N : Model L) (hN : N.basis.stablyNull = N.basis.regularStableKernel)
    (e : ∀ j, Refines L (M j)) (N' : ∀ j, Model (M j))
    (hN' : ∀ j, (N' j).basis.stablyNull = (N' j).basis.regularStableKernel)
    (he : ∀ j, N.ExtendsRows (N' j) (e j))
    (Q : ∀ j, ProductConditions (p j) (allowed j) (N' j).stableRow)
    (hcover : N.unstable ≤ ⨆ j, N.unstable ⊓ (products (p j) (allowed j)).comap (e j).enlarge)
    (hsep : ∀ j, ∀ f ∈ (Q j).restricted (N' j).unstable,
      TransportAt Z (M j) τ (fun t => A.stableAt i hq t (M j)) f)
    (hloc : ∀ j ω, R.height i ω = τ → (Q j).Spectra (P.stableForm i hq τ (M j) ω))
    (hn : P.NullThrough (A.rank i)) : R.Vanishes hq τ N := by
  intro f hf ω hω
  suffices N.unstable ≤ LinearMap.ker (P.stableForm i hq τ L ω) from
    LinearMap.mem_ker.mp (this hf)
  refine hcover.trans (iSup_le fun j g hg => ?_)
  change P.stableSliceAt i hq τ L g ω = 0
  rw [← P.stableSliceAt_enlarge hq (e j)]
  exact stable_on_products Z R hq (N' j) (hN' j) (Q j)
    (fun x hx => (hsep j x hx).separation hn) ω hω (hloc j ω hω) _ hg.2
    ((he j).unstable hN (hN' j) hg.1)

end Radii

namespace Radii

variable (R : P.Radii)

/-- Data at enlarged levels for one quasisplit model and one radius. -/
def StableCover (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (τ : ℝ) (N : Model L) : Prop :=
  N.basis.stablyNull = N.basis.regularStableKernel ∧
  ∃ (V W I : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : Group W)
    (_ : FiniteDimensional ℝ V) (_ : MeasurableSpace V) (_ : BorelSpace V) (_ : Fintype W)
    (ρ : W →* V ≃ₗᵢ[ℝ] V) (Z : Representatives ρ (P.Ω i))
    (M : I → (A.site i).data.Level) (e : ∀ j, Refines L (M j)) (N' : ∀ j, Model (M j))
    (B : I → Type) (_ : ∀ j, DecidableEq (B j)) (_ : ∀ j, Fintype (B j))
    (H : ∀ j, B j → Type*) (_ : ∀ j v, AddCommGroup (H j v)) (_ : ∀ j v, Module ℂ (H j v))
    (p : ∀ j, MultilinearMap ℂ (H j) (M j).Tests) (allowed : ∀ j, (∀ v, H j v) → Prop)
    (Q : ∀ j, ProductConditions (p j) (allowed j) (N' j).stableRow),
    (∀ j, (N' j).basis.stablyNull = (N' j).basis.regularStableKernel) ∧
    (∀ j, N.ExtendsRows (N' j) (e j)) ∧
    (N.unstable ≤ ⨆ j, N.unstable ⊓ (products (p j) (allowed j)).comap (e j).enlarge) ∧
    (∀ j, ∀ f ∈ (Q j).restricted (N' j).unstable,
      TransportAt Z (M j) τ (fun t => A.stableAt i hq t (M j)) f) ∧
    ∀ j ω, R.height i ω = τ → (Q j).Spectra (P.stableForm i hq τ (M j) ω)

/-- Data for the difference comparison at a single source level and radius. -/
def DifferenceCover (τ : ℝ) (L : (A.site i).data.Level) : Prop :=
  ∃ (V W I : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : Group W)
    (_ : FiniteDimensional ℝ V) (_ : MeasurableSpace V) (_ : BorelSpace V) (_ : Fintype W)
    (ρ : W →* V ≃ₗᵢ[ℝ] V) (Z : Representatives ρ (P.Ω i))
    (M : I → (A.site i).data.Level) (e : ∀ j, Refines L (M j))
    (B : I → Type) (_ : ∀ j, DecidableEq (B j)) (_ : ∀ j, Fintype (B j))
    (H : ∀ j, B j → Type*) (_ : ∀ j v, AddCommGroup (H j v)) (_ : ∀ j v, Module ℂ (H j v))
    (p : ∀ j, MultilinearMap ℂ (H j) (M j).Tests) (allowed : ∀ j, (∀ v, H j v) → Prop)
    (Q : ∀ j, ProductConditions (p j) (allowed j) (fun _ : Empty => 0)),
    ((⊤ : Submodule ℂ L.Tests) ≤ ⨆ j, (products (p j) (allowed j)).comap (e j).enlarge) ∧
    (∀ j, ∀ f ∈ (Q j).restricted ⊤,
      TransportAt Z (M j) τ (fun t => A.differenceAt i t (M j)) f) ∧
    ∀ j ω, R.height i ω = τ → (Q j).Spectra (P.differenceForm i τ (M j) ω)

variable {R}

theorem StableCover.vanishes {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit} {N : Model L}
    (h : R.StableCover hq τ N) (hn : P.NullThrough (A.rank i)) : R.Vanishes hq τ N := by
  obtain ⟨hN, V, W, I, _, _, _, _, _, _, _, ρ, Z, M, e, N', B, _, _, H, _, _,
    p, allowed, Q, hN', he, hc, hs, hl⟩ := h
  exact vanishes_of_cover Z R hq N hN e N' hN' he Q hc hs hl hn

theorem DifferenceCover.zero (h : R.DifferenceCover (i := i) τ L)
    (hn : P.NullThrough (A.rank i)) (f : L.Tests) (ω : P.Ω i) (hω : R.height i ω = τ) :
    P.differenceSliceAt i τ L f ω = 0 := by
  obtain ⟨V, W, I, _, _, _, _, _, _, _, ρ, Z, M, e, B, _, _, H, _, _,
    p, allowed, Q, hc, hs, hl⟩ := h
  exact difference_of_cover Z R e Q hc hs hl hn f ω hω

/-- The hypotheses on proper groups concern restricted inputs and local
data only. The rank induction supplies the kernel conditions. -/
def AuxiliaryCovers (R : P.Radii) (B : ∀ i, A.Auxiliary i) : Prop :=
  ∀ i c j s, 0 ≤ s → StableCover.{w,u,v,y} R (A.link i c).target_quasi s ((B i).model c j)

variable {B : ∀ i, A.Auxiliary i}

theorem AuxiliaryCovers.step (h : R.AuxiliaryCovers B) : R.AuxiliaryStep B :=
  fun i c j hn s hs => (h i c j s hs).vanishes hn

namespace AuxiliaryCovers

variable (h : R.AuxiliaryCovers B) (ht : 0 ≤ τ)
  (N : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → Model L)
  (hs : ∀ hq, R.StableCover hq τ (N hq))
  (hd : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → R.DifferenceCover (i := i) τ L)
  (f : L.Tests) (m : ∀ c, (A.link i c).Matching (extend L f))
  (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
  (hi : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1)

def levels : R.StableLevels τ L := h.step.levels ht N (fun hq => (hs hq).vanishes)

include hp hi hd in
theorem weighted_slice {Λ : Type*} (p : P.Ω i → Λ) (ω : Λ) :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * (h.levels ht N hs).sliceValue ht f m p ω d)
      (P.traceSlice i p ω τ (extend L f)) :=
  h.step.weighted_slice ht N (fun hq => (hs hq).vanishes) f m hp hi
    (fun hn hnull => (hd hn).zero hnull f) p ω

include hp hi hd in
theorem weighted :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * (h.levels ht N hs).value ht f m d)
      (discreteAt (A.site i).data L τ f) :=
  h.step.weighted ht N (fun hq => (hs hq).vanishes) f m hp hi
    (fun hn hnull => (hd hn).zero hnull f)

end AuxiliaryCovers
end Radii
end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
