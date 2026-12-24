import Langlands.Stabilization.Geometric.LeviTraceReduction

/-! # The fixed Levi block at each argument of the geometric expansion -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GMFamily Langlands.GroupScheme MulAction
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric
namespace EpsilonData

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {s : Finset ι} {J : ∀ i, Submodule ℂ (H i)} {A : Type*}
    (E : EpsilonData s J A) {T : Type*} [AddCommGroup T] [Module ℂ T]
    {X : ι → Type*} [∀ i, Nonempty (X i)] {p : MultilinearMap ℂ H T}
    (D : ProductEvaluation p X)

/-- Splitting at a fixed test, before summing over the global basis. -/
def SplitsAt (f : ∀ i, H i) (value : A → ℂ) : Prop :=
  ∃ d : A → PlaceFactors ι, LocalValues s J E.a E.b E.loc f d ∧
    (∀ x, value x = ∑ i, (d x).term i) ∧ ∀ x i, i ∉ s → (d x).term i = 0

theorem localized_eq (P : (∀ i, H i) → Prop) (T₀ : Submodule ℂ T) (hT : T₀ = products p P)
    (L : A → T →ₗ[ℂ] ℂ)
    (hs : ∀ f, P f → E.Allowed f ∧ E.SplitsAt f (fun x => L x (p f)))
    (t : T) (ht : t ∈ T₀) : ∀ x, L x t = E.localized D t x := by
  rw [hT] at ht
  have h : (LinearMap.pi L).domRestrict (products p P) =
      (E.localized D).domRestrict (products p P) := by
    apply ProductEvaluation.ext_products
    intro f hf
    obtain ⟨ha, d, hd, he, hz⟩ := hs f hf
    funext x
    change L x (p f) = D.epsilonExtension s J E.a E.b (p f) (E.loc x)
    refine (he x).trans ?_
    rw [D.epsilonExtension_product _ _ _ _ _ ha, ← hd.sum ha x]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz x i hi).symm
  exact fun x => congrFun (DFunLike.congr_fun h ⟨t, ht⟩) x

end EpsilonData

namespace ParabolicTerms
open PlaceFactors

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
    (M : P.Levi) (m : (P.term M).M.Index)
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (R : Finset A) (a : Submodule ℝ A) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hp : a ≠ centralSpace R)
    {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (C J : ∀ i, Submodule ℂ (H i)) {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H TV.space} (D : ProductEvaluation p X)
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (hr : RelativeHeightSurjectivity.{u}) (ho : GeometricExpansionStatement.{u,v,w,r})

/-- The place factors for one Levi in (2.6), with their comparisons on the
restricted set of places and their descent inputs on the full set. -/
def DifferenceFactors (E : EpsilonData (P.places M m) J (P.term M).basis.Γ)
    (p : MultilinearMap ℂ H TV.space) (f : ∀ v, H v) : Prop :=
  ∃ (o : V) (d : (P.term M).basis.Γ → PlaceFactors V),
    (∀ x, (d x).DifferenceInput o R a ((P.term M).weighted x (p f))
      ((P.term M).endoscopicWeighted x (p f))) ∧
    (∀ x, LocalComparison ((P.term M).embedding.map m) B (d x) o False) ∧
    LocalValues (P.places M m) J E.a E.b E.loc f d

include hr hR ha hp in
theorem difference_at (E : EpsilonData (P.places M m) J (P.term M).basis.Γ)
    (hs : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → P.DifferenceFactors M m R a J B E p f)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J) (γ : (P.term M).basis.Γ) :
    (P.term M).endoscopicWeighted γ t - (P.term M).weighted γ t = E.localized D t γ := by
  refine E.localized_eq D _ _ (D.twoPlaceZero_eq C J)
    (fun x => (P.term M).endoscopicWeighted x - (P.term M).weighted x) ?_ t ht γ
  rintro f ⟨hf, hj⟩
  obtain ⟨o, d, hd, hv, he⟩ := hs f hf hj
  exact ⟨E.allowed_of_mem hj, d, he, fun x => (hd x).expand hR ha hp,
    fun x => (hv x).omitted (P.relative_surjective M m hr)⟩

include hr ho hR ha hp in
theorem difference_block_trace (E : EpsilonData (P.places M m) J (P.term M).basis.Γ)
    (Y : TraceExpansion (P.term M).toCase ↥(P.places M m))
    (hy : Y.InvariantInput) (L : E.LocalLifts C Y.tests (P.term M).basis.invariant)
    (hs : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → P.DifferenceFactors M m R a J B E p f)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J) :
    (∑ᶠ γ, P.differenceTerm M t γ) = Y.hatInvariant (E.localized D t) := by
  rw [Y.hatInvariant_apply ho hy (E.localized D t) (L.invariant D t ht)]
  exact finsum_congr fun γ => congrArg ((P.term M).coefficients.a γ * ·)
    (P.difference_at M m R a hR ha hp C J D B hr E hs t ht γ)

variable {S : V → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : TV.space →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (K : (P.term M).Endo → V → EndoscopicHeights B)
    (principal : (P.term M).Endo → Prop)

/-- The factors for one auxiliary datum, including the further descent at
the places of `M` where the local datum fails to be elliptic. -/
def StableFactors (e : (P.term M).Endo)
    (E : EpsilonData (P.auxiliaryPlaces M m B K e) (EpsilonData.stableDomain σ J (principal e))
      ↥((P.term M).endo e).basis.Δ)
    (p : MultilinearMap ℂ H TV.space) (f : ∀ v, H v) (u : V) : Prop :=
  ∃ (o : V) (d : ↥((P.term M).endo e).basis.Δ → PlaceFactors V),
    (∀ x, (d x).StableInput o R a u (principal e) (((P.term M).endo e).stableWeighted x (p f))) ∧
    (∀ x, LocalComparison ((P.term M).embedding.map m) B (d x) u (principal e)) ∧
    LocalValues (P.auxiliaryPlaces M m B K e) (EpsilonData.stableDomain σ J (principal e))
      E.a E.b E.loc f d ∧
    ∀ v ∈ P.places M m, ∀ x, ∃ s b, (K e v).Descent s b ((d x).weighted v)

include hr hR ha hp hq in
theorem stable_at (e : (P.term M).Endo)
    (E : EpsilonData (P.auxiliaryPlaces M m B K e) (EpsilonData.stableDomain σ J (principal e))
      ↥((P.term M).endo e).basis.Δ)
    (hb : principal e → ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (E.b i))
    (hs : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → ∀ u, f u ∈ LinearMap.ker (σ u) →
      P.StableFactors M m R a J B σ K principal e E p f u)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q)
    (δ : ↥((P.term M).endo e).basis.Δ) :
    ((P.term M).endo e).stableWeighted δ t = E.localized D t δ := by
  refine E.localized_eq D _ _ (D.twoPlaceZero_inf_ker C J σ q hq)
    ((P.term M).endo e).stableWeighted ?_ t ht δ
  rintro f ⟨hf, hj, u, hu⟩
  obtain ⟨o, d, hd, hv, he, hk⟩ := hs f hf hj u hu
  refine ⟨E.allowed_stable σ hb hj ⟨u, hu⟩, d, he, fun x => (hd x).expand hR ha hp, ?_⟩
  intro x v hn
  by_cases h : v ∈ P.places M m
  · obtain ⟨s, b, hsb⟩ := hk v h x
    exact (d x).term_zero_of_weighted (hsb.vanish fun h' => hn (Finset.mem_filter.mpr ⟨h, h'⟩))
  exact (hv x).omitted (P.relative_surjective M m hr) v h

include hr ho hR ha hp hq in
theorem stable_block_trace
    (E : ∀ e, EpsilonData (P.auxiliaryPlaces M m B K e) (EpsilonData.stableDomain σ J (principal e))
      ↥((P.term M).endo e).basis.Δ)
    (Y : ∀ e, TraceExpansion ((P.term M).endo e).toCase ↥(P.auxiliaryPlaces M m B K e))
    (hy : ∀ e, (Y e).StableInput ((P.term M).endo e).quasiSplit)
    (L : ∀ e, (E e).LocalLifts C (Y e).tests (fun δ => ((P.term M).endo e).basis.endoscopic δ.val))
    (hb : ∀ e, principal e → ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker ((E e).b i))
    (hs : ∀ e f, AtTwo C f → (∀ i, f i ∈ J i) → ∀ u, f u ∈ LinearMap.ker (σ u) →
      P.StableFactors M m R a J B σ K principal e (E e) p f u)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q) :
    P.stableBlock M t = ∑ e, (((P.term M).endo e).iota : ℂ) *
      (Y e).hatStable ((P.term M).endo e).quasiSplit ((E e).localized D t) := by
  refine Finset.sum_congr rfl fun e _ => congrArg ((((P.term M).endo e).iota : ℂ) * ·) ?_
  rw [(Y e).hatStable_apply ho _ (hy e) ((E e).localized D t)
    ((L e).stable D σ q hq (hb e) t ht)]
  exact finsum_congr fun δ => congrArg (P.stableCoefficient M e δ * ·)
    (P.stable_at M m R a hR ha hp C J D B hr σ q hq K principal e (E e) (hb e) (hs e) t ht δ)

end ParabolicTerms
end Langlands.Stabilization.Geometric
