import Langlands.Stabilization.Geometric.LeviStableFamily
import Langlands.Stabilization.Geometric.LeviPointwise
import Langlands.Stabilization.Geometric.GeometricExpansionProof

/-! # Stable epsilon on the unstable span of two-place tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange LeviFamily

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
  {M G : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {H S : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {K : V → EndoscopicHeights B} {Δ : Type*}

/-- Local weighted forms for one datum. In the principal case `W` is
stable on the lower groups. In the auxiliary case the lower comparison
identifies `W` with the local table `R` of the proper sum. -/
structure StableFamilyData (m : M ⟶ G) (K : V → EndoscopicHeights B)
    (σ : ∀ i, H i →ₗ[ℂ] S i) (Δ : Type*) where
  principal : Prop
  L : V → Type*
  [finite : ∀ i, Fintype (L i)]
  A : LeviFamily m L
  d : (∀ i, L i) → ℂ
  k : (∀ i, L i) → ℕ
  support : A.Supported d
  I : V → Type*
  loc : Δ → ∀ i, I i
  W : ∀ i, L i → I i → H i →ₗ[ℂ] ℂ
  R : ∀ i, L i → I i → H i →ₗ[ℂ] ℂ
  lower_stable : principal → ∀ i l, l ≠ A.full i → ∀ a,
    LinearMap.ker (σ i) ≤ LinearMap.ker (W i l a)
  lower_aux : ¬principal → ∀ i l, l ≠ A.full i → ∀ a, W i l a = R i l a
  arch : ∀ i : V, ¬i.val.isRight → ∀ a x, (principal → x ∈ LinearMap.ker (σ i)) →
    if principal then W i (A.full i) a x = 0 else W i (A.full i) a x = R i (A.full i) a x
  descent : ∀ i ∈ distinguished V m, ∀ a x, ∃ s b, (K i).Descent s b
    (if principal then W i (A.full i) a x else W i (A.full i) a x - R i (A.full i) a x)

attribute [instance] StableFamilyData.finite

namespace StableFamilyData

variable {σ : ∀ i, H i →ₗ[ℂ] S i} (D : StableFamilyData m K σ Δ)
  (C J : ∀ i, Submodule ℂ (H i))

def table (δ : Δ) (f : ∀ i, H i) (i : V) (l : D.L i) : ℂ :=
  D.W i l (D.loc δ i) (f i)

def properTable (δ : Δ) (f : ∀ i, H i) (i : V) (l : D.L i) : ℂ :=
  D.R i l (D.loc δ i) (f i)

def value (δ : Δ) (f : ∀ i, H i) : ℂ :=
  stableValue D.principal D.d D.k (D.table δ f) (D.properTable δ f)

/-- Only the principal datum needs an unstable test at the distinguished
place. All other local entries are defined on their original domains. -/
def epsilon : EpsilonData (ellipticPlaces m K)
    (EpsilonData.stableDomain σ J D.principal) Δ where
  Γ := D.I
  loc := D.loc
  a := fun i => LinearMap.pi fun a =>
    stableWeight D.principal D.d D.k (D.A.single i) •
      (if D.principal then D.W i (D.A.full i) a
       else D.W i (D.A.full i) a - D.R i (D.A.full i) a).domRestrict _
  b := fun i => LinearMap.pi (D.W i (D.A.base i))

theorem base_stable (hp : D.principal) (i : V) :
    LinearMap.ker (σ i) ≤ LinearMap.ker ((D.epsilon J).b i) := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  funext a
  exact D.lower_stable hp i _ (D.A.ne i).symm a hx

theorem splits (f : ∀ i, H i) (u : V) (hu : f u ∈ LinearMap.ker (σ u)) :
    (D.epsilon J).SplitsAt f (fun δ => D.value δ f) := by
  let d (δ : Δ) := D.A.stableFactors D.principal D.d D.k (D.table δ f) (D.properTable δ f)
  have hs (hp : D.principal) (δ : Δ) (l : D.L u) (hl : l ≠ D.A.full u) :
      D.table δ f u l = 0 := D.lower_stable hp u l hl (D.loc δ u) hu
  refine ⟨d, ⟨fun _ _ => rfl, ?_⟩, ?_, ?_⟩
  · intro δ i hi
    by_cases hp : D.principal <;>
      simp only [d, stableFactors, factors, stableLocal, epsilon, hp, ↓reduceIte] <;> rfl
  · intro δ
    exact D.A.stable_split D.principal D.d D.k _ _ D.support u (fun hp => hs hp δ)
      fun hn i l hl => DFunLike.congr_fun (D.lower_aux hn i l hl (D.loc δ i)) (f i)
  · intro δ
    refine D.A.stable_omitted D.principal D.d D.k (D.table δ f) (D.properTable δ f)
      K D.support u (fun hp => hs hp δ _ (D.A.ne u).symm) ?_
      (fun i hi => D.descent i hi (D.loc δ i) (f i))
    intro i hi h
    have ha := D.arch i hi (D.loc δ i) (f i) (fun hp => by rw [h hp]; exact hu)
    by_cases hp : D.principal
    · rw [ite_eq_left hp] at ha
      exact (ite_eq_left hp).trans ha
    rw [ite_eq_right hp] at ha
    exact (ite_eq_right hp).trans (sub_eq_zero.mpr ha)

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  {X : V → Type*} [∀ i, Nonempty (X i)] {p : MultilinearMap ℂ H T}
  (P : ProductEvaluation p X) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))

/-- The principal stable expansion or the difference of the two linear
forms in the auxiliary calculation. -/
def form (δ : Δ) : T →ₗ[ℂ] ℂ :=
  if D.principal then
    P.familyForm (stableWeight D.principal D.d D.k) (fun i l => D.W i l (D.loc δ i))
  else
    P.familyForm D.d (fun i l => D.W i l (D.loc δ i)) -
      P.familyForm D.d (fun i l => D.R i l (D.loc δ i))

theorem form_product (δ : Δ) (f : ∀ i, H i) :
    D.form P δ (p f) = D.value δ f := by
  unfold form value stableValue
  split <;> simp only [LinearMap.sub_apply, P.familyForm_product] <;> rfl

include hq in
theorem localized (Z : Δ → T →ₗ[ℂ] ℂ)
    (hz : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → HasUnstable σ f →
      ∀ δ, Z δ (p f) = D.value δ f)
    (t : T) (ht : t ∈ twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q) (δ : Δ) :
    Z δ t = (D.epsilon J).localized P t δ := by
  refine (D.epsilon J).localized_eq P _ _ (P.twoPlaceZero_inf_ker C J σ q hq) Z ?_ t ht δ
  rintro f ⟨hf, hj, u, hu⟩
  refine ⟨(D.epsilon J).allowed_stable σ (D.base_stable J) hj ⟨u, hu⟩, ?_⟩
  simp only [hz f hf hj ⟨u, hu⟩]
  exact D.splits J f u hu

include hq in
theorem form_localized (t : T) (ht : t ∈ twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q)
    (δ : Δ) : D.form P δ t = (D.epsilon J).localized P t δ :=
  D.localized C J P q hq (D.form P) (fun f _ _ _ δ => D.form_product P δ f) t ht δ

end StableFamilyData

namespace ParabolicTerms

variable {G₀ : GlobalKGroup F} {Z : GlobalCentralTorus G₀} {ζ : Z.Character}
  {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
  (N : P.Levi) (n : (P.term N).M.Index)
  (C J : ∀ i, Submodule ℂ (H i)) (σ : ∀ i, H i →ₗ[ℂ] S i)
  {X : V → Type*} [∀ i, Nonempty (X i)] {p : MultilinearMap ℂ H TV.space}
  (D : ProductEvaluation p X) (q : TV.space →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
  (K' : (P.term N).Endo → V → EndoscopicHeights B)

include hq in
/-- All auxiliary data for the fixed Levi, with their own distinguished
sets and the original global coefficients. -/
theorem stable_family_trace
    (A : ∀ e, StableFamilyData ((P.term N).embedding.map n) (K' e) σ
      ↥((P.term N).endo e).basis.Δ)
    (Y : ∀ e, TraceExpansion ((P.term N).endo e).toCase
      ↥(ellipticPlaces ((P.term N).embedding.map n) (K' e)))
    (hy : ∀ e, (Y e).StableInput ((P.term N).endo e).quasiSplit)
    (hl : ∀ e, ((A e).epsilon J).LocalLifts C (Y e).tests
      (fun δ => ((P.term N).endo e).basis.endoscopic δ.val))
    (hs : ∀ e f, AtTwo C f → (∀ i, f i ∈ J i) → HasUnstable σ f → ∀ δ,
      ((P.term N).endo e).stableWeighted δ (p f) = (A e).value δ f)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q) :
    P.stableBlock N t = ∑ e, (((P.term N).endo e).iota : ℂ) *
      (Y e).hatStable ((P.term N).endo e).quasiSplit (((A e).epsilon J).localized D t) := by
  refine Finset.sum_congr rfl fun e _ => congrArg ((((P.term N).endo e).iota : ℂ) * ·) ?_
  rw [(Y e).hatStable_apply geometricExpansion _ (hy e) (((A e).epsilon J).localized D t)
    ((hl e).stable D σ q hq ((A e).base_stable J) t ht)]
  exact finsum_congr fun δ => congrArg (P.stableCoefficient N e δ * ·)
    ((A e).localized C J D q hq _ (hs e) t ht δ)

end ParabolicTerms
end Langlands.Stabilization.Geometric
