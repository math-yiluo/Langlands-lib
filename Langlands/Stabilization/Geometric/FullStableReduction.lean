import Langlands.Stabilization.Geometric.FullTestProducts
import Langlands.Stabilization.Geometric.LeviStableFamilyTrace
import Langlands.Stabilization.Geometric.LeviLocalizedOrbit

/-! # The stable parabolic sum on unrestricted unstable tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Stabilization.Ordinary.TestRestrictions MulAction
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] FullTestProducts.points_nonempty
open GeometricRange LeviFamily

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : V → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]

namespace StableFamilyData

variable {M G : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {K : V → EndoscopicHeights B} {Δ : Type*} {σ : ∀ i, H i →ₗ[ℂ] S i}
  (A : StableFamilyData m K σ Δ)

/-- The full-label comparison at the surviving places of a lower-rank Levi.
For the principal datum this only asks for stability. -/
def Comparison : Prop :=
  ∀ i ∈ ellipticPlaces m K, ∀ a,
    (A.principal → LinearMap.ker (σ i) ≤ LinearMap.ker (A.W i (A.A.full i) a)) ∧
    (¬A.principal → A.W i (A.A.full i) a = A.R i (A.A.full i) a)

theorem local_zero (J : ∀ i, Submodule ℂ (H i)) (h : A.Comparison)
    (v : ↥(ellipticPlaces m K)) : (A.epsilon J).a v = 0 := by
  apply LinearMap.ext
  intro x
  funext a
  change A.I v at a
  change stableWeight A.principal A.d A.k (A.A.single v) •
    ((if A.principal then A.W v (A.A.full v) a else
      A.W v (A.A.full v) a - A.R v (A.A.full v) a) x.val) = 0
  obtain ⟨hp, ha⟩ := h v v.property a
  by_cases e : A.principal
  · have hker : EpsilonData.stableDomain σ J A.principal v ≤ LinearMap.ker (σ v) := by
      rw [EpsilonData.stableDomain, ite_eq_left e]
      exact inf_le_right
    have hx : A.W v (A.A.full v) a x.val = 0 := hp e (hker x.property)
    rw [ite_eq_left e, hx, smul_zero]
  · rw [ite_eq_right e, ha e, sub_self, LinearMap.zero_apply, smul_zero]

end StableFamilyData

namespace ParabolicTerms

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
  (M : P.Levi) (rank : P.Levi → ℕ)
  {W : Type*} [Group W] [Fintype W] [MulAction W P.Levi] (orders : P.OrbitOrders M W)
  (C : CuspidalFamily V P.Levi) (D : FullTestProducts TV C.H)
  (J : ∀ i, Submodule ℂ (C.H i)) (σ : ∀ i, C.H i →ₗ[ℂ] S i)
  (m : ∀ L, (P.term L).M.Index)
  {B : ∀ L, (P.term L).Endo → Type*}
  [∀ L e, NormedAddCommGroup (B L e)] [∀ L e, InnerProductSpace ℝ (B L e)]
  [∀ L e, FiniteDimensional ℝ (B L e)]
  (K : ∀ L e, V → EndoscopicHeights (B L e))
  (A : ∀ L e, StableFamilyData ((P.term L).embedding.map (m L)) (K L e) σ
    ↥((P.term L).endo e).basis.Δ)
  (hs : ∀ L e f, AtTwo C.spaces f → (∀ i, f i ∈ J i) → HasUnstable σ f → ∀ δ,
    ((P.term L).endo e).stableWeighted δ (D.onDomain f) = (A L e).value δ f)
  (hex : ∀ f, AtTwo C.spaces f → (∀ i, f i ∈ J i) → HasUnstable σ f →
    C.Excludes M rank W f)
  (hb : ∀ L ∉ orbit W M, ∀ e i a, LinearMap.ker (C.constantTerm i (C.atPlace i L)) ≤
    LinearMap.ker ((A L e).W i ((A L e).A.base i) a))
  (hr : ∀ L ∉ orbit W M, rank L < rank M → ∀ e, (A L e).Comparison)
  (t : D.space)
  (ht : t ∈ twoPlaceZero D.prod C.spaces Set.univ J ⊓
    LinearMap.ker (D.evaluation.tensorTransfer σ))
  (horb : ∀ L ∈ orbit W M, P.stableBlock L (D.restrict t) = P.stableBlock M (D.restrict t))

include hs ht in
theorem full_stable_localized (L : P.Levi) (e : (P.term L).Endo)
    (δ : ↥((P.term L).endo e).basis.Δ) :
    ((P.term L).endo e).stableWeighted δ (D.restrict t) =
      ((A L e).epsilon J).localized D.evaluation t δ :=
  (A L e).localized C.spaces J D.evaluation _ (D.evaluation.tensorTransfer_product σ)
    (fun x => (((P.term L).endo e).stableWeighted x).comp D.restrict) (hs L e) t ht δ

include hs hex hb hr ht horb in
theorem full_stable_orbit :
    P.stablePar (D.restrict t) =
      (orders.relativeOrder : ℂ)⁻¹ * ∑ e, (((P.term M).endo e).iota : ℂ) *
        ∑ᶠ δ, P.stableCoefficient M e δ * ((A M e).epsilon J).localized D.evaluation t δ := by
  have hval := P.full_stable_localized C D J σ m K A hs t ht
  rw [P.stablePar_orbit _ M orders horb]
  · simp only [stableBlock, stableTerm, stableCoefficient, hval]
  intro L ho
  apply Finset.sum_eq_zero
  intro e _
  have he : ((A L e).epsilon J).OffOrbit C M rank L := by
    refine ⟨?_, fun h => (A L e).local_zero J (hr L ho h e)⟩
    intro i x hx
    apply LinearMap.mem_ker.mpr
    funext a
    exact hb L ho e i a hx
  have hz : ((A L e).epsilon J).localized D.evaluation t = 0 := by
    rw [D.evaluation.twoPlaceZero_inf_ker C.spaces J σ _
      (D.evaluation.tensorTransfer_product σ)] at ht
    exact ((A L e).epsilon J).localized_zero C M rank W L D.evaluation ho he
      (fun f h => ⟨hex f h.1 h.2.1 h.2.2, ((A L e).epsilon J).allowed_stable σ
        ((A L e).base_stable J) h.2.1 h.2.2⟩) ht
  simp [stableTerm, hval, hz]

include hs hex hb hr ht horb in
theorem full_stable_trace
    (Y : ∀ e, TraceExpansion ((P.term M).endo e).toCase
      ↥(ellipticPlaces ((P.term M).embedding.map (m M)) (K M e)))
    (hy : ∀ e, (Y e).StableInput ((P.term M).endo e).quasiSplit)
    (hl : ∀ e, ((A M e).epsilon J).LocalLifts C.spaces (Y e).tests
      (fun δ => ((P.term M).endo e).basis.endoscopic δ.val)) :
    P.stablePar (D.restrict t) =
      (orders.relativeOrder : ℂ)⁻¹ * ∑ e, (((P.term M).endo e).iota : ℂ) *
        (Y e).hatStable ((P.term M).endo e).quasiSplit
          (((A M e).epsilon J).localized D.evaluation t) := by
  rw [P.full_stable_orbit M rank orders C D J σ m K A hs hex hb hr t ht horb]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun e _ =>
    congrArg ((((P.term M).endo e).iota : ℂ) * ·) ?_)
  exact ((Y e).hatStable_apply geometricExpansion _ (hy e)
    (((A M e).epsilon J).localized D.evaluation t)
    ((hl e).stable D.evaluation σ _ (D.evaluation.tensorTransfer_product σ)
      ((A M e).base_stable J) t ht)).symm

end ParabolicTerms
end Langlands.Stabilization.Geometric
