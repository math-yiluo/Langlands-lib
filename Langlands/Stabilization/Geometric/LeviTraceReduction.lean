import Langlands.Stabilization.Geometric.OrbitalTraceValues
import Langlands.Stabilization.Geometric.EllipticPlaces
import Langlands.Stabilization.Geometric.RelativeHeightSurjectivity

/-! # From the parabolic splitting inputs to traces on Levi groups -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GMFamily Langlands.GroupScheme MulAction
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V}

/-- Regard a Levi term as the ambient group for its own trace formula. -/
abbrev LeviTerm.toCase (L : LeviTerm.{u,v,w,r} TV) : CoefficientCase.{u,v,w,r} F :=
  ⟨L.M, L.torus, L.character, V, L.tests, L.basis, L.coefficients⟩

/-- The auxiliary extension with the central data and coefficients used in the parabolic term. -/
abbrev LeviEndoscopicTerm.toCase (L : LeviEndoscopicTerm.{u,v,w,r} TV) :
    CoefficientCase.{u,v,w,r} F :=
  ⟨L.aux, L.torus, L.character, V, L.tests, L.basis, L.coefficients⟩

namespace ParabolicTerms

open PlaceFactors

variable (P : ParabolicTerms.{u,v,w,r} TV)
    {W : Type s} [Group W] [Fintype W] [MulAction W P.Levi] (M : P.Levi)
    (orders : P.OrbitOrders M W) (m : (P.term M).M.Index)
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (o : V) (R : Finset A) (a : P.Levi → Submodule ℝ A)
    (hR : IsRootSet R) (ha : ∀ L, IsLeviSpace R (a L)) (hp : ∀ L, a L ≠ centralSpace R)
    (C : CuspidalFamily V P.Levi) (pos : LeviPositions M a C W)
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (h : ∀ t, P.FiniteAt t) (hr : RelativeHeightSurjectivity.{u})
    (ho : GeometricExpansionStatement.{u,v,w,r})
    (J : ∀ i, Submodule ℂ (C.H i)) {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ C.H TV.space} (D : ProductEvaluation p X)

/-- The set of places in the restricted invariant sum, as indices in the product. -/
abbrev places : Finset V := distinguished V ((P.term M).embedding.map m)

include hr in
theorem relative_surjective (v : V) (_ : v.val.isRight) : Function.Surjective
    (projectRelative (algebraBaseMap F (AtPlace F v.val)) ((P.term M).embedding.map m)) :=
  hr.1 F (AtPlace F v.val) _ _ _ (((P.term M).M.component m).reductive)
    (G.component ((P.term M).embedding.index m)).reductive

include hR ha hp pos h hr ho in
/-- Equation (3.13) on the span of two-place products, from binary splitting,
comparison, and local lift and trace hypotheses. -/
theorem sub_par_trace (E : EpsilonData (P.places M m) J (P.term M).basis.Γ)
    (Y : TraceExpansion (P.term M).toCase ↥(P.places M m))
    (hy : Y.InvariantInput) (L : E.LocalLifts C.spaces Y.tests (P.term M).basis.invariant)
    (hc : ∀ N γ, (P.term N).coefficients.aEnd γ = (P.term N).coefficients.a γ)
    (hs : ∀ f, AtTwo C.spaces f → (∀ i, f i ∈ J i) →
      ∃ d : ∀ N, (P.term N).basis.Γ → PlaceFactors V,
        (∀ N γ, (d N γ).DifferenceInput o R (a N) ((P.term N).weighted γ (p f))
          ((P.term N).endoscopicWeighted γ (p f))) ∧
        (∀ N, PlaceFactors.Finite (P.term N).coefficients.a (d N)) ∧
        (∀ N ∈ orbit W M, contribution (P.term N).coefficients.a (d N) Finset.univ =
          contribution (P.term M).coefficients.a (d M) Finset.univ) ∧
        (∀ N γ, C.Factors f N (d N γ)) ∧
        (∀ N, relativeRank R (a N) < relativeRank R (a M) →
          ∀ γ, (d N γ).LowerComparison o False) ∧
        (∀ γ, LocalComparison ((P.term M).embedding.map m) B (d M γ) o False) ∧
        LocalValues (P.places M m) J E.a E.b E.loc f (d M))
    (t : TV.space) (ht : t ∈ twoPlaceZero p C.spaces Set.univ J) :
    P.endoscopicPar t - P.invariantPar t = (orders.relativeOrder : ℂ)⁻¹ *
      Y.hatInvariant (E.localized D t) := by
  rw [Y.hatInvariant_apply ho hy (E.localized D t) (L.invariant D t ht)]
  refine P.sub_par_epsilon M orders h D C.spaces J E ?_ t ht
  intro f hf hj
  obtain ⟨d, hd, hfin, horb, hfac, hl, hv, hvls⟩ := hs f hf hj
  exact ⟨d M, ⟨hvls, hfin M⟩, P.sub_par_reduction M orders m o R a hR ha hp C f hf p pos B
    (P.relative_surjective M m hr) (h _) hc d hd hfin horb hfac hl hv⟩

variable {S : V → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, C.H i →ₗ[ℂ] S i) (q : TV.space →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (H : (P.term M).Endo → V → EndoscopicHeights B)

/-- Further restrict the places for each auxiliary datum by local ellipticity. -/
abbrev auxiliaryPlaces (e : (P.term M).Endo) : Finset V :=
  ellipticPlaces ((P.term M).embedding.map m) (H e)

include hR ha hp pos h hr ho hq in
/-- Equation (3.14) on the intersection with the transfer kernel. The auxiliary
terms are indexed by the individual sets of elliptic places. -/
theorem stablePar_trace (hG : G.toMultipleGroup.IsQuasiSplit)
    (principal : ∀ N, (P.term N).Endo → Prop)
    (E : ∀ e, EpsilonData (P.auxiliaryPlaces M m B H e)
      (EpsilonData.stableDomain σ J (principal M e)) ↥((P.term M).endo e).basis.Δ)
    (Y : ∀ e, TraceExpansion ((P.term M).endo e).toCase ↥(P.auxiliaryPlaces M m B H e))
    (hy : ∀ e, (Y e).StableInput ((P.term M).endo e).quasiSplit)
    (L : ∀ e, (E e).LocalLifts C.spaces (Y e).tests
      (fun δ => ((P.term M).endo e).basis.endoscopic δ.val))
    (hb : ∀ e, principal M e → ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker ((E e).b i))
    (hs : G.toMultipleGroup.IsQuasiSplit → ∀ f, AtTwo C.spaces f → (∀ i, f i ∈ J i) →
      ∀ u, σ u (f u) = 0 →
      ∃ d : ∀ N (e : (P.term N).Endo), ↥((P.term N).endo e).basis.Δ → PlaceFactors V,
        (∀ N e δ, (d N e δ).StableInput o R (a N) u (principal N e)
          (((P.term N).endo e).stableWeighted δ (p f))) ∧
        (∀ N e, PlaceFactors.Finite (P.stableCoefficient N e) (d N e)) ∧
        (∀ N ∈ orbit W M, P.auxiliarySum N (d N) (fun _ => Finset.univ) =
          P.auxiliarySum M (d M) (fun _ => Finset.univ)) ∧
        (∀ N e δ, C.Factors f N (d N e δ)) ∧
        (∀ N, relativeRank R (a N) < relativeRank R (a M) →
          ∀ e δ, (d N e δ).LowerComparison u (principal N e)) ∧
        (∀ e δ, LocalComparison ((P.term M).embedding.map m) B (d M e δ) u (principal M e)) ∧
        (∀ e, LocalValues (P.auxiliaryPlaces M m B H e)
          (EpsilonData.stableDomain σ J (principal M e)) (E e).a (E e).b (E e).loc f (d M e)) ∧
        ∃ (s : (P.term M).Endo → V → Finset (Submodule ℝ B))
          (b : ∀ e : (P.term M).Endo, V → ↥((P.term M).endo e).basis.Δ → Submodule ℝ B → ℂ),
          ∀ e v, v ∈ P.places M m → ∀ δ, (H e v).Descent (s e v) (b e v δ) ((d M e δ).weighted v))
    (t : TV.space) (ht : t ∈ twoPlaceZero p C.spaces Set.univ J ⊓ LinearMap.ker q) :
    P.stablePar t = (orders.relativeOrder : ℂ)⁻¹ *
      ∑ e, (((P.term M).endo e).iota : ℂ) *
        (Y e).hatStable ((P.term M).endo e).quasiSplit ((E e).localized D t) := by
  refine (P.stablePar_epsilon M orders h D C.spaces J σ q hq (principal M)
    (P.auxiliaryPlaces M m B H) E hb ?_ t ht).trans ?_
  · intro f hf hj hu
    obtain ⟨u, hu⟩ := hu
    obtain ⟨d, hd, hfin, horb, hfac, hl, hv, hvls, s, b, hdsc⟩ := hs hG f hf hj u hu
    refine ⟨d M, fun e => ⟨hvls e, hfin M e⟩, ?_⟩
    rw [P.stablePar_reduction M orders m o R a hR ha hp C f hf p pos B
      (P.relative_surjective M m hr) u principal d hd hfin horb hfac hl hv]
    exact congrArg (_ * ·) (P.auxiliarySum_elliptic ((P.term M).embedding.map m) M (d M) H s b hdsc)
  · refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
    intro e _
    exact congrArg (_ * ·) ((Y e).hatStable_apply ho _ (hy e) ((E e).localized D t)
      ((L e).stable D σ q hq (hb e) t ht)).symm

end ParabolicTerms
end Langlands.Stabilization.Geometric
