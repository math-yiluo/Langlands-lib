import Langlands.Stabilization.Geometric.LeviGermTensor
import Langlands.Stabilization.Geometric.LeviHeightOrbits
import Langlands.Stabilization.Geometric.OrbitalCoordinates

/-! # Products of singular local coordinates on a central height domain -/

noncomputable section
set_option autoImplicit false
open Filter Langlands.Global Langlands.TraceFormula MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u t s r k b e

namespace Langlands.Stabilization.Geometric

open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V}

/-- A family of local geometric distributions together with the lifts and
measures used to read their regular germs on a common height domain. -/
structure HeightGerm (W : GlobalCentralTorus M) (V : Finset (Place F)) where
  A : V → Tests.{s,t}
  L : ∀ w, Filter (A w).Index
  d : ∀ w, geometricAt (A w) (L w)
  B : HeightOrbits W (fun w => (A w).Index)

namespace HeightGerm

variable (R : HeightGerm W V)

/-- Apply the local geometric distributions to an orbital germ of a product. -/
def evaluate : Germ (Filter.pi R.L) ℂ →ₗ[ℂ] ℂ :=
  (GermTensor.geometric R.A R.L (fun _ => LinearMap.id) R.d).choose

@[simp] theorem evaluate_product (f : ∀ w, (R.A w).Q) :
    R.evaluate (GermTensor.toGerm (Filter.pi R.L)
      (fun x => ∏ w, (R.A w).eval (x w) (f w))) = ∏ w, (R.d w).val (f w) :=
  (GermTensor.geometric R.A R.L (fun _ => LinearMap.id) R.d).choose_spec f

/-- Algebraic linear form obtained from the normalized integrals. We use
it on the span where the integrals converge near the germ and the resulting
germ is a sum of products. -/
def form (T : GeometricTests ζ V) : T.space →ₗ[ℂ] ℂ :=
  R.evaluate.comp ((GermTensor.toGerm (Filter.pi R.L)).comp (R.B.values T))

theorem form_eq_of_eventually {f g : T.space}
    (h : R.B.values T f =ᶠ[Filter.pi R.L] R.B.values T g) : R.form T f = R.form T g :=
  congrArg R.evaluate h.germ_eq

theorem form_eq_invariant_germ {D : DistributionBasis ζ V T}
    (c : (∀ w, (R.A w).Index) → ζ.OrbitalClass V)
    (hc : ∀ᶠ a in Filter.pi R.L,
      D.OrbitalRatio (c a) (R.B.measure T.arch a) (∏ w, R.B.ratio w (a w))) (f : T.space) :
    R.form T f = R.evaluate (GermTensor.toGerm (Filter.pi R.L)
      (fun a => D.invariant (D.orbital (c a)) f)) :=
  congrArg R.evaluate (EventuallyEq.germ_eq (hc.mono fun _ h => R.B.values_eq_invariant h f))

variable {Γ : V → Type r} {v : V} (P : HeightDomainProducts T Γ v)

/-- The analytic and algebraic data at each place. Integrability and the
local orbital formula are only needed eventually in the given local filter. -/
structure Realization (q : ∀ w, Γ w) where
  r : ∀ w : V, P.H w →ₗ[ℂ] (M.factorPoints R.B.i w.val → ℂ)
  cl : ∀ w, P.H w →ₗ[ℂ] (R.A w).Q
  restrict : ∀ w f (g : W.domain V (M.indices V R.B.i)),
    P.r w f ⟨_,g⟩ = r w f (g.val w)
  regular : ∀ w (f : P.H w), (∀ h : w = v, h ▸ f ∈ P.C) → ∀ᶠ a in R.L w,
    Integrable (twistedOrbitFunction (MonoidHom.id _) (R.B.y w a) (r w f)) (R.B.m w a).ν ∧
      orbitalIntegral (R.B.y w a) (R.B.m w a).ν (r w f) =
        (R.B.ratio w a : ℂ) * (R.A w).eval a (cl w f)
  singular : ∀ w (f : P.H w), (∀ h : w = v, h ▸ f ∈ P.C) →
    (R.d w).val (cl w f) = P.o w f (q w)

variable {P R} {q : ∀ w, Γ w} (U : R.Realization P q)

/-- Convergence and equality of the normalized germ with a product of local germs. -/
theorem Realization.regular_product (f : ∀ w, P.H w) (hf : f v ∈ P.C) :
    let g : T.space := ⟨domainProduct P.r f, P.compactMem f hf⟩
    ∀ᶠ a in Filter.pi R.L, g ∈ convergent T (R.B.measure T.arch a) ∧
      R.B.values T g a = ∏ w, (R.A w).eval (a w) (U.cl w (f w)) := by
  let g : T.space := ⟨domainProduct P.r f, P.compactMem f hf⟩
  have hr : R.B.Represents g (fun w => U.r w (f w)) := fun y =>
    Finset.prod_congr rfl fun w _ => U.restrict w (f w) y
  have h := Filter.eventually_pi (fun w => U.regular w (f w) (by intro h; subst w; exact hf))
  refine h.mono fun a ha => ?_
  exact ⟨R.B.converges (a := a) hr (fun w => (ha w).1),
    R.B.product_value (a := a) hr (fun w => (ha w).1) _ (fun w => (ha w).2)⟩

include U in
theorem Realization.compact (f : ∀ w, P.H w) (hf : f v ∈ P.C) :
    R.form T ⟨domainProduct P.r f, P.compactMem f hf⟩ = ∏ w, P.o w (f w) (q w) := by
  refine Eq.trans ?_ ((R.evaluate_product (fun w => U.cl w (f w))).trans ?_)
  · exact congrArg R.evaluate (EventuallyEq.germ_eq ((U.regular_product f hf).mono fun _ h => h.2))
  · exact Finset.prod_congr rfl fun w _ => U.singular w (f w) (by intro h; subst w; exact hf)

variable {I : Type*} (R : I → HeightGerm W V) (loc : I → ∀ w, Γ w)

theorem compactFactors (U : ∀ a, (R a).Realization P (loc a)) :
    P.CompactFactors loc (fun a => (R a).form T) := fun f hf a => (U a).compact f hf

theorem product (U : ∀ a, (R a).Realization P (loc a)) (f : ∀ w, P.H w) (a : I) :
    (R a).form T (P.tests.prod f) = ∏ w, P.o w (f w) (loc a w) :=
  P.product loc _ (compactFactors R loc U) f a

/-- Independence on the product span from the choice of lift families,
filters, and extensions giving the same local coordinates. -/
theorem agree_on_span (U : ∀ a, (R a).Realization P (loc a))
    (S : I → HeightGerm W V) (U' : ∀ a, (S a).Realization P (loc a))
    (a : I) {g : T.space} (hg : g ∈ Submodule.span ℂ (Set.range P.tests.prod)) :
    (R a).form T g = (S a).form T g := by
  induction hg using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨f, rfl⟩ := hm
    exact (product R loc U f a).trans (product S loc U' f a).symm
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, hx]

end HeightGerm

namespace EpsilonData

variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {s₀ : Finset V} {J : ∀ i, Submodule ℂ (H i)} {I : Type*} (E : EpsilonData s₀ J I)
    (C : ∀ i, Submodule ℂ (H i)) (P : ∀ v : s₀, HeightDomainProducts T E.Γ v.val)

/-- Construct the product and lifting data from local coordinates and
local realizations of the germ distributions. -/
def localLiftsOfHeightGerms (R : I → HeightGerm W V)
    (U : ∀ v a, (R a).Realization (P v) (E.loc a))
    (ordinary : ∀ (v : s₀) i, i ≠ v.val →
      OrbitalCoordinate.{r,k} (C i) ((P v).cusp i) (E.b i) ((P v).o i))
    (weighted : ∀ v : s₀,
      OrbitalCoordinate.{b,e} ((C v).comap (J v).subtype) ((P v).cusp v) (E.a v) ((P v).o v)) :
    E.LocalLifts C (fun v => (P v).tests) (fun a => (R a).form T) :=
  E.localLiftsOfCoordinates C P _ (fun v => HeightGerm.compactFactors R E.loc (U v))
    ordinary weighted

end EpsilonData

end Langlands.Stabilization.Geometric
