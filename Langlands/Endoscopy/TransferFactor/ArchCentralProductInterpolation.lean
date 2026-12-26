import Langlands.Endoscopy.TransferFactor.ArchCentralInterpolation

/-! # Local expansions for interpolation at rational conorms -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Interpolates

variable {X R : Type*} {E : X → R → ℂ} {d : X → ℂ}

theorem const_mul (h : Interpolates E d) (z : ℂ) :
    Interpolates E (fun x => z * d x) := by
  intro s
  obtain ⟨c, hc⟩ := h s
  exact ⟨z • c, fun x hx => by rw [map_smul, hc x hx, smul_eq_mul]⟩

theorem sum {J : Type*} [Fintype J] {b : J → X → ℂ} (h : ∀ j, Interpolates E (b j)) :
    Interpolates E (fun x => ∑ j, b j x) := by
  intro s
  choose c hc using fun j => h j s
  refine ⟨∑ j, c j, fun x hx => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => hc j x hx

/-- The coefficients for a product row can be taken to be the products
of the local coefficients, with no nonemptiness condition on the row types. -/
theorem prod {I : Type*} [Fintype I] {R : I → Type*}
    {E : ∀ i, X → R i → ℂ} {d : I → X → ℂ} (h : ∀ i, Interpolates (E i) (d i)) :
    Interpolates (fun x (r : ∀ i, R i) => ∏ i, E i x (r i)) (fun x => ∏ i, d i x) := by
  classical
  intro s
  choose c hc using fun i => h i s
  refine ⟨∑ r ∈ Fintype.piFinset (fun i => (c i).support),
    Finsupp.single r (∏ i, c i (r i)), fun x hx => ?_⟩
  calc
    _ = ∑ r ∈ Fintype.piFinset (fun i => (c i).support),
        ∏ i, c i (r i) * E i x (r i) := by
      simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ r ∈ (c i).support, c i r * E i x r :=
      (Finset.prod_univ_sum (fun i => (c i).support) (fun i r => c i r * E i x r)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hc i x hx

end Interpolates

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals Stabilization.TwistedElliptic
open Global Centralizer GaloisH1 StableIndexCount OrbitalAverage
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Local
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K)

/-- A sample on either side of the transfer identity. -/
abbrev Sample := ManifoldTestFunction 𝓘(ℝ, L.C.V) (rationalPoints L.C.G) ⊕
  auxiliaryTests L.C.S L.C.W

def regular : L.Sample → L.Row → ℂ :=
  Sum.elim (fun f r => transferSum L.C.N L.C.D L.C.b r.δ.val r.R f)
    (fun g r => stableOrbitalIntegral L.C.S r.δ.val r.T g)

end Local

namespace Coordinates
variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}
  {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  {P : ∀ i, Local (positiveTwistedCentre θ) (K i)}
  {m : A.Measures D ha} (e : Coordinates P m)

/-- Local simultaneous expansions may be combined with common global weights.
Each term has its own local distributions on both sides of transfer. -/
theorem interpolate_products {J : Type*} [Fintype J] (a : J → ℂ)
    (b : J → ∀ i, (P i).Sample → ℂ)
    (h : ∀ j i, Interpolates (P i).regular (b j i)) :
    Interpolates (Sum.elim (sourceRows P) (targetRows P))
      (Sum.elim (fun f => ∑ j, a j * ∏ i, b j i (.inl (f i)))
        (fun g => ∑ j, a j * ∏ i, b j i (.inr (g i)))) := by
  let ev (i : I) : Sources P ⊕ Targets P → (P i).Sample :=
    Sum.elim (fun f => .inl (f i)) (fun g => .inr (g i))
  have hprod (j : J) := (Interpolates.prod fun i => (h j i).precomp (ev i)).const_mul (a j)
  have he : Sum.elim (sourceRows P) (targetRows P) =
      (fun x (r : Rows P) => ∏ i, (P i).regular (ev i x) (r i)) := by
    funext x
    cases x <;> rfl
  have hd : Sum.elim (fun f : Sources P => ∑ j, a j * ∏ i, b j i (.inl (f i)))
      (fun g : Targets P => ∑ j, a j * ∏ i, b j i (.inr (g i))) =
      (fun x => ∑ j, a j * ∏ i, b j i (ev i x)) := by
    funext x
    cases x <;> rfl
  rw [he, hd]
  exact Interpolates.sum hprod

/-- Finite expansions of special and stable orbitals in products of local
distributions. Both the weights and the interpolation at each place are
shared by the two sides. The expansion may depend on all orbital data. -/
def LocalExpansion : Prop :=
  ∀ (U : AdmissibleTriple D) (q : A.M.FPoints D), U.A.Links A D U.point q →
    ∀ r : A.OrbitalData D q, ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ∀ i, (P i).Sample → ℂ),
      (∀ j i, Interpolates (P i).regular (b j i)) ∧
      (∀ f : Sources P, U.pair.orbital (e.source f) = ∑ j, a j * ∏ i, b j i (.inl (f i))) ∧
      (∀ g : Targets P, r.orbital (e.target g) = ∑ j, a j * ∏ i, b j i (.inr (g i)))

theorem joint_of_localExpansion (h : e.LocalExpansion) : e.JointInterpolation := by
  intro U q link r
  obtain ⟨n, a, b, hb, hf, hg⟩ := h U q link r
  simp_rw [hf, hg]
  exact interpolate_products a b hb

theorem pureMatching_of_localExpansion (h : e.LocalExpansion) : e.PureMatching :=
  e.pureMatching_of_joint (e.joint_of_localExpansion h)

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
