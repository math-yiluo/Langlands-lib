import Langlands.Stabilization.Ordinary.Local.AbsoluteWeilInflation
import Langlands.Stabilization.Ordinary.Local.WeilLevelAbelianizationProof
import Langlands.Stabilization.Ordinary.Local.RelativeWeilInflationProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapPlaceConjugacy
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof

/-! # Passing from the absolute to the relative Weil restriction kernel -/

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open Langlands.ClassFieldTheory.Global Langlands.Endoscopy.TwistedConjugacy Filter
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace AbsoluteWeilInflation

section Descent

variable {W R Γ : Type u} [Group W] [Group R] [Group Γ]
  {A : Type w} [CommGroup A] [MulDistribMulAction W A] [MulDistribMulAction R A]

private theorem factor [TopologicalSpace W] [IsTopologicalGroup W] [TopologicalSpace R]
    [TopologicalSpace A] [T2Space A] (p : W →* R) (q : R →* Γ)
    (hp : Topology.IsQuotientMap p)
    (hk : p.ker = (⁅(q.comp p).ker, (q.comp p).ker⁆).topologicalClosure)
    (ha : ∀ g : W, ∀ a : A, g • a = p g • a)
    (hu : ∀ g : W, q (p g) = 1 → ∀ a : A, g • a = a)
    (z : Cocycle W A) (hz : Continuous z.val) :
    ∃ b : Cocycle R A, Continuous b.val ∧ (∀ g, b.val (p g) = z.val g) ∧
      (Quotient.mk (cohomologySetoid R A) b = neutral R A ↔
       Quotient.mk (cohomologySetoid W A) z = neutral W A) := by
  let U := (q.comp p).ker
  let f : U →* A := MonoidHom.mk' (fun g : U => z.val g.val) (by
    intro x y
    rw [Subgroup.coe_mul, z.property, hu _ x.property])
  have hsub : (↑⁅U, U⁆ : Set W) ⊆ {x | z.val x = 1} := by
    rw [← U.map_subtype_commutator]
    rintro _ ⟨y, hy, rfl⟩
    exact Abelianization.commutator_subset_ker f hy
  have hc := closure_minimal hsub (isClosed_eq hz continuous_const)
  obtain ⟨b, ⟨hb, hn⟩, _⟩ := ((frobeniusDetection.{u,u,w}).1 W R p hp.surjective
    A ha Set.univ (by simp) z hz).mp (by
      intro x _
      refine ⟨1, ?_⟩
      rw [smul_one, inv_mul_cancel]
      exact hc (hk ▸ x.property : x.val ∈ (⁅U, U⁆).topologicalClosure))
  refine ⟨b, hp.continuous_iff.mpr ?_, hb, hn⟩
  rwa [show b.val ∘ p = z.val from funext hb]

private theorem conjugate_neutral {X : Type*} (b : Cocycle R A) (f g : X → R) (t : R)
    (ht : ∀ x, g x = t * f x * t⁻¹) (h : ∃ a : A, ∀ x, b.val (f x) = a⁻¹ * (f x • a)) :
    ∃ a : A, ∀ x, b.val (g x) = a⁻¹ * (g x • a) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(t • a) * (b.val t)⁻¹, fun x => ?_⟩
  have he : g x * t = t * f x := by rw [ht, inv_mul_cancel_right]
  have H := congrArg b.val he
  rw [b.property, b.property, ha, smul_mul', smul_inv', ← mul_smul, ← he, mul_smul] at H
  rw [smul_mul', smul_inv', mul_inv_rev, inv_inv, eq_mul_inv_iff_mul_eq.mpr H]
  group

private theorem compare_neutral {X : Type*} (p : W →* R)
    (ha : ∀ g : W, ∀ a : A, g • a = p g • a)
    (z : Cocycle W A) (b : Cocycle R A) (hb : ∀ g, b.val (p g) = z.val g)
    (f : X → W) (g : X → R) (t : R) (ht : ∀ x, g x = t * p (f x) * t⁻¹) :
    (∃ a : A, ∀ x, b.val (g x) = a⁻¹ * (g x • a)) ↔
      ∃ a : A, ∀ x, z.val (f x) = a⁻¹ * (f x • a) := by
  have he : (∃ a : A, ∀ x, b.val (p (f x)) = a⁻¹ * (p (f x) • a)) ↔
      ∃ a : A, ∀ x, z.val (f x) = a⁻¹ * (f x • a) := by simp only [hb, ha]
  refine Iff.trans ⟨conjugate_neutral b g (p ∘ f) t⁻¹ ?_, conjugate_neutral b (p ∘ f) g t ht⟩ he
  intro x
  rw [ht, Function.comp_apply]
  group

private theorem compare_descent [MulDistribMulAction Γ A]
    (p : W →* R) (q : R →* Γ) (hp : Function.Surjective p)
    (z : Cocycle W A) (b : Cocycle R A) (hb : ∀ g, b.val (p g) = z.val g)
    (hn : Quotient.mk (cohomologySetoid R A) b = neutral R A ↔
      Quotient.mk (cohomologySetoid W A) z = neutral W A) :
    (∃! d : Cocycle Γ A, (∀ g, d.val (q g) = b.val g) ∧
      (Quotient.mk (cohomologySetoid Γ A) d = neutral Γ A ↔
       Quotient.mk (cohomologySetoid R A) b = neutral R A)) ↔
    ∃! d : Cocycle Γ A, (∀ g, d.val (q.comp p g) = z.val g) ∧
      (Quotient.mk (cohomologySetoid Γ A) d = neutral Γ A ↔
       Quotient.mk (cohomologySetoid W A) z = neutral W A) := by
  have eq (d : Cocycle Γ A) : (∀ g, d.val (q g) = b.val g) ↔
      ∀ g, d.val (q.comp p g) = z.val g := by
    rw [hp.forall]
    simp only [hb, MonoidHom.comp_apply]
  simp only [eq, hn]

end Descent

variable {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
  {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c F Ω h) (K : FiniteGaloisIntermediateField F Ω)

private theorem quotient_level (hs : ∀ L, Function.Surjective (S.toLevel L)) :
    Topology.IsQuotientMap (S.levelHom K) := by
  rw [show krullTopology F K = relativeGaloisTopology F K from DiscreteTopology.eq_bot]
  let := relativeGaloisTopology F K
  exact (weilLevelAbelianization c F Ω h S hs K).1.isQuotientMap (S.toLevel K).continuous (hs K)

set_option maxHeartbeats 1000000 in
/-- The projection of a local-to-global map is conjugate to a relative map for
each prescribed place above the given one. -/
theorem local_at (v : FinitePlace F)
    (θ : Langlands.Weil.Local.localWeilGroup (padicField v) →ₜ* S.WeilGroup)
    (hθ : S.IsLocalWeilMap v θ) (w : FinitePlacesAbove K v) :
    ∃ (r : Langlands.LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v w.val))
      (x : RelativeWeilGroup c F K), IsLocalRelativeWeilMap v w.val r (S.conjLevelMap K x θ) := by
  obtain ⟨w₀, r₀, y, hy⟩ := hθ K
  obtain ⟨r, hr, _⟩ := Langlands.LocalClassField.geometricWeilReciprocityExistenceUniqueness _
    (towerPadicField v w.val) (towerPadicField v w.val).canonicalTopologicalData
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq_of_normal (globalClosureEmbedding v w₀.val)
    (globalClosureEmbedding v w.val)
  obtain ⟨s, hs⟩ := projection_surjective c F K σ⁻¹
  refine ⟨r, s * y, ?_⟩
  have he : S.conjLevelMap K (s * y) θ = conjugateLocalMap s (S.conjLevelMap K y θ) := by
    refine ContinuousMonoidHom.ext fun g => ?_
    rw [conjugateLocalMap_apply, S.conjLevelMap_apply, S.conjLevelMap_apply]
    group
  rw [he]
  exact isLocalRelativeWeilMap_conjugate hy hr σ hσ s hs

end AbsoluteWeilInflation

open AbsoluteWeilInflation

set_option maxHeartbeats 2400000 in
/-- Local neutrality at split places detects inflation from the finite Galois layer. -/
theorem absoluteWeilInflation : AbsoluteWeilInflationStatement.{u,v,w} := by
  classical
  intro c F _ _ Ω _ _ h S hs θ hθ K A _ _ _ _ _ _ I e π ha z hz localNeutral descends
  let p := S.levelHom K
  let q := projection c F K
  let := MulDistribMulAction.compHom A q
  have ha' : ∀ g : S.WeilGroup, ∀ a : A, g • a = p g • a := ha
  have hu (g : S.WeilGroup) (hg : q (p g) = 1) (a : A) : g • a = a := by
    rw [ha, show π g = 1 from hg, one_smul]
  obtain ⟨b, hb, he, hn⟩ := factor p q (quotient_level S K hs)
    (weilLevelAbelianization c F Ω h S hs K).2 ha' hu z hz
  choose r x hι using fun (v : FinitePlace F) (w : FinitePlacesAbove K v) =>
    local_at S K v (θ v) (hθ v) w
  let ι := fun v w => S.conjLevelMap K (x v w) (θ v)
  let N := fun v : FinitePlace F => ∀ w : FinitePlacesAbove K v,
    ∃ a : A, ∀ g, b.val (ι v w g) = a⁻¹ * (ι v w g • a)
  have hN : N = localNeutral := by
    funext v
    apply propext
    have hloc (w : FinitePlacesAbove K v) :
        (∃ a : A, ∀ g, b.val (ι v w g) = a⁻¹ * (ι v w g • a)) ↔ localNeutral v :=
      compare_neutral p ha' z b he (θ v) (ι v w) (x v w) (fun _ => rfl)
    obtain ⟨w, _⟩ := hθ v K
    exact ⟨fun H => (hloc w).mp (H w), fun H w' => (hloc w').mpr H⟩
  let D := ∃! d : Cocycle (K ≃ₐ[F] K) A, (∀ g, d.val (q g) = b.val g) ∧
    (Quotient.mk (cohomologySetoid (K ≃ₐ[F] K) A) d = neutral (K ≃ₐ[F] K) A ↔
      Quotient.mk (cohomologySetoid (RelativeWeilGroup c F K) A) b =
        neutral (RelativeWeilGroup c F K) A)
  have hD : D = descends := propext (compare_descent p q (hs K) z b he hn)
  rw [← hN, ← hD]
  exact relativeWeilInflation F K c r ι hι A I e (fun _ _ => rfl) b hb

end Langlands.Stabilization.Ordinary.Local
