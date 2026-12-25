import Langlands.Stabilization.Local.Weighted.Expansions.CoefficientLaws
import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.RigidityProof
import Mathlib.RingTheory.Flat.Basic

/-! # Detecting logarithmic coefficients by testing their scalar germs

The annihilator inclusion and projection of Mœglin–Waldspurger, vol. 1, II.3.1–2
(printed pp. 279–280), injectivity of the test pairing on finite-dimensional
coefficient spaces, and the resulting uniqueness of coefficients in `U_J`, deduced from
the germ uniqueness II.3.1(2) (printed p. 278). -/

open Filter Topology Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w w'

/-- Image containment gives the annihilator inclusion; the projection is surjective and
compatible with matching tests. -/
theorem testProjection : TestProjectionStatement.{u,v,w,w'} := by
  intro V _ _ D _ _ T _ _ T' _ _ r r'
  constructor
  · intro h d hd
    change r'.flip d = 0 at hd
    change r.flip d = 0
    ext t
    obtain ⟨t', ht⟩ := h (LinearMap.mem_range_self r t)
    change r t d = 0
    rw [← ht]
    exact DFunLike.congr_fun hd t'
  intro h
  constructor
  · apply LinearMap.lTensor_surjective
    intro x
    obtain ⟨d, rfl⟩ := (testAnnihilator r).mkQ_surjective x
    exact ⟨(testAnnihilator r').mkQ d, rfl⟩
  intro t t' he x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul v q =>
    obtain ⟨d, rfl⟩ := (testAnnihilator r').mkQ_surjective q
    change r t d • v = r' t' d • v
    rw [he]

/-- Flatness over `ℂ` and bijectivity of the contraction for finite-dimensional `V`. -/
theorem testInjection : TestInjectionStatement.{u,v,w} := by
  intro V _ _ _ D _ _ T _ _ r
  have hi : Function.Injective (evaluateQuotient r) :=
    Subtype.val_injective.comp r.flip.quotKerEquivRange.injective
  have ht := Module.Flat.rTensor_preserves_injective_linearMap (M := V) (evaluateQuotient r) hi
  have hc := (dualTensorHom_bijective_of_finite_projective_right (R := ℂ) (M := T) (N := V)).1
  exact hc.comp (ht.comp (TensorProduct.comm ℂ V (D ⧸ testAnnihilator r)).injective)

section Germs

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]

/-- A coefficient space for a smaller root family lies in the logarithmic span of the larger. -/
lemma U_le_logSpan {S S' : Finset (I → ℤ)} (h : S' ⊆ S) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    U F S' n J ≤ (logSpan F S).map (germ F I) := by
  apply Submodule.map_mono
  apply Submodule.span_mono
  rintro _ ⟨α, hα, _, rfl⟩
  by_cases hn : n = 0
  · subst n
    have he : (monomial α : Torus F I → ℂ) = 1 := by ext; simp [monomial]
    rw [he]
    exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨n, Nat.pos_of_ne_zero hn, α,
    ⟨fun i => h (hα.1 i), hα.2⟩, rfl⟩

/-- On the logarithmic span, equivalence of germs is equality, by `germUniqueness`. -/
lemma germEquivalent_iff [CharZero F] {S : Finset (I → ℤ)} (hS : 0 ∉ S)
    {d : Torus F I → ℝ} (hd : IsRadius d)
    (hB : ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝 1, d a ≤ B * coordinateRadius a)
    {x y : Germ (atOne F I) ℂ} (hx : x ∈ (logSpan F S).map (germ F I))
    (hy : y ∈ (logSpan F S).map (germ F I)) :
    GermEquivalent S d x y ↔ x = y := by
  constructor
  · rintro ⟨f, g, rfl, rfl, h⟩
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply germUniqueness F I S hS d hd hB
    · rw [map_sub]
      exact Submodule.sub_mem _ hx hy
    · unfold Equivalent
      rw [sub_zero]
      exact h
  · rintro rfl
    obtain ⟨f, _, rfl⟩ := hx
    refine ⟨f, f, rfl, rfl, 1, one_pos, ?_⟩
    intro c _
    refine ⟨1, one_pos, Eventually.of_forall fun a _ => ?_⟩
    simpa using hd.1 a

end Germs

/-- Equivalence of every tested value detects the tensor, by `testInjection` for `U_J`. -/
theorem testUniqueness : TestUniquenessStatement.{u,v,w} := by
  intro F _ _ _ _ _ I _ S hS d hd hB S' hsub n J D _ _ T _ _ r x y
  have := U_finite F S' n J
  have he (a b : U F S' n J) : GermEquivalent S d a.val b.val ↔ a = b :=
    (germEquivalent_iff hS hd hB (U_le_logSpan hsub n J a.property)
      (U_le_logSpan hsub n J b.property)).trans Subtype.val_inj
  constructor
  · intro h
    apply testInjection _ D T r
    exact LinearMap.ext fun t => (he _ _).mp (h t)
  · rintro rfl t
    exact (he _ _).mpr rfl

/-- The projection, injectivity and uniqueness assertions together. -/
theorem coefficientLaws : CoefficientLawsStatement.{u,v,w,w'} :=
  ⟨testProjection, testInjection, testUniqueness⟩

end Langlands.Stabilization.Local.Weighted.Expansions
