import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.Endoscopy.WhittakerTwist
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.Group.GL.LocalFieldTopology

/-! # Finite inputs to the product argument of AGIKMS, Appendix E.3 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open Parameter Parameter.GlobalGL Parameter.LocalKind

universe u v w i j k l m

/-- A common test with nonzero twisted value. -/
def LocalFormPair.HasTwistedTest (P : LocalFormPair) : Prop :=
  ∃ x : P.Test, P.twisted x ≠ 0

/-- The available tests are spanned by one matched unit with both evaluations supplied. -/
def LocalFormPair.UnitLine (P : LocalFormPair) : Prop :=
  ∃ e : P.Test, P.twisted e = 1 ∧ P.stable e = 1 ∧ ∀ x : P.Test, ∃ c : ℂ, x = c • e

/-- Restrict to a matched unit line where justified. Everywhere else require
an extra local comparison and nonvanishing on the actual available tests. -/
def RetainedFinitePlacesStatement : Prop :=
  ∀ {A : Type i} {S : Type j} (F : LocalFormFamily.{u,v} A S) (useUnit : S → Prop),
    (∀ s, useUnit s → (F.finite s).UnitLine) →
    (∀ s, ¬ useUnit s → (F.finite s).twisted = (F.finite s).stable) →
    (∀ s, ¬ useUnit s → (F.finite s).HasTwistedTest) →
    (∀ s, (F.finite s).twisted = (F.finite s).stable) ∧
    (∀ s, (F.finite s).HasNonzeroTest)

/-- The two normalizations outside the retained set, tested on every finite subproduct. -/
def OmittedUnitProductsStatement : Prop :=
  ∀ {O : Type k} (P : O → LocalFormPair.{v}) (e : ∀ o, (P o).Test),
    (∀ o, (P o).twisted (e o) = 1) →
    (∀ o, (P o).stable (e o) = 1) →
    ∀ R : Finset O, (∏ o ∈ R, (P o).twisted (e o)) = 1 ∧
      (∏ o ∈ R, (P o).stable (e o)) = 1

/-- Only the finite comparison and cancellation inputs. -/
def FiniteLocalCancellationStatement : Prop :=
  RetainedFinitePlacesStatement.{u,v,i,j} ∧ OmittedUnitProductsStatement.{v,k}

/-- A sufficient unramified parameter condition on one component of a generic GL image.
The local correspondence, Weil group and inertia are supplied. -/
def UnramifiedFiniteImage {C : CuspidalData.{l}} (p : FormalSum C.Class)
    {W : Type w} [Group W] [TopologicalSpace W] (I : Subgroup W)
    (f : Components C nonarchimedean W) : Prop :=
  Generic p ∧ ∀ b ∈ localize f p,
    ∃ r : LRep nonarchimedean W b.m, lClassOf r = b.label ∧
      (∀ t ∈ I, lWeil r.val t = 1) ∧ (∀ d, r.val (deligneIn nonarchimedean W d) = 1)

/-- A unitary application checks every component above a retained place.
Places ramified in the CM extension require a separate local input.
`eligible` imposes the remaining conditions for using matched units. -/
example (H : RetainedFinitePlacesStatement.{u,v,i,j})
    {A : Type i} {S : Type j} (F : LocalFormFamily.{u,v} A S)
    {C : CuspidalData.{l}} (p : FormalSum C.Class)
    (above : S → Type m) [∀ s, Nonempty (above s)]
    (W : ∀ s, above s → Type w) [∀ s a, Group (W s a)] [∀ s a, TopologicalSpace (W s a)]
    (I : ∀ s a, Subgroup (W s a)) (f : ∀ s a, Components C nonarchimedean (W s a))
    (ramified eligible : S → Prop)
    (units : ∀ s, ¬ ramified s → eligible s →
      (∀ a, UnramifiedFiniteImage p (I s a) (f s a)) →
      (F.finite s).UnitLine)
    (atRamified : ∀ s, ramified s →
      (F.finite s).twisted = (F.finite s).stable ∧ (F.finite s).HasTwistedTest)
    (extra : ∀ s, ¬ ramified s →
      ¬ (eligible s ∧ ∀ a, UnramifiedFiniteImage p (I s a) (f s a)) →
      (F.finite s).twisted = (F.finite s).stable ∧ (F.finite s).HasTwistedTest) :
    (∀ s, (F.finite s).twisted = (F.finite s).stable) ∧
    (∀ s, (F.finite s).HasNonzeroTest) := by
  let useUnit := fun s => ¬ ramified s ∧ eligible s ∧
    ∀ a, UnramifiedFiniteImage p (I s a) (f s a)
  have other (s) (h : ¬ useUnit s) :
      (F.finite s).twisted = (F.finite s).stable ∧ (F.finite s).HasTwistedTest := by
    by_cases hr : ramified s
    · exact atRamified s hr
    · exact extra s hr (fun he => h ⟨hr, he⟩)
  exact H F useUnit (fun s h => units s h.1 h.2.1 h.2.2)
    (fun s h => (other s h).1) (fun s h => (other s h).2)

/-- Two retained places, one unit line and one independent comparison. -/
example (H : RetainedFinitePlacesStatement.{u,v,i,0})
    {A : Type i} (F : LocalFormFamily.{u,v} A Bool)
    (e : (F.finite false).Test)
    (ht : (F.finite false).twisted e = 1) (hs : (F.finite false).stable e = 1)
    (span : ∀ x : (F.finite false).Test, ∃ c : ℂ, x = c • e)
    (hextra : (F.finite true).twisted = (F.finite true).stable)
    (x : (F.finite true).Test) (hx : (F.finite true).twisted x ≠ 0) :
    (∀ s, (F.finite s).twisted = (F.finite s).stable) ∧
    (∀ s, (F.finite s).HasNonzeroTest) := by
  apply H F (fun s => s = false)
  · rintro _ rfl
    exact ⟨e, ht, hs, span⟩
  · rintro (_ | _) h
    · exact (h rfl).elim
    · exact hextra
  · rintro (_ | _) h
    · exact (h rfl).elim
    · exact ⟨x, hx⟩

section TwistedTest

open MeasureTheory HarmonicAnalysis BaseChange

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- With all GL tests available, interpolation gives a nonzero twisted test.
The same test witnesses stable nonvanishing under local comparison. -/
example {F : Type w} [Field F] {E : Type u} [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (hc : Continuous σ) (n : ℕ)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n E) V) (hπ : IsAdmissible π)
    (hirr : π.IsIrreducible)
    {U : Subgroup (GeneralLinear n E)} {ψ : U →* ℂˣ} {Ω : Whittaker.functionals U ψ π}
    (T : WhittakerTwist (glTwist σ n hσ) π Ω)
    (P : LocalFormPair.{k}) (q : P.Test →ₗ[ℂ] SchwartzBruhat (GeneralLinear n E))
    (hq : Function.Surjective q)
    (ht : ∀ x, P.twisted x = twistedDistribution μ π hπ T.op.toLinearMap (q x))
    (heq : P.twisted = P.stable) : P.HasTwistedTest ∧ P.HasNonzeroTest := by
  have hK := exists_compact_openSubgroup_symm_mem (glTwist σ n hσ)
    (continuous_glTwist σ n hσ hc) 2 (by decide) (fun g => glTwist_glTwist σ n hσ g)
  obtain ⟨f, hf⟩ := exists_twistedDistribution_test_values μ (glTwist σ n hσ) hK
    (ι := Unit) (V := fun _ => V) (fun _ => π) (fun _ => hπ) (fun _ => hirr)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun _ => T.op.toLinearMap) (fun _ g => LinearMap.ext (T.intertwine g))
    (fun _ => T.op.injective) (fun _ => 1)
  obtain ⟨x, hx⟩ := hq f
  have h : P.twisted x ≠ 0 := by
    rw [ht, hx, hf ()]
    exact one_ne_zero
  exact ⟨⟨x, h⟩, ⟨x, heq ▸ h⟩⟩

end TwistedTest

end Langlands.Endoscopy.Real
