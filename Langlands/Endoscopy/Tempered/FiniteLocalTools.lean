import Langlands.Endoscopy.Tempered.FiniteLocalDetectionStatement
import Langlands.Representation.Smooth.Contragredient.AdmissibleDualityProof
import Langlands.Representation.Whittaker.BruhatHeredityProof

/-! # Continuation and Whittaker heredity for the two finite geometries -/

noncomputable section
namespace Langlands.Endoscopy.Tempered.FiniteLocal
open Langlands.Endoscopy.Classification Induction Whittaker GenericIntertwining
open MeasureTheory Filter
open scoped Classical _root_.Topology

universe g r j

section Integral
variable {G M : Type g} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] {A : ParabolicModel G M} {H : OpenSubgroup G}
    {w : A.Lift} {D : Line A H w} {f f' : G → ℂ} {x : G} {a b : ℂ}

/-- Only the values on the translated radical affect this normalized evaluation. -/
theorem Formula.compare (ha : Formula D f x a) (hb : Formula D f' x b)
    (he : ∀ n : radical A, f (w.rep⁻¹ * n * x) = f' (w.rep⁻¹ * n * x)) : a = b := by
  let _ := D.meas
  obtain ⟨α, hα, cα, rfl, hA⟩ := ha
  obtain ⟨β, hβ, cβ, rfl, hB⟩ := hb
  have hg : LocalCoefficientGerm (fun _ => 1) α β D.s := by
    filter_upwards [hA, hB, D.nonzero] with z hz hz' hn
    obtain ⟨F, hF, _, hi⟩ := hz
    obtain ⟨F', hF', _, hi'⟩ := hz'
    have eq : F = F' := by
      funext y
      induction y using Quotient.inductionOn with
      | h n => rw [hF, hF']; exact congrArg (_ * ·) (he n)
    change 1 * β z = α z
    rw [one_mul]
    apply mul_left_cancel₀ hn
    rw [← hi, ← hi', eq]
  have h0 := hg.continueOn D.connected D.convergence D.zero (MeromorphicOn.const 1) hα hβ
  exact (tendsto_nhds_unique_of_eventuallyEq
    (cβ.tendsto.mono_left nhdsWithin_le_nhds) (cα.tendsto.mono_left nhdsWithin_le_nhds)
    (h0.mono fun z hz => (one_mul (β z)).symm.trans hz)).symm

theorem formula_zero (D : Line A H w) (x : G) : Formula D (fun _ => 0) x 0 := by
  let _ := D.meas
  refine ⟨fun _ => 0, MeromorphicOn.const 0, continuousAt_const, rfl, ?_⟩
  filter_upwards with z
  exact ⟨fun _ => 0, fun _ => (mul_zero _).symm, integrable_zero _ _ _, by simp⟩

theorem onH_apply (H : OpenSubgroup G) (f : H → ℂ) (x : H) : onH H f x = f x := by
  simp [onH, x.property]

end Integral

/-- Test vector identities on the smooth dual of the inducing representation. -/
theorem separate {M : Type g} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    (hc : ∀ K : OpenSubgroup M, ∃ L : OpenSubgroup M, IsCompact (L : Set M) ∧ L ≤ K)
    {ρ : Representation ℂ M V} (hs : IsSmooth ρ) {x y : V}
    (he : ∀ ℓ : SmoothDual ρ, ℓ.val x = ℓ.val y) : x = y := by
  apply smoothBidual_injective_of_compact_cofinal hc ρ hs
  exact Subtype.ext (LinearMap.ext he)

/-- Identify the Whittaker spaces using the open Bruhat cell. -/
theorem GenericData.heredity {G M : Type g} [Group G] [TopologicalSpace G] [Group M]
    {P : Subgroup G} {q : P →* M} {δ : SmoothCharacter ℂ P} {J : Type j} {V : J → Type r}
    [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)] {π : ∀ d, Representation ℂ M (V d)}
    (D : GenericData P q δ π) [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] (d : J) :
    Nonempty (functionals D.Uₘ D.χₘ (π d) ≃ₗ[ℂ]
      functionals D.U D.χ (normalizedSmoothInduced P δ ((π d).comp q))) :=
  bruhatHeredity P D.U q δ D.χ D.Uₘ D.χₘ (π d) D.closed D.unip D.compact
    D.limit D.kernel D.cells (D.smooth d)

end Langlands.Endoscopy.Tempered.FiniteLocal
