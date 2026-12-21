import Langlands.Ngo.Counting.SimpleCharacters
import Langlands.Ngo.Counting.SmoothFrobenius
import Langlands.Ngo.Counting.LisseFactors

/-! # Independence of the Frobenius traces of irreducible lisse sheaves -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry ProEtale Scheme.FiniteEtale LisseMonodromy Filter

namespace Langlands.Ngo.Counting

universe u

variable {I : Type*} [Fintype I] {k : Type u} [Field k] [Finite k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [Smooth p] [ConnectedSpace S] [QuasiCompact p]
    {ℓ : ℕ} [Fact ℓ.Prime] (A : I → LisseSheaf ℓ S) (c : I → ℤ)

/-- Integral linear combination of arithmetic traces at one closed point. -/
def lisseTraceSum (x : S.finitePoints) (m : ℕ) : PadicAlgCl ℓ :=
  ∑ i, c i • lissePointPowerTrace p (smoothMonodromy p ℓ) (A i) x m

/-- One may discard a finite initial segment of powers separately at each point. -/
theorem lisseTraceSum_eventually (t : Spec (.of (AlgebraicClosure k)) ⟶ S)
    (hir : ∀ i, IsIrreducibleAdicLocalSystem (A i).obj)
    (hin : ∀ i j, (A i ≅ A j) → i = j)
    (h : ∀ x, ∀ᶠ m in atTop, lisseTraceSum p A c x m = 0) : ∀ i, c i = 0 := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  let M := smoothMonodromy p ℓ
  have hM : M.IsEquivalenceAt t := smoothMonodromy_equivalence p t
  choose N hN using fun x => eventually_atTop.1 (h x)
  refine simple_character_sum_dense (fun i => monodromyAction M t (A i))
    (fun i => monodromyAction_continuous M t (A i) hM)
    (fun i => (hM.isIrreducibleAdicLocalSystem_iff (A i)).mp (hir i)) ?_ c
    (dense_frobeniusPowerClasses p t N) ?_
  · intro i j e
    obtain ⟨f, hf⟩ := hM.full (G := A i) (H := A j) e.toLinearEquiv.toLinearMap
      e.toIntertwiningMap.isIntertwining
    have : IsIso f := hM.isIso_of_bijective f (by rw [hf]; exact e.toLinearEquiv.bijective)
    exact hin i j (asIso f)
  · rintro _ ⟨⟨x, n⟩, τ, rfl⟩
    refine Eq.trans ?_ (hN x (N x + n + 1) (by omega))
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (c i • ·) (character_at_transport t M (A i) τ _)

end Langlands.Ngo.Counting
