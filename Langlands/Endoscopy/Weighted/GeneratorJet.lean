import Langlands.Endoscopy.Weighted.InvariantIntegral
import Langlands.Ngo.ToralGenerators

/-! # Checking quotient jets on basic invariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Ngo

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K]

/-- The values of two points agree to depth `d` on all functions of the affine algebra. -/
def JetValues (v : AddValuation K (WithTop ℝ)) (d : WithTop ℝ) (f g : A →ₐ[k] K) : Prop :=
  ∀ a, d ≤ v (f a - g a)

namespace JetValues
variable {v : AddValuation K (WithTop ℝ)} {d : WithTop ℝ} {f g : A →ₐ[k] K}

theorem integral (h : JetValues v d f g) (hd : 0 ≤ d) (hf : ∀ a, 0 ≤ v (f a)) (a : A) :
    0 ≤ v (g a) := by
  simpa using v.map_le_sub (hf a) (hd.trans (h a))

theorem on_adjoin [Finite k] (hd : 0 ≤ d) {s : Set A}
    (hf : ∀ a ∈ s, 0 ≤ v (f a)) (h : ∀ a ∈ s, d ≤ v (f a - g a))
    {a : A} (ha : a ∈ Algebra.adjoin k s) : 0 ≤ v (f a) ∧ d ≤ v (f a - g a) := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact ⟨hf a ha, h a ha⟩
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    refine ⟨?_, by simp⟩
    by_cases hr : r = 0
    · simp [hr]
    exact (LeviInvariantJet.constant k v hr).ge
  | add a b _ _ ha hb =>
    rw [map_add f, map_add g, add_sub_add_comm]
    exact ⟨v.map_le_add ha.1 hb.1, v.map_le_add ha.2 hb.2⟩
  | mul a b _ _ ha hb =>
    have hgb : 0 ≤ v (g b) := by simpa using v.map_le_sub hb.1 (hd.trans hb.2)
    rw [map_mul f, map_mul g, v.map_mul]
    refine ⟨add_nonneg ha.1 hb.1, ?_⟩
    rw [show f a * f b - g a * g b = f a * (f b - g b) + (f a - g a) * g b by ring]
    apply v.map_le_add
    · rw [v.map_mul]
      exact hb.2.trans (le_add_of_nonneg_left ha.1)
    · rw [v.map_mul]
      exact ha.2.trans (le_add_of_nonneg_right hgb)

theorem of_generators [Finite k] (hd : 0 ≤ d) {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    (hf : ∀ a ∈ s, 0 ≤ v (f a)) (h : ∀ a ∈ s, d ≤ v (f a - g a)) :
    JetValues v d f g :=
  fun a => (on_adjoin hd hf h (a := a) (by rw [hs]; trivial)).2

theorem of_polynomial [Finite k] (hd : 0 ≤ d) {ι : Type*}
    (e : MvPolynomial ι k ≃ₐ[k] A)
    (hf : ∀ i, 0 ≤ v (f (e (MvPolynomial.X i))))
    (h : ∀ i, d ≤ v (f (e (MvPolynomial.X i)) - g (e (MvPolynomial.X i)))) :
    JetValues v d f g := by
  have hs : Algebra.adjoin k (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  have hj : JetValues v d (f.comp e.toAlgHom) (g.comp e.toAlgHom) := by
    apply of_generators hd hs
    · rintro _ ⟨i, rfl⟩
      exact hf i
    · rintro _ ⟨i, rfl⟩
      exact h i
  intro a
  obtain ⟨p, rfl⟩ := e.surjective a
  exact hj p

end JetValues

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y}
  {v : AddValuation K (WithTop ℝ)} {d : WithTop ℝ}
  {f g : toralInvariants k P →ₐ[k] K}

/-- Testing on any one system of homogeneous generators is sufficient. -/
theorem jetValues_iff_generators [Finite k] (hd : 0 ≤ d) (T : ToralGenerators k P)
    (hf : ∀ i, 0 ≤ v (f (T.equiv (MvPolynomial.X i)))) :
    JetValues v d f g ↔
      ∀ i, d ≤ v (f (T.equiv (MvPolynomial.X i)) - g (T.equiv (MvPolynomial.X i))) :=
  ⟨fun h i => h (T.equiv (MvPolynomial.X i)), JetValues.of_polynomial hd T.equiv hf⟩

end Langlands.Endoscopy.Weighted
