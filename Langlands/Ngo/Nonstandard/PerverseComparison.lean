import Langlands.Ngo.Nonstandard.Transverse
import Langlands.Ngo.Nonstandard.SupportRestriction
import Langlands.Ngo.Counting.PerverseLisse

/-! # Stable comparison from the transverse locus to the good open -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

universe u v

open AlgebraicGeometry CategoryTheory ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
  [Fact (ringChar k ≠ ℓ)] {U X : Scheme.{u}} [ConnectedSpace U]
  (d : ℕ) (p : U ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
  (t : Spec (.of (AlgebraicClosure k)) ⟶ U) (A B : ℤ → LisseSheaf ℓ U)

/-- Realization of the arithmetic lisse semisimplifications in perverse grading.
The ordinary complex for perverse degree `i` is shifted back by `i`, so its
contribution is in ordinary degree `i - d`. -/
def TransverseModel (d : ℕ) (p : U ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (t : Spec (.of (AlgebraicClosure k)) ⟶ U) (A : ℤ → LisseSheaf ℓ U)
    (K : ℤ → Heart ℓ U) : Prop :=
  ∀ i, LissePerverseModel d (smoothMonodromy p ℓ) t (A (i - d)) (K i)

theorem exists_common_transverseModel [SmoothOfRelativeDimension d p] [IsSeparated p]
    (h : ∀ y, TransverseAt p y (smoothMonodromy p ℓ) A B) :
    ∃ K, TransverseModel d p t A K ∧ TransverseModel d p t B K := by
  obtain ⟨D, hD⟩ := smooth_common_lisseModel_of_transverse p A B t h
  refine ⟨fun i => ⟨_, heart_shiftedAdic d p (D (i - d))⟩, ?_, ?_⟩
  · exact fun i => ⟨_, (hD (i - d)).1, ⟨Iso.refl _⟩⟩
  · exact fun i => ⟨_, (hD (i - d)).2, ⟨Iso.refl _⟩⟩

theorem iso_on_transverse (h : ∀ y, TransverseAt p y (smoothMonodromy p ℓ) A B)
    {K L : ℤ → Heart ℓ U} (hK : TransverseModel d p t A K) (hL : TransverseModel d p t B L) :
    ∀ i, Nonempty (K i ≅ L i) := by
  obtain ⟨D, hD⟩ := smooth_common_lisseModel_of_transverse p A B t h
  intro i
  exact LissePerverseModel.iso_of_common (smoothMonodromy_equivalence p t) (hK i) (hL i)
    (hD (i - d)).1 (hD (i - d)).2

variable (j : U ⟶ X) [IsOpenImmersion j] (hj : PreservesHeart ℓ j)
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [Smooth (j ≫ a)] [QuasiCompact (j ≫ a)]
    {E : Type u} [Field E] (D : SupportCover.{u,v} ℓ E j)

/-- Extend the comparison degree by degree using the full support of ambient
simple factors that meet the members of the cover. -/
theorem iso_on_good_of_transverse (hE : IsFiniteOrGeometric E) (hne : ringChar E ≠ ℓ)
    (len : ∀ s, LengthInduction (Heart ℓ (D.Z s)))
    (h : ∀ y, TransverseAt (j ≫ a) y (smoothMonodromy (j ≫ a) ℓ) A B)
    {K L : ℤ → Heart ℓ X}
    (hK : TransverseModel d (j ≫ a) t A (fun i => (restrictHeart ℓ j hj).obj (K i)))
    (hL : TransverseModel d (j ≫ a) t B (fun i => (restrictHeart ℓ j hj).obj (L i)))
    (sK : ∀ i, D.HasSupportedLift (K i)) (sL : ∀ i, D.HasSupportedLift (L i)) :
    ∀ i, Nonempty (K i ≅ L i) := by
  intro i
  obtain ⟨e⟩ := iso_on_transverse d (j ≫ a) t A B h hK hL i
  exact D.iso_of_supported_lifts hj k (.inl inferInstance) hE (Fact.out : ringChar k ≠ ℓ)
    hne a len (sK i) (sL i) e

end Langlands.Ngo.Nonstandard
