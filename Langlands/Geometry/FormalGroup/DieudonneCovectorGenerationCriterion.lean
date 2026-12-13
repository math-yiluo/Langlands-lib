import Langlands.Algebra.PTorsionHopf.LocalFrobeniusSplitting
import Langlands.Geometry.FormalGroup.DieudonnePrimitiveDualCotangent
import Langlands.Geometry.FormalGroup.DieudonneCoordinateVerschiebungRing

/-! # Detecting generators by primitives and Verschiebung -/

noncomputable section

namespace Langlands.DieudonneCovectors

open Langlands.AlgebraicGeometry WithConv GroupScheme.Cartier.FiniteDual
  Algebra.PTorsionHopf

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B]

private theorem surjective_of_cotangent_range [Algebra k A] [Algebra k B] [Module.Finite k A]
    (ε : A →ₐ[k] k) (s : B →ₐ[k] A) (hnil : ∀ a, ε a = 0 → IsNilpotent a)
    (hc : ∀ a, ∃ b, augmentationCotangent ε (s b) = augmentationCotangent ε a) :
    Function.Surjective s := by
  let I := RingHom.ker ε.toRingHom
  let : Module.Finite k I := Module.Finite.of_injective (I.subtype.restrictScalars k) I.subtype_injective
  let : Module.Finite k I.Cotangent := Module.Finite.of_surjective
    (I.toCotangent.restrictScalars k) I.toCotangent_surjective
  let b := Module.finBasis k I.Cotangent
  choose a ha using fun i => I.toCotangent_surjective (b i)
  choose y hy using fun i => hc (a i)
  have he : augmentationCotangent ε ∘ (s ∘ y) = b := funext fun i =>
    (hy i).trans ((augmentationCotangent_mem_ker ε (a i)).trans (ha i))
  have ht := adjoin_eq_top_of_cotangent_span ε hnil (s ∘ y) (by rw [he, b.span_eq])
  have htop : ⊤ ≤ s.range := by
    rw [← ht]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, rfl⟩
  exact fun a => htop (show a ∈ (⊤ : Subalgebra k A) from trivial)

variable [Bialgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]
  [Bialgebra k B] [Coalgebra.IsCocomm k B] [Module.Finite k B]
  (f : B →ₐc[k] A)

local notation "D" => Dual k A
local notation "E" => Dual k B
local notation "ε" => Bialgebra.counitAlgHom k D

omit [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k B] in
theorem dualBialgHom_surjective_of_injective (hf : Function.Injective f) :
    Function.Surjective (dualBialgHom f) := by
  intro ξ
  obtain ⟨η, hη⟩ := LinearMap.dualMap_surjective_of_injective
    (f := f.toLinearMap) hf ξ.ofConv
  exact ⟨toConv η, WithConv.ofConv_injective hη⟩

omit [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k B] in
theorem dual_nil_of_injective (hf : Function.Injective f)
    (hnil : ∀ ξ : D, ξ 1 = 0 → IsNilpotent ξ) :
    ∀ η : E, η 1 = 0 → IsNilpotent η := by
  intro η hη
  obtain ⟨ξ, rfl⟩ := dualBialgHom_surjective_of_injective f hf η
  rw [dualBialgHom_apply, map_one] at hη
  exact (hnil ξ hη).map (dualBialgHom f)

omit [Coalgebra.IsCocomm k B] in
private theorem cotangent_zero_of_primitive_range
    (hprim : ∀ x : primitiveElements k A, ∃ b, f b = x.val)
    (ξ : D) (hξ : dualBialgHom f ξ = 0) : augmentationCotangent ε ξ = 0 := by
  have hz (b : B) : ξ (f b) = 0 := congrArg (fun η : E => η.ofConv b) hξ
  have h1 : ξ 1 = 0 := by simpa only [map_one] using hz 1
  let I := augIdeal (k := k) (A := A)
  let x : I := ⟨ξ, mem_augIdeal.mpr h1⟩
  rw [show augmentationCotangent ε ξ = I.toCotangent x from
    augmentationCotangent_mem_ker ε ⟨ξ, h1⟩]
  apply Module.eval_apply_injective k
  rw [map_zero]
  apply LinearMap.ext
  intro l
  obtain ⟨a, rfl⟩ := (primitiveDualCotangentEquiv k A).surjective l
  obtain ⟨b, hb⟩ := hprim a
  change ξ a.val = 0
  rw [← hb, hz]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

omit [Coalgebra.IsCocomm k B] in
private theorem dual_reflect_pow (hV : ∀ a, ∃ b, coordinateVerschiebung p k A (f b) =
    coordinateVerschiebung p k A a) (ξ : D) (hξ : dualBialgHom f ξ ^ p = 0) : ξ ^ p = 0 := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro a
  obtain ⟨b, hb⟩ := hV a
  rw [← map_pow] at hξ
  have hz : (ξ ^ p) (f b) = 0 := congrArg (fun η : E => η.ofConv b) hξ
  have h := congrArg ξ.ofConv hb
  rw [coordinateVerschiebung_pairing, coordinateVerschiebung_pairing, hz, map_zero] at h
  exact (frobeniusEquiv k p).symm.injective (h.symm.trans (map_zero _).symm)

/-- On a finite bialgebra with local dual, restriction to a subbialgebra
containing all primitives and with the same Verschiebung image is an
isomorphism of convolution algebras. -/
def dualEquivOfPrimitiveRange (hf : Function.Injective f)
    (hnil : ∀ ξ : D, ξ 1 = 0 → IsNilpotent ξ)
    (hprim : ∀ x : primitiveElements k A, ∃ b, f b = x.val)
    (hV : ∀ a, ∃ b, coordinateVerschiebung p k A (f b) = coordinateVerschiebung p k A a) :
    D ≃ₐ[k] E := by
  let g := (dualBialgHom f).toAlgHom
  let : CharP (Dual k A) p := charP_dual p
  have hg : Function.Surjective g := dualBialgHom_surjective_of_injective f hf
  obtain ⟨s, hs⟩ := localFrobeniusSection p g (dual_nil_of_injective f hf hnil) hg
    (dual_reflect_pow f p hV)
  have hcot (ξ : D) : ∃ η, augmentationCotangent ε (s η) = augmentationCotangent ε ξ := by
    refine ⟨g ξ, ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    apply cotangent_zero_of_primitive_range f hprim
    change g (s (g ξ) - ξ) = 0
    rw [map_sub, hs, sub_self]
  have hsurj := surjective_of_cotangent_range ε s hnil hcot
  refine AlgEquiv.ofBijective g ⟨?_, hg⟩
  intro ξ η he
  obtain ⟨a, rfl⟩ := hsurj ξ
  obtain ⟨b, rfl⟩ := hsurj η
  rw [hs, hs] at he
  rw [he]

/-- Containing all primitive elements and having the same image under
Verschiebung suffice for a subbialgebra to be the whole algebra. -/
theorem surjective_of_primitive_range (hf : Function.Injective f)
    (hnil : ∀ ξ : D, ξ 1 = 0 → IsNilpotent ξ)
    (hprim : ∀ x : primitiveElements k A, ∃ b, f b = x.val)
    (hV : ∀ a, ∃ b, coordinateVerschiebung p k A (f b) = coordinateVerschiebung p k A a) :
    Function.Surjective f := by
  change Function.Surjective f.toLinearMap
  apply LinearMap.dualMap_injective_iff.mp
  intro ξ η he
  exact toConv_injective ((dualEquivOfPrimitiveRange f p hf hnil hprim hV).injective
    (show dualBialgHom f (toConv ξ) = dualBialgHom f (toConv η) from ofConv_injective he))

end Langlands.DieudonneCovectors
