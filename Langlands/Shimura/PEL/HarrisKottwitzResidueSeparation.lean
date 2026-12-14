import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Separation of unramified embeddings after reduction -/
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open scoped TensorProduct
open Algebra
variable {R S B k : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing B] [IsDomain B] [CommRing k] [Nontrivial k]

/-- Homomorphisms from an essentially finite type formally unramified algebra to
an integral domain are separated by every specialization to a nonzero ring. -/
theorem unramified_separation [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Algebra R B] (f g : S →ₐ[R] B) (r : B →+* k) (h : ∀ x, r (f x) = r (g x)) : f = g := by
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧ KaehlerDifferential.ideal R S = Ideal.span {e} :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg R S)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <| Algebra.FormallyUnramified.subsingleton_kaehlerDifferential (R := R) (A := S)
  let F : S ⊗[R] S →ₐ[R] B := Algebra.TensorProduct.lift f g fun x y => Commute.all _ _
  have hf (x : S ⊗[R] S) : r (F x) = r (f (Algebra.TensorProduct.lmul' R x)) := by
    induction x using _root_.TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [F, h]
  have he' : e ∈ KaehlerDifferential.ideal R S := hsp.symm ▸ Ideal.subset_span (by simp)
  have he0 : Algebra.TensorProduct.lmul' R e = 0 := he'
  have hz : F e = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map F) with h0 | h1
    · exact h0
    · have h' := hf e
      simp [he0, h1] at h'
  have hle : KaehlerDifferential.ideal R S ≤ RingHom.ker F := by
    rw [hsp, Ideal.span_singleton_le_iff_mem]; exact hz
  ext a
  have ha := hle (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R a)
  symm
  simpa [RingHom.mem_ker, F, sub_eq_zero] using ha

/-- The diagonal argument applies at a single prime when both maps extend
to the corresponding localization. -/
theorem unramifiedAt_separation [Algebra.EssFiniteType R S] [Algebra R B]
    (P : Ideal S) [P.IsPrime] [Algebra.IsUnramifiedAt R P]
    (f g : S →ₐ[R] B) (hf : ∀ x : P.primeCompl, IsUnit (f x))
    (hg : ∀ x : P.primeCompl, IsUnit (g x))
    (r : B →+* k) (h : ∀ x, r (f x) = r (g x)) : f = g := by
  let L := Localization.AtPrime P
  let F : L →ₐ[R] B :=
    { IsLocalization.lift (S := L) (g := f.toRingHom) hf with
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply R S L]
        exact (IsLocalization.lift_eq (S := L) (g := f.toRingHom) hf _).trans (f.commutes a) }
  let G : L →ₐ[R] B :=
    { IsLocalization.lift (S := L) (g := g.toRingHom) hg with
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply R S L]
        exact (IsLocalization.lift_eq (S := L) (g := g.toRingHom) hg _).trans (g.commutes a) }
  have hF (x : S) : F (algebraMap S L x) = f x := IsLocalization.lift_eq (g := f.toRingHom) hf x
  have hG (x : S) : G (algebraMap S L x) = g x := IsLocalization.lift_eq (g := g.toRingHom) hg x
  have hh : r.comp F.toRingHom = r.comp G.toRingHom := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    change r (F (algebraMap S L x)) = r (G (algebraMap S L x))
    rw [hF, hG, h]
  have he := unramified_separation F G r (RingHom.congr_fun hh)
  ext x
  rw [← hF, ← hG, he]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
