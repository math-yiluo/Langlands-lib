import Langlands.Ngo.Counting.EtaleTransfer

/-! # Descent of simultaneous eigenvectors along equivariant pullback -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.EtaleTransfer

open Langlands.GroupScheme GaloisPoint

universe u

/-- An injective intertwiner whose image is the kernel invariants restricts
bijectively to the simultaneous eigenspaces for a character and its inflation. -/
private theorem inverseOnCharacterSpace {K : Type*} [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G H : Type*} [Group G] [Group H] (h : G →* H) (hs : Function.Surjective h)
    (χ : H →* Kˣ) (A : G → Module.End K W) (B : H → Module.End K V)
    (t : V →ₗ[K] W) (hi : Function.Injective t)
    (hr : ∀ w, w ∈ LinearMap.range t ↔ ∀ p ∈ h.ker, A p w = w)
    (ht : ∀ p v, t (B (h p) v) = A p (t v)) :
    ∃ e : ↥(⨅ p, Module.End.eigenspace (A p) (χ (h p) : K)) ≃ₗ[K]
        ↥(⨅ q, Module.End.eigenspace (B q) (χ q : K)),
      ∀ w, t (e w).val = w.val := by
  let U := ⨅ p, Module.End.eigenspace (A p) (χ (h p) : K)
  let D := ⨅ q, Module.End.eigenspace (B q) (χ q : K)
  have memU (w : W) : w ∈ U ↔ ∀ p, A p w = (χ (h p) : K) • w := by
    simp only [U, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have memD (v : V) : v ∈ D ↔ ∀ q, B q v = (χ q : K) • v := by
    simp only [D, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hm (v : V) : t v ∈ U ↔ v ∈ D := by
    rw [memU, memD]
    constructor
    · intro hv q
      obtain ⟨p, rfl⟩ := hs q
      apply hi
      rw [ht, hv, map_smul]
    · intro hv p
      rw [← ht, hv, map_smul]
  let s : D →ₗ[K] U := t.restrict fun v hv ↦ (hm v).2 hv
  have hb : Function.Bijective s := by
    constructor
    · intro v v' hv
      exact Subtype.ext (hi (congrArg Subtype.val hv))
    · intro w
      have hw : w.val ∈ LinearMap.range t := by
        apply (hr w.val).2
        intro p hp
        rw [(memU w.val).1 w.property p, MonoidHom.mem_ker.mp hp, map_one, Units.val_one,
          one_smul]
      obtain ⟨v, hv⟩ := hw
      exact ⟨⟨v, (hm v).1 (hv.symm ▸ w.property)⟩, Subtype.ext hv⟩
  let e := LinearEquiv.ofBijective s hb
  exact ⟨e.symm, fun w ↦ congrArg Subtype.val (e.apply_symm_apply w)⟩

/-- Inverse pullback on inflated character spaces, with its defining identity
and compatibility with any given restrictions of Frobenius. -/
theorem characters (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (Q' Q : CommGroupScheme (Spec (.of k))) (f : Q'.toGrp ⟶ Q.toGrp)
    (Y' Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (b' : SchemeAction Q'.toGrp Y') (b : SchemeAction Q.toGrp Y)
    (r : Y' ⟶ Y) [IsProper r.left]
    (hsurj : Function.Surjective (geometricHom k Q' Q f))
    (hconj : let h := geometricHom k Q' Q f
      ∀ i : ℤ,
        let t := geometricCompactMap ℓ k r i
        Function.Injective t ∧
        (∀ v, v ∈ LinearMap.range t ↔ ∀ p ∈ h.ker, compactTranslation ℓ k Q' b' i p v = v) ∧
        (∀ p v, t (compactTranslation ℓ k Q b i (h p) v) = compactTranslation ℓ k Q' b' i p (t v)) ∧
        ∀ v, t (compactFrobenius ℓ Y i v) = compactFrobenius ℓ Y' i (t v)) :
    let h := geometricHom k Q' Q f
    ∀ χ : geometricPoints k Q →* (PadicAlgCl ℓ)ˣ,
      let χ' := χ.comp h
      ∃ e : ∀ i : ℤ, compactCharacterSpace ℓ k Q' b' χ' i ≃ₗ[PadicAlgCl ℓ]
          compactCharacterSpace ℓ k Q b χ i,
        (∀ i v, geometricCompactMap ℓ k r i (e i v).val = v.val) ∧
        ∀ (F' : CharacterOperators ℓ k Q' b' χ') (F : CharacterOperators ℓ k Q b χ),
          IsCharacterFrobenius ℓ k Q' b' χ' F' → IsCharacterFrobenius ℓ k Q b χ F →
          ∀ i v, e i (F' i v) = F i (e i v) := by
  intro h χ χ'
  have aux (i : ℤ) : ∃ e : compactCharacterSpace ℓ k Q' b' χ' i ≃ₗ[PadicAlgCl ℓ]
      compactCharacterSpace ℓ k Q b χ i, ∀ v, geometricCompactMap ℓ k r i (e v).val = v.val := by
    obtain ⟨hi, hr, ht, _⟩ := hconj i
    exact inverseOnCharacterSpace h hsurj χ (compactTranslation ℓ k Q' b' i)
      (compactTranslation ℓ k Q b i) (geometricCompactMap ℓ k r i) hi hr ht
  choose e he using aux
  refine ⟨e, he, ?_⟩
  intro F' F hF' hF i v
  apply Subtype.ext
  apply (hconj i).1
  rw [he, hF', hF, (hconj i).2.2.2, he]

end Langlands.Ngo.Counting.EtaleTransfer
