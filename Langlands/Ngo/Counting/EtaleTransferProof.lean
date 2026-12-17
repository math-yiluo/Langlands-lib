import Langlands.Ngo.Counting.EtaleTransferGeometry
import Langlands.Ngo.Counting.EtaleTransferCompact
import Langlands.Ngo.Counting.EtaleTransferCharacter

/-! # Compact support descent along an equivariant finite étale kernel torsor -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

namespace EtaleTransfer

section Square

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {X Y : Over (Spec (.of K))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

omit [IsSepClosed K] in
private theorem mapCongr (i : ℤ) {g h : Y ⟶ X} [IsProper g.left] [IsProper h.left]
    (e : g = h) : compactMap ℓ i g = compactMap ℓ i h := by
  subst h
  rfl

private theorem mapComm (h : Y ⟶ X) [IsProper h.left] (a : Y ⟶ Y) (b : X ⟶ X)
    [IsProper a.left] [IsProper b.left] (e : a ≫ h = h ≫ b) (i : ℤ) (v : compactGroup ℓ X i) :
    compactMap ℓ i h (compactMap ℓ i b v) = compactMap ℓ i a (compactMap ℓ i h v) := by
  have eq := mapCongr ℓ i e
  rw [((geometricCompact ℓ K X).2.2.2 Y h).2 Y a,
    ((geometricCompact ℓ K X).2.2.2 X b).2 Y h] at eq
  exact LinearMap.congr_fun eq.symm v

private theorem mapDeck (h : Y ⟶ X) [IsProper h.left] (a : Y ⟶ Y) [IsProper a.left]
    (e : a ≫ h = h) (i : ℤ) (v : compactGroup ℓ X i) :
    compactMap ℓ i a (compactMap ℓ i h v) = compactMap ℓ i h v := by
  have eq := mapCongr ℓ i e
  rw [((geometricCompact ℓ K X).2.2.2 Y h).2 Y a] at eq
  exact LinearMap.congr_fun eq v

end Square

private theorem invariants (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (Q' Q : CommGroupScheme (Spec (.of k))) (f : Q'.toGrp ⟶ Q.toGrp)
    [IsFinite f.hom.hom.left] [Etale f.hom.hom.left]
    (Y' Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (b' : SchemeAction Q'.toGrp Y') (b : SchemeAction Q.toGrp Y)
    (r : Y' ⟶ Y) [IsFinite r.left] (hr : IsActionMap b' b f r) (ht : IsKernelTorsor b' f r) :
    let h := geometricHom k Q' Q f
    ∀ i : ℤ,
      let t := geometricCompactMap ℓ k r i
      Function.Injective t ∧
      (∀ v, v ∈ LinearMap.range t ↔ ∀ p ∈ h.ker, compactTranslation ℓ k Q' b' i p v = v) ∧
      (∀ p v, t (compactTranslation ℓ k Q b i (h p) v) = compactTranslation ℓ k Q' b' i p (t v)) ∧
      ∀ v, t (compactFrobenius ℓ Y i v) = compactFrobenius ℓ Y' i (t v) := by
  let g := (geometricBaseChange k (AlgebraicClosure k)).map r
  have pb := (isPullback_geometricBaseChange_map_left (Ω := AlgebraicClosure k) r).flip
  have : IsFinite g.left := MorphismProperty.of_isPullback pb (inferInstance : IsFinite r.left)
  have : Etale g.left := MorphismProperty.of_isPullback pb ht.1
  have : Surjective g.left := MorphismProperty.of_isPullback pb ht.2.1
  have := finiteKernel f
  let := Fintype.ofFinite (geometricHom k Q' Q f).ker
  let ρ := fun p : (geometricHom k Q' Q f).ker ↦ geometricTranslation k Q' b' p.val
  have w (p) : (ρ p).hom ≫ g = g := by
    have eq := translationComm f b' b r hr p.val
    rw [MonoidHom.mem_ker.mp p.property, translationOne, Category.comp_id] at eq
    exact eq
  have mul (a c) : (ρ a).hom ≫ (ρ c).hom = (ρ (a * c)).hom :=
    translationMul b' a.val c.val
  intro h i t
  obtain ⟨inj, desc⟩ := compactDescent ℓ g ρ w mul (galois f b' r ht) i
  refine ⟨inj, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨x, rfl⟩ p hp
      exact mapDeck ℓ g (ρ ⟨p, hp⟩).hom (w _) i x
    · intro hv
      exact desc v fun p ↦ hv p.val p.property
  · intro p v
    exact mapComm ℓ g (geometricTranslation k Q' b' p).hom
      (geometricTranslation k Q b (h p)).hom (translationComm f b' b r hr p) i v
  · intro v
    exact mapComm ℓ g (baseChangeModelFrobenius (AlgebraicClosure k) Y' 1 (Iso.refl Y').hom)
      (baseChangeModelFrobenius (AlgebraicClosure k) Y 1 (Iso.refl Y).hom)
      (baseChangeModelFrobenius_comp_map (Ω := AlgebraicClosure k) (gX := (Iso.refl Y').hom)
        (gY := (Iso.refl Y).hom) (f := r) 1 (by simp)) i v

end EtaleTransfer

/-- Descent on compact supports and the inverse on inflated character spaces. -/
theorem etaleTransfer : EtaleTransferStatement.{u} := by
  intro ℓ _ k _ _ _ _ Q' Q f _ _ _ Y' Y _ _ _ _ _ _ b' b r _ hr ht
  have H := EtaleTransfer.invariants ℓ k Q' Q f Y' Y b' b r hr ht
  exact ⟨H, EtaleTransfer.characters ℓ k Q' Q f Y' Y b' b r (EtaleTransfer.surjective f) H⟩

end Langlands.Ngo.Counting
