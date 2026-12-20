import Langlands.Ngo.Counting.FiniteTypeTransfer
import Langlands.Ngo.Counting.CoverDescentProof
import Langlands.Ngo.Counting.EtaleTransferGeometry
import Langlands.Ngo.Counting.LatticeGroupProof
import Langlands.Ngo.Counting.LatticeRefinementProof
import Langlands.Ngo.Counting.LatticeTransitionProof

/-! # Inverse pullback for refinements of finite type orbit quotients -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- The finer character space lies in the image of pullback, and its inverse image
is the coarser character space. Restrict pullback using these two facts. -/
private theorem inverseOnInflatedSpace {K : Type*} [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G H : Type*} [Group G] [Group H] (h : G →* H) (hs : Function.Surjective h)
    (χ' : G →* Kˣ) (χ : H →* Kˣ) (hc : ∀ p, χ' p = χ (h p))
    (A : G → Module.End K W) (B : H → Module.End K V)
    (t : V →ₗ[K] W) (hi : Function.Injective t)
    (hd : ∀ w, w ∈ LinearMap.range t ↔ ∀ p : h.ker, A p.val w = w)
    (ht : ∀ p v, t (B (h p) v) = A p (t v)) :
    ∃ e : ↥(⨅ p, Module.End.eigenspace (A p) (χ' p : K)) ≃ₗ[K]
        ↥(⨅ q, Module.End.eigenspace (B q) (χ q : K)),
      ∀ w, t (e w).val = w.val := by
  let U := ⨅ p, Module.End.eigenspace (A p) (χ' p : K)
  let S := ⨅ q, Module.End.eigenspace (B q) (χ q : K)
  have hU : U ≤ LinearMap.range t := by
    intro w hw
    apply (hd w).2
    intro p
    simp only [U, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hw
    rw [hw, hc, MonoidHom.mem_ker.mp p.property, map_one, Units.val_one, one_smul]
  have hS : S = U.comap t := by
    apply Submodule.ext
    intro v
    simp only [S, U, Submodule.mem_comap, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · intro hv p
      rw [← ht, hv, map_smul, hc]
    · intro hv q
      obtain ⟨p, rfl⟩ := hs q
      apply hi
      rw [ht, hv, map_smul, hc]
  let e := (LinearEquiv.ofEq _ _ hS).trans (Submodule.comap_equiv_self_of_inj_of_le hi hU)
  exact ⟨e.symm, fun w ↦ congrArg Subtype.val (e.apply_symm_apply w)⟩

/-- Inverse pullback along the canonical finite étale comparison of orbit quotients. -/
theorem finiteTypeTransfer : FiniteTypeTransferStatement.{u} := by
  intro ℓ _ k _ _ _ _ D T hsep hloc G Q' Q _ _ _ L' L hle hidx q' q hq' hq
    X Y' Y _ _ _ _ _ a b' b π' π ha hπ' hπ hb' hb
  obtain ⟨unique, props⟩ :=
    (latticeRefinement k G L' L hle hidx X Y a π ha hπ).2 Y' π' hπ'
  refine ⟨unique, ?_⟩
  intro r hr
  obtain ⟨hfin, het, hsurj, -⟩ := props r hr
  refine ⟨hfin, het, hsurj, ?_⟩
  obtain ⟨⟨f, hf, -⟩, transition⟩ := latticeTransition k G Q' Q L' L hle hidx q' q hq' hq
  obtain ⟨hfinf, hetf, hsurjf, -, act⟩ := transition f hf
  obtain ⟨heq, ht⟩ := act X Y' Y a b' b π' π r ha hπ' hπ hb' hb hr
  let h := geometricHom k Q' Q f
  have := EtaleTransfer.finiteKernel f
  let := Fintype.ofFinite h.ker
  let ρ := fun p : h.ker ↦ geometricTranslation k Q' b' p.val
  have deck (p) : (ρ p).hom ≫ (geometricBaseChange k (AlgebraicClosure k)).map r =
      (geometricBaseChange k (AlgebraicClosure k)).map r := by
    have eq := EtaleTransfer.translationComm f b' b r heq p.val
    rw [MonoidHom.mem_ker.mp p.property, EtaleTransfer.translationOne, Category.comp_id] at eq
    exact eq
  have mul (p z) : (ρ p).hom ≫ (ρ z).hom = (ρ (p * z)).hom :=
    EtaleTransfer.translationMul b' p.val z.val
  have inv := coverDescent ℓ k D T hsep hloc r h.ker ρ deck mul (EtaleTransfer.galois f b' r ht)
  intro χ' χ hχ
  have hc (p) : χ' p = χ (h p) := by
    obtain ⟨g, rfl⟩ := (latticeGroup k G L' Q' q' hq').2.2.1 p
    rw [hχ]
    apply congrArg χ
    change g ≫ q.hom.hom = (g ≫ q'.hom.hom) ≫ f.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hf]
  have aux (i : ℤ) : ∃ e : D.characterSpace Q' b' χ' i ≃ₗ[PadicAlgCl ℓ]
      D.characterSpace Q b χ i, ∀ v, T.map r i (e v).val = v.val := by
    refine inverseOnInflatedSpace h (EtaleTransfer.surjective f) χ' χ hc
      (D.translation Q' b' i) (D.translation Q b i) (T.map r i) (inv i).1 (inv i).2 ?_
    intro p v
    exact T.equivariant r (geometricTranslation k Q' b' p) (geometricTranslation k Q b (h p))
      (EtaleTransfer.translationComm f b' b r heq p) i v
  choose e he using aux
  refine ⟨e, ⟨he, ?_⟩, ?_⟩
  · intro F' F hF' hF i v
    apply Subtype.ext
    apply (inv i).1
    rw [he, hF', hF, T.frobenius, he]
  · intro e' he'
    funext i
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    exact (inv i).1 ((he'.1 i v).trans (he i v).symm)

end Langlands.Ngo.Counting
