import Langlands.GroupScheme.Torus.BoundedNorm
import Langlands.GroupScheme.Torus.AffineValuesProof
import Langlands.GroupScheme.Torus.BoundedTranslationProof
import Langlands.GroupScheme.Torus.BoundedSequencesProof
import Langlands.GroupScheme.Torus.BoundedProductProof

/-! # Bounding the product of conjugate translations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.AffineCoordinates

namespace Langlands.GroupScheme.CharacterAction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace BoundedNorm

variable {R F L : Type u} [CommRing R] [Field F] [Field L] [Algebra R F]
  [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  {G J : GroupScheme (Spec (CommRingCat.of R))}

private abbrev extend (R F L : Type u) [CommRing R] [Field F] [Field L] [Algebra R F]
    [Algebra F L] [Algebra R L] [IsScalarTower R F L] :=
  (IsScalarTower.toAlgHom R F L).compLeft ℕ

private abbrev conj (R : Type u) [CommRing R] [Algebra R F] [Algebra R L]
    [IsScalarTower R F L] (σ : L ≃ₐ[F] L) :=
  (σ.toAlgHom.restrictScalars R).compLeft ℕ

private theorem conj_extend (σ : L ≃ₐ[F] L) (g : Lie.AffinePoints G (ℕ → F)) :
    Lie.affineMap G (conj R σ) (Lie.affineMap G (extend R F L) g) =
      Lie.affineMap G (extend R F L) g := by
  rw [← Lie.affineMap_comp]
  have h : (conj R σ).comp (extend R F L) = extend R F L := by
    ext x n
    exact σ.commutes (x n)
  rw [h]

private theorem descend [FiniteDimensional F L] [IsGalois F L] [IsAffine J.X.left]
    (t : Lie.AffinePoints J (ℕ → L))
    (ht : ∀ σ : L ≃ₐ[F] L, Lie.affineMap J (conj R σ) t = t) :
    ∃ s : Lie.AffinePoints J (ℕ → F), Lie.affineMap J (extend R F L) s = t := by
  have hinj : Function.Injective (extend R F L) := by
    intro x y h
    exact funext fun n => (algebraMap F L).injective (congrFun h n)
  apply ((affineValues R J _ t).2.2.1 _ (extend R F L) hinj).mpr
  let p := (pointEquiv J (CommAlgCat.of R (ℕ → L))).symm t
  rintro _ ⟨z, rfl⟩
  have h (n : ℕ) : p.hom z n ∈ Set.range (algebraMap F L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have hp : p ≫ CommAlgCat.ofHom (conj R σ) = p := by
      apply (pointEquiv J _).injective
      rw [pointEquiv_comp, show pointEquiv J _ p = t from Equiv.apply_symm_apply _ _]
      exact ht σ
    exact congrArg (fun q : AffineCoordinates.algebra J ⟶ CommAlgCat.of R (ℕ → L) => q.hom z n) hp
  choose x hx using h
  exact ⟨x, funext hx⟩

private theorem product_fixed [FiniteDimensional F L] {C : Type u} [CommGroup C]
    (b : C ≃* Lie.AffinePoints J (ℕ → L)) (s : C) (σ : L ≃ₐ[F] L) :
    let t := fun τ : L ≃ₐ[F] L => b.symm (Lie.affineMap J (conj R τ) (b s))
    Lie.affineMap J (conj R σ) (b (∏ τ, t τ)) = b (∏ τ, t τ) := by
  intro t
  let c := b.symm.toMonoidHom.comp ((Lie.affineMap J (conj R σ)).comp b.toMonoidHom)
  apply b.symm.injective
  rw [MulEquiv.symm_apply_apply]
  change c (∏ τ, t τ) = ∏ τ, t τ
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft σ)
  intro τ
  change b.symm (Lie.affineMap J (conj R σ) (b (b.symm _))) = _
  rw [MulEquiv.apply_symm_apply, ← Lie.affineMap_comp]
  rfl

local notation "bc" => GroupScheme.baseChange (algebraBaseMap R L)
local notation "Cₗ" => CommAlgCat.of L (ℕ → L)

variable {M : Type u} [AddCommGroup M]

private def splitEquiv (e : (Diagonalizable.groupScheme (CommRingCat.of L) M).toGrp ≅ (bc).obj J) :
    (Multiplicative M →* (ℕ → L)ˣ) ≃* Lie.AffinePoints J (ℕ → L) :=
  ((Corepresented.affinePointsEquiv (Diagonalizable.functor (CommRingCat.of L) M)
    (Diagonalizable.grpCorepresentation (CommRingCat.of L) M) Cₗ).symm.trans
      (show Lie.AffinePoints (Diagonalizable.groupScheme (CommRingCat.of L) M).toGrp (ℕ → L) ≃*
        Lie.AffinePoints ((bc).obj J) (ℕ → L) from
        { toFun := fun x => x ≫ e.hom.hom.hom
          invFun := fun y => y ≫ e.inv.hom.hom
          left_inv := by
            intro x
            dsimp only
            rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
          right_inv := by
            intro y
            dsimp only
            rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
          map_mul' := fun x y => MonObj.mul_comp _ _ _ })).trans
    (Lie.affineBaseChangeEquiv R L J (ℕ → L))

private theorem pull_translation (i : J ⟶ G)
    (e : (Diagonalizable.groupScheme (CommRingCat.of L) M).toGrp ≅ (bc).obj J)
    (t : Multiplicative M →* (ℕ → L)ˣ) :
    Lie.affineBaseChangeEquiv R L G (ℕ → L)
      (characterPoint (R := CommRingCat.of L) (M := M) (C := Cₗ) t ≫ (e.hom ≫ (bc).map i).hom.hom) = splitEquiv e t ≫ i.hom.hom := by
  change Lie.affineBaseChangeEquiv R L G (ℕ → L)
    (characterPoint (R := CommRingCat.of L) (M := M) (C := Cₗ) t ≫ e.hom.hom.hom ≫ ((bc).map i).hom.hom) = _
  rw [← Category.assoc]
  generalize hx : characterPoint (R := CommRingCat.of L) (M := M) (C := Cₗ) t ≫ e.hom.hom.hom = x
  change _ = Lie.affineBaseChangeEquiv R L J (ℕ → L)
    (characterPoint (R := CommRingCat.of L) (M := M) (C := Cₗ) t ≫ e.hom.hom.hom) ≫ i.hom.hom
  rw [hx]
  apply Over.OverMorphism.ext
  simp only [Lie.affineBaseChangeEquiv_left]
  change (x.left ≫ ((Over.pullback (algebraBaseMap R L)).map i.hom.hom).left) ≫ _ =
    (x.left ≫ _) ≫ i.hom.hom.left
  simp only [Over.pullback_map_left, Category.assoc, Limits.pullback.lift_fst]
  rfl

private def boundedAlgebra (O : ValuationSubring L) : Subalgebra L (ℕ → L) where
  __ := boundedSequences O
  algebraMap_mem' a := ⟨O.valuation a, fun _ => le_rfl⟩

private theorem translate_iff [IsAffine G.X.left]
    [IsAffine ((GroupScheme.baseChange (algebraBaseMap R L)).obj G).X.left] (i : J ⟶ G)
    (e : (Diagonalizable.groupScheme (CommRingCat.of L) M).toGrp ≅ (bc).obj J)
    (O : ValuationSubring L) (x : Lie.AffinePoints G (ℕ → L))
    (t : Multiplicative M →* (ℕ → L)ˣ) :
    let H := (bc).obj G
    let j := e.hom ≫ (bc).map i
    let y := (pointEquiv H Cₗ).symm ((Lie.affineBaseChangeEquiv R L G (ℕ → L)).symm x)
    (∀ z, ((ofTranslation j).act (C := Cₗ) t y).hom z ∈ boundedSequences O) ↔
      values G ((splitEquiv e t ≫ i.hom.hom) * x) ⊆ (boundedSequences O : Set (ℕ → L)) := by
  intro H j y
  let v := (ofTranslation j).act (C := Cₗ) t y
  have h : pointEquiv H Cₗ v = (Lie.affineBaseChangeEquiv R L G (ℕ → L)).symm
      ((splitEquiv e t ≫ i.hom.hom) * x) := by
    apply (Lie.affineBaseChangeEquiv R L G (ℕ → L)).injective
    unfold v
    rw [MulEquiv.apply_symm_apply,
      pointEquiv_ofTranslation_act, map_mul, pull_translation]
    simp only [y, Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  refine Iff.trans ?_ ((affineValues R G _ ((splitEquiv e t ≫ i.hom.hom) * x)).2.2.2
    L (boundedAlgebra O))
  dsimp only
  rw [← h, values, Equiv.symm_apply_apply]
  exact Set.range_subset_iff.symm

private theorem translate_conj (i : J ⟶ G) (σ : L ≃ₐ[F] L)
    (g : Lie.AffinePoints G (ℕ → F)) (t : Lie.AffinePoints J (ℕ → L))
    (n : ℕ) :
    let x := Lie.affineMap G (extend R F L) g
    Lie.affineMap G (conj R σ) (((t ^ n) ≫ i.hom.hom) * x) =
      (((Lie.affineMap J (conj R σ) t) ^ n) ≫ i.hom.hom) * x := by
  intro x
  rw [map_mul, ← map_pow, show Lie.affineMap G (conj R σ) x = x from conj_extend σ g]
  simp only [Lie.affineMap_apply, Category.assoc]

private theorem descend_bound [IsAffine G.X.left] (P : ValuationSubring F) (O : ValuationSubring L)
    (h : ∀ x : ℕ → F, (fun n => algebraMap F L (x n)) ∈ boundedSequences O →
      x ∈ boundedSequences P)
    (g : Lie.AffinePoints G (ℕ → F))
    (hg : values G (Lie.affineMap G (extend R F L) g) ⊆ (boundedSequences O : Set (ℕ → L))) :
    values G g ⊆ (boundedSequences P : Set (ℕ → F)) := by
  rw [(affineValues R G _ g).2.1 _ (extend R F L)] at hg
  exact fun x hx => h x (hg ⟨x, hx, rfl⟩)

end BoundedNorm

open BoundedNorm

/-- A norm of a translating point makes the original sequence bounded. -/
theorem boundedNorm : BoundedNormStatement.{u} := by
  intro R F L _ _ _ _ _ _ _ _ _ P O _ hσ hP G J _ _ _ i M _ _ e g H j x y hj hy
  let n := Fintype.card (L ≃ₐ[F] L)
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨hO, hpow⟩ := boundedSequences_properties O
  obtain ⟨hroot, hdiv⟩ := hpow n hn
  obtain ⟨s, hs⟩ := boundedTranslation (ofTranslation j) (isStrong_ofTranslation j hj)
    L O (boundedSequences O) n hO hdiv y hy
  let b := splitEquiv e
  let t := fun σ : L ≃ₐ[F] L => b.symm (Lie.affineMap J (conj R σ) (b s))
  have hs' : values G (((b s ^ n) ≫ i.hom.hom) * x) ⊆ (boundedSequences O : Set (ℕ → L)) := by
    rw [← map_pow]
    exact (translate_iff i e O x (s ^ n)).mp hs
  have ht (σ : L ≃ₐ[F] L) :
      ∀ z, ((ofTranslation j).act (C := CommAlgCat.of L (ℕ → L)) (t σ ^ n) y).hom z ∈
        boundedSequences O := by
    apply (translate_iff i e O x (t σ ^ n)).mpr
    change values G ((b (t σ ^ n) ≫ i.hom.hom) * x) ⊆ _
    have heq : b (t σ ^ n) = (Lie.affineMap J (conj R σ) (b s)) ^ n :=
      (map_pow b (t σ) n).trans (congrArg (fun z => z ^ n) (b.apply_symm_apply _))
    rw [heq]
    have eq := translate_conj i σ g (b s) n
    dsimp only at eq
    change values G ((((Lie.affineMap J (conj R σ) (b s)) ^ n) ≫ i.hom.hom) *
      Lie.affineMap G (extend R F L) g) ⊆ _
    rw [← eq, (affineValues R G _ _).2.1 _ (conj R σ)]
    rintro _ ⟨w, hw, rfl⟩
    exact hσ σ w (hs' hw)
  have hprod := boundedProduct (C := CommAlgCat.of L (ℕ → L)) (ofTranslation j)
    (boundedSequences O) (I := L ≃ₐ[F] L) hroot y t ht
  have hbound := (translate_iff i e O x (∏ σ, t σ)).mp hprod
  obtain ⟨a, ha⟩ := descend (F := F) (b (∏ σ, t σ)) (product_fixed b s)
  refine ⟨a, descend_bound P O hP _ ?_⟩
  rw [map_mul]
  have ha' : Lie.affineMap G (extend R F L) (a ≫ i.hom.hom) =
      b (∏ σ, t σ) ≫ i.hom.hom := by
    rw [← ha]
    simp only [Lie.affineMap_apply, Category.assoc]
  rw [ha']
  exact hbound

end Langlands.GroupScheme.CharacterAction
