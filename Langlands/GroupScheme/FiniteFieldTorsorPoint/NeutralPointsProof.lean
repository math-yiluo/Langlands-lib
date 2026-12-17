import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPoints
import Langlands.GroupScheme.FiniteFieldTorsorPoint.CommutativeLangProof
import Langlands.GroupScheme.ConnectedFieldOpenProduct
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.AlgebraicGeometry.PointTopology.FiniteFieldProof

/-! # The neutral kernel of the component projection over a finite field -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open RelativeIdentityComponent

universe u

/-- The square of an affine open neighbourhood of the unit covers the connected group. -/
theorem quasiCompact_of_locallyOfFiniteType_connected {k : Type u} [Field k]
    (H : GroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType H.X.hom] [ConnectedSpace H.X.left] : QuasiCompact H.X.hom := by
  obtain ⟨U, hU, he, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : H.X.left.Opens)) (show IdentityComponent.identityPoint H ∈
      (⊤ : H.X.left.Opens) from trivial)
  let P : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ H.X.hom)
  let i : P ⟶ H.X := Over.homMk U.ι
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsAffine P.left := hU
  have : QuasiCompact P.hom := quasiCompact_of_compactSpace _
  have : CompactSpace (P ⊗ P).left :=
    inferInstanceAs (CompactSpace (pullback P.hom P.hom : Scheme.{u}))
  have hunit : IdentityComponent.identityPoint H ∈ Set.range i.left :=
    ⟨⟨IdentityComponent.identityPoint H, he⟩, rfl⟩
  have hsurj := ConnectedFieldOpenProduct.surjective H i hunit
  have : CompactSpace H.X.left := by
    rw [← isCompact_univ_iff, ← hsurj.range_eq]
    exact isCompact_range (fieldOpenProduct H i).left.continuous
  exact quasiCompact_of_compactSpace _

namespace GaloisPoint

open Langlands.AlgebraicGeometry.PointTopology

/-- All powers of a periodic element lie in the same finite fixed set. -/
private theorem torsion_of_period {A : Type*} [Group A] (σ : MulAut A) (x : A)
    (hp : ∃ n : ℕ, 0 < n ∧ (σ : A → A)^[n] x = x)
    (hfin : ∀ n : ℕ, Finite {y : A // (σ : A → A)^[n + 1] y = y}) :
    IsOfFinOrder x := by
  obtain ⟨n, hn, hx⟩ := hp
  obtain _ | n := n
  · exact (Nat.lt_irrefl 0 hn).elim
  have hs : {y : A | (σ : A → A)^[n + 1] y = y}.Finite := Set.finite_coe_iff.mp (hfin n)
  apply finite_powers.mp
  apply hs.subset
  rintro _ ⟨m, rfl⟩
  have comm : Function.Commute σ (fun y : A => y ^ m) := fun y => map_pow σ y m
  exact ((comm.iterate_left (n + 1)) x).trans (congrArg (fun y : A => y ^ m) hx)

/-- An equivariant injection identifies fixed elements of its image by unique descent. -/
private theorem fixed_equiv {A B C R : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (c : B →* C) (s : MulAut A) (σ : MulAut B) (f : R → A)
    (hi : Function.Injective i) (hc : ∀ x, c x = 1 ↔ ∃ a, i a = x)
    (he : ∀ a, σ (i a) = i (s a)) (hf : ∀ y, s (f y) = f y)
    (hd : ∀ a, s a = a → ∃! y, f y = a) :
    ∃ e : R ≃ {x : B // c x = 1 ∧ σ x = x}, ∀ y, (e y).val = i (f y) := by
  let g : R → {x : B // c x = 1 ∧ σ x = x} := fun y =>
    ⟨i (f y), (hc _).mpr ⟨_, rfl⟩, (he _).trans (congrArg i (hf y))⟩
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro y z h
    exact (hd _ (hf z)).unique (hi (congrArg Subtype.val h)) rfl
  · rintro ⟨x, hx, hσ⟩
    obtain ⟨a, rfl⟩ := (hc _).mp hx
    obtain ⟨y, hy, -⟩ := hd a (hi ((he a).symm.trans hσ))
    exact ⟨y, Subtype.ext (congrArg i hy)⟩

/-- The neutral kernel is torsion and Lang-surjective, with fixed points given by
the rational points of the neutral group. -/
theorem neutralPoint : NeutralPointStatement.{u} := by
  intro k _ _ G _
  let H := finiteTypeIdentityComponent G.toGrp
  let i := neutralInclusion k G
  let c := componentProjection k G
  let s := geometricFrobeniusOnPoints k H
  let σ := geometricFrobeniusOnPoints k G.toGrp
  have hqc : QuasiCompact H.X.hom := quasiCompact_of_locallyOfFiniteType_connected H
  have hm : Mono (finiteTypeIdentityComponentι G.toGrp).hom.hom := Over.mono_of_mono_left _
  have hi : Function.Injective i := fun _ _ h =>
    (cancel_mono (finiteTypeIdentityComponentι G.toGrp).hom.hom).mp h
  have hc : ∀ x, c x = 1 ↔ ∃ a, i a = x := fun x => QuotientGroup.eq_one_iff (N := i.range) x
  have he : ∀ a, σ (i a) = i (s a) := fun a =>
    DFunLike.congr_fun (affinePointsTarget_naturality H (finiteTypeIdentityComponentι G.toGrp)
      (CommAlgCat.ofHom (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom)) a
  have hH := finiteFieldPoint k H.X
  refine ⟨hqc, ?_, ?_, ?_, hH.2.2.1, ?_⟩
  · apply (isSmoothRep_iff_isOpen_stabilizer _).mpr
    intro a
    exact ((finiteFieldPoint k G.X).2.1 a.toMul).1
  · intro x hx
    obtain ⟨a, rfl⟩ := (hc x).mp hx
    exact hi.isOfFinOrder_iff.mpr (torsion_of_period s a (hH.2.1 a).2 hH.2.2.2)
  · intro x hx
    obtain ⟨a, rfl⟩ := (hc x).mp hx
    have : IsCommMonObj H.X := isCommMonObj_of_mono (finiteTypeIdentityComponentι G.toGrp)
    let J : CommGroupScheme (Spec (CommRingCat.of k)) := { toGrp := H }
    obtain ⟨b, hb⟩ := commutativeLang k J a
    refine ⟨i b, (hc _).mpr ⟨_, rfl⟩, ?_⟩
    change i b * (σ (i b))⁻¹ = i a
    rw [he, ← map_inv, ← map_mul]
    exact congrArg i hb
  · exact fixed_equiv i c s σ (extend k (AlgebraicClosure k) H) hi hc he
      (conjugate_extend k (AlgebraicClosure k) H (FiniteField.geometricFrobenius k _))
      (fun a => (hH.1 a).mp)

end GaloisPoint

end Langlands.GroupScheme
