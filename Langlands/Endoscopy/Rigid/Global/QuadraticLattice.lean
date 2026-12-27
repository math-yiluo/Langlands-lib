import Langlands.Endoscopy.Rigid.Global.ParityImage
import Langlands.Endoscopy.Rigid.Global.OrdinaryPair
import Langlands.Endoscopy.Rigid.Global.Enlargement
import Langlands.Geometry.Building.KPNormOneKottwitzQuotient

/-! # The sign lattice of a quadratic norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.QuadraticNormOne

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois CocharacterData
open Geometry.Building
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F] (E : Type u) [Field E] [Algebra F E]
  [FiniteDimensional F E]

/-- The kernel of the norm on the Weil restriction of the multiplicative group. -/
abbrev torus (F : Type u) [Field F] (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] :=
  WeilGm.normOneCommGroupScheme (CommRingCat.of F) E

variable {E} (hE : Module.finrank F E = 2) (τ : E →ₐ[F] AlgebraicClosure F)

local notation "K" => AlgebraicClosure F
local notation "T" => torus F E
local notation "C" => torusCoefficients (AlgebraicClosure F) (𝟙 (torus F E))
local notation "Y" => Ylat F (AlgebraicClosure F) (torus F E)

theorem isTorus : IsTorus (torus F E).toGrp := WeilGm.normOne_isTorus_of_finite_separable F E

include hE in
theorem card_embeddings : Fintype.card (E →ₐ[F] K) = 2 :=
  (WeilGm.separableEmbedding_card F E K (WeilGm.separable_minpoly_splits F E K)).trans hE

open Classical in
include hE in
theorem act_sign (σ : Gal(K/F)) (y : Y) : (C).act σ y =
    if σ.toAlgHom.comp τ = τ then y else -y := by
  let hs := WeilGm.separable_minpoly_splits F E K
  let e := WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E K hs
  apply e.injective
  have he := WeilGm.normOneSeparableEmbeddingCocharacterEquiv_equivariant F E K hs σ y
  refine he.trans ?_
  rw [embeddingSumZeroRepresentation_sign (card_embeddings hE) τ]
  split_ifs
  · rfl
  · exact (e.map_neg y).symm

/-- An integral coordinate on the norm-one cocharacters with the action by signs. -/
def signLattice (h : Module.finrank F E = 2) (j : E →ₐ[F] K) : (C).SignLattice where
  coord := (WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E K
    (WeilGm.separable_minpoly_splits F E K)).trans
      (nonempty_sumZero_addEquiv_int (card_embeddings h) j).some
  full := ordinary_inner T
  sign σ := by
    classical
    by_cases ht : σ.toAlgHom.comp j = j
    · exact Or.inl fun y => by rw [act_sign h j, ite_eq_left ht]
    · exact Or.inr fun y => by rw [act_sign h j, ite_eq_right ht]

variable (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)

/-- A local Galois element moves the given embedding of the quadratic field. -/
def MovesEmbedding (j : E →ₐ[F] K) : Prop :=
  ∃ σ : Gal(M/L), (decomp ιF v σ).toAlgHom.comp j ≠ j

include hE in
theorem negatesAt_iff : (C).NegatesAt ((absoluteSystem ιF).dot v) ↔ MovesEmbedding ιF v τ := by
  classical
  constructor
  · rintro ⟨σ, hs, hn⟩
    obtain ⟨sig, rfl⟩ := (absoluteSystem_stabilizer ιF v σ).mp hs
    refine ⟨sig, fun he => ?_⟩
    change ((decomp ιF v).toMonoidHom sig).toAlgHom.comp τ = τ at he
    let e := (signLattice hE τ).coord
    have hm := hn (e.symm 1)
    rw [act_sign hE τ, ite_eq_left he] at hm
    have h := congrArg e hm
    rw [e.map_neg, AddEquiv.apply_symm_apply] at h
    norm_num at h
  · rintro ⟨sig, hsig⟩
    exact ⟨decomp ιF v sig, (absoluteSystem_stabilizer ιF v _).mpr ⟨sig, rfl⟩,
      fun y => by rw [act_sign hE τ, ite_eq_right hsig]⟩

include hE τ in
theorem exists_negatesAt {B : Tower F} (hB : B.Admissible ιF) :
    ∃ v, (C).NegatesAt ((absoluteSystem ιF).dot v) := by
  classical
  obtain ⟨τ', hne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [card_embeddings hE]; decide) τ
  obtain ⟨σ, hσ⟩ := WeilGm.embeddingActionTransitive F E K τ τ'
  obtain ⟨i, hi⟩ := exists_splitting_index (𝟙 T) isTorus
  obtain ⟨v, t, ht⟩ := hB.coversQuotients i (i.quotient σ)
  obtain ⟨sig, rfl⟩ := QuotientGroup.mk_surjective t
  refine ⟨v, decomp ιF v sig, (absoluteSystem_stabilizer ιF v _).mpr ⟨sig, rfl⟩, fun y => ?_⟩
  have hm : σ.toAlgHom.comp τ ≠ τ := fun he => hne (hσ.symm.trans he)
  rw [hi (decomp ιF v sig) σ ht, act_sign hE τ, ite_eq_right hm]

/-- At a split place, every embedding into the algebraic closure of the completion
is fixed by the local Galois group. -/
private theorem fixed_of_split (h : Module.finrank F E = 2) (f : E →ₐ[F] L)
    (j : E →ₐ[F] M) (σ : Gal(M/L)) (x : E) : σ (j x) = j x := by
  classical
  let g := (IsScalarTower.toAlgHom F L M).comp f
  have hg (z : E) : σ (g z) = g z := σ.commutes (f z)
  by_cases hj : j = g
  · rw [hj, hg]
  have hcard : Fintype.card (E →ₐ[F] M) = 2 :=
    (WeilGm.separableEmbedding_card F E M (WeilGm.separable_minpoly_splits F E M)).trans h
  have hu : ({j, g} : Finset (E →ₐ[F] M)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hj, hcard])
  let k := (σ.restrictScalars F).toAlgHom.comp j
  have hk : k ∈ ({j, g} : Finset (E →ₐ[F] M)) := hu.symm ▸ Finset.mem_univ k
  rcases Finset.mem_insert.mp hk with e | e
  · exact DFunLike.congr_fun e x
  · have hk' := Finset.mem_singleton.mp e
    exact (hj (AlgHom.ext fun z => σ.injective ((DFunLike.congr_fun hk' z).trans (hg z).symm))).elim

include hE in
theorem not_movesEmbedding_iff : ¬MovesEmbedding ιF v τ ↔ Nonempty (E →ₐ[F] L) := by
  constructor
  · intro h
    let f := (embedding ιF v).comp τ
    let g := IsScalarTower.toAlgHom F L M
    have hf (x : E) : f x ∈ g.range := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (f x)).mpr
      intro σ
      have he : (decomp ιF v σ).toAlgHom.comp τ = τ := by
        by_contra hn
        exact h ⟨σ, hn⟩
      exact (decompositionHom_apply (embedding ιF v) σ (τ x)).symm.trans
        (congrArg (embedding ιF v) (DFunLike.congr_fun he x))
    exact ⟨(AlgEquiv.ofInjective g g.injective).symm.toAlgHom.comp (f.codRestrict g.range hf)⟩
  · rintro ⟨f⟩ ⟨σ, hs⟩
    apply hs
    apply AlgHom.ext
    intro x
    apply (embedding ιF v).injective
    exact (decompositionHom_apply (embedding ιF v) σ (τ x)).trans
      (fixed_of_split v hE f ((embedding ιF v).comp τ) σ x)

include hE τ in
theorem not_negatesAt_iff : ¬(C).NegatesAt ((absoluteSystem ιF).dot v) ↔
    Nonempty (E →ₐ[F] L) := by
  rw [negatesAt_iff hE τ, not_movesEmbedding_iff hE τ]

end Langlands.Endoscopy.Rigid.Global.QuadraticNormOne
