import Langlands.Covering.KazhdanPatterson.KPRefinementGeometricPiece
import Langlands.Covering.KazhdanPatterson.KPTripleProducts
import Langlands.Representation.Aubert.General.SupportCategory

/-! # The identity piece for a common block refinement -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General Geometric
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The identity piece first takes the Jacquet module on the common refinement
inside the source Levi and then induces it to the target Levi. -/
def kpIdentityRefinementGeometricPiece (B C : BlockShape r)
    (S : BlockRefinement B) (T : BlockRefinement C) (h : B.flatten S = C.flatten T)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) :
    letI := D.topology
    SmoothRep.{0, u, u} ℂ (leviPreimage C σ) :=
  letI := D.topology
  (refinedCoveredInductionFunctor.{u, u} C T σ D hn).obj
    (h ▸ (refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn).obj ρ)

private theorem vanishingRoots_one (I J : Finset (Fin (r - 1))) :
    vanishingRoots I J 1 = I ∩ J := by
  ext k
  simp [vanishingRoots, kpBlock_root_eq_iff]

private theorem conjugateRoots_one (I : Finset (Fin (r - 1))) :
    conjugateRoots I 1 = I := by
  ext k
  simp [mem_conjugateRoots, kpBlock_root_eq_iff]

private def conjugationObjIsoOfProjectionEqOne (Q R : BlockShape r) (h : Q = R)
    (g : σ.Extension) (hgP : projection σ g = 1)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage R σ ↔ g⁻¹ * x * g ∈ leviPreimage Q σ)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage Q σ)) :
    letI := D.topology
    (conjugationFunctor g hg).obj X ≅ (h ▸ X) := by
  subst R
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have h1 (x : σ.Extension) : x ∈ leviPreimage Q σ ↔
      (1 : σ.Extension)⁻¹ * x * 1 ∈ leviPreimage Q σ := by simp
  have hm : (1 : σ.Extension)⁻¹ * g ∈ leviPreimage Q σ := by
    change projection σ ((1 : σ.Extension)⁻¹ * g) ∈ (Q.leviEmbedding F).range
    rw [inv_one, one_mul, hgP]
    exact Subgroup.one_mem _
  exact conjugationFunctorObjIsoOfInvMulMem h1 hg hm X ≪≫ conjugationFunctorOneIso h1 X

/-- When the common refinement has the intersection of the coarse Levi root sets,
its identity piece is a subquotient of the Jacquet module of normalized induction. -/
theorem kpIdentityRefinementGeometricPiece_isSubquotient
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (B C : BlockShape r) (S : BlockRefinement B) (T : BlockRefinement C)
    (h : B.flatten S = C.flatten T)
    (hI : BlockShape.leviRootSubsetEquiv r (B.flatten S) =
      BlockShape.leviRootSubsetEquiv r B ∩ BlockShape.leviRootSubsetEquiv r C)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    let J := BlockShape.leviRootSubsetEquiv r C
    let hC := kpRootShape_leviRootSubsetEquiv r C
    letI := D.topology
    (SmoothRep.pullback (kpShapeLeviEquiv σ D J hC)
      (kpIdentityRefinementGeometricPiece σ D hn B C S T h τ.obj)).IsSubquotient
      ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) ((kpNormalizedInduction σ D hn ε B).obj τ).obj)) := by
  intro J hC
  let : TopologicalSpace σ.Extension := D.topology
  have hw : IsMinimalRepresentative B C 1 :=
    ⟨fun i => index_strictMono B i, fun j => index_strictMono C j⟩
  have hS : kpRootShape r (vanishingRoots (BlockShape.leviRootSubsetEquiv r B) J 1) =
      B.flatten S := by
    rw [vanishingRoots_one, ← hI, kpRootShape_leviRootSubsetEquiv]
  have hT : kpRootShape r (conjugateRoots
      (vanishingRoots (BlockShape.leviRootSubsetEquiv r B) J 1) 1) = C.flatten T := by
    rw [conjugateRoots_one, hS, h]
  obtain ⟨g, hgP, hg, hsq⟩ :=
    exists_kpRefinementGeometricPiece_isSubquotient σ D hn ε B C S T 1 hw hS hT τ
  have hg1 : projection σ g = 1 := hgP.trans (map_one (permutation r F))
  let X := (refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn).obj τ.obj
  let e := (refinedCoveredInductionFunctor.{u, u} C T σ D hn).mapIso
    (conjugationObjIsoOfProjectionEqOne σ D (B.flatten S) (C.flatten T) h g hg1 hg X)
  exact hsq.of_iso_left ((SmoothRep.pullbackFunctor (kpShapeLeviEquiv σ D J hC)).mapIso e)

/-- The partition `(a, b, c)` has exactly the common Levi roots of the two
partitions `(a, b + c)` and `(a + b, c)`. -/
theorem leviRootSubsetEquiv_ofTriple_eq_inter {N a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = N) :
    BlockShape.leviRootSubsetEquiv N (BlockShape.ofTriple a b c ha hb hc h) =
      BlockShape.leviRootSubsetEquiv N (BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c)
        ((Nat.add_assoc a b c).symm.trans h)) ∩
      BlockShape.leviRootSubsetEquiv N (BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h) := by
  let B := BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c) ((Nat.add_assoc a b c).symm.trans h)
  let C := BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h
  let I := BlockShape.leviRootSubsetEquiv N B
  let J := BlockShape.leviRootSubsetEquiv N C
  let L := BlockShape.leviRootSubsetEquiv N (BlockShape.ofTriple a b c ha hb hc h)
  have hLI : L ⊆ I := by
    simpa only [B, rightTriple_flatten ha hb hc h] using
      leviRootSubsetEquiv_flatten_subset B (rightTripleRefinement ha hb hc h)
  have hLJ : L ⊆ J := by
    simpa only [C, leftTriple_flatten ha hb hc h] using
      leviRootSubsetEquiv_flatten_subset C (leftTripleRefinement ha hb hc h)
  apply Finset.eq_of_subset_of_card_le (Finset.subset_inter hLI hLJ : L ⊆ I ∩ J)
  have hI : I.card = N - 2 := BlockShape.leviRootSubsetEquiv_card B
  have hJ : J.card = N - 2 := BlockShape.leviRootSubsetEquiv_card C
  have hL : L.card = N - 3 := BlockShape.leviRootSubsetEquiv_card _
  have hne : I ≠ J := by
    intro he
    have hBC : B = C := (BlockShape.leviRootSubsetEquiv N).injective he
    have hfirst := congrArg (fun Q : BlockShape N => (List.ofFn Q.size).head?) hBC
    change (some a : Option ℕ) = some (a + b) at hfirst
    have := Option.some.inj hfirst
    omega
  have hU : I.card < (I ∪ J).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro he
    have hsub : J ⊆ I := he.symm ▸ (Finset.subset_union_right : J ⊆ I ∪ J)
    exact hne (Finset.eq_of_subset_of_card_le hsub (hI.trans hJ.symm).le).symm
  have hcard := Finset.card_union_add_card_inter I J
  omega

end Langlands.KazhdanPatterson
