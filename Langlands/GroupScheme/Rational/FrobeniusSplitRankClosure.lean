import Langlands.GroupScheme.Rational.FrobeniusSplitRankPoints
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport
import Langlands.GroupScheme.IdentityComponentGaloisComparison
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties
import Langlands.GroupScheme.Absolute.GeometricBorelBaseChange

/-! # Descent of the closure of a Frobenius-stable geometric subgroup -/

noncomputable section

universe u r

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.FrobeniusSplitRank

open GaloisPointComparison IdentityComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

section Geometric

variable {K : Type u} [Field K] [IsAlgClosed K]
  {G D : GroupScheme (Spec (CommRingCat.of K))}
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType D.X.hom]

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType D.X.hom] [IsAlgClosed K] in
theorem points_injective {i : D ⟶ G} (hi : IsClosedSubgroup i) :
    Function.Injective (rationalPoints.map i) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono i.hom.hom).mp h

omit [LocallyOfFiniteType G.X.hom] in
/-- Pull a point subgroup back to its schematic closure. -/
theorem dense_of_closure {i : D ⟶ G} (hi : IsClosedSubgroup i)
    (H : Subgroup (rationalPoints G))
    (he : (rationalPoints.map i).range = pointClosureSubgroup G H) :
    Dense (rationalPointImage D (H.comap (rationalPoints.map i) : Set _)) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have hH : H ≤ (rationalPoints.map i).range := he.symm ▸ le_pointClosureSubgroup H
  have hsub : rationalPointImage G H ⊆ i.hom.hom.left ''
      rationalPointImage D (H.comap (rationalPoints.map i) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hH hx
    exact ⟨_, ⟨y, hx, rfl⟩, rfl⟩
  intro z
  rw [i.hom.hom.left.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image]
  apply closure_mono hsub
  have hr : Set.range i.hom.hom.left ⊆ closure
      (rationalPointImage G (pointClosureSubgroup G H)) := by
    apply range_left_subset_closure i.hom.hom
    intro y
    rw [SetLike.mem_coe, ← he]
    exact ⟨y, rfl⟩
  refine closure_minimal ?_ isClosed_closure (hr (Set.mem_range_self z))
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Density persists on passing to an open and closed subgroup. -/
theorem dense_of_open {i : D ⟶ G} (hi : IsClosedSubgroup i) [IsOpenImmersion i.hom.hom.left]
    (H : Subgroup (rationalPoints G)) (hd : Dense (rationalPointImage G H)) :
    Dense (rationalPointImage D (H.comap (rationalPoints.map i) : Set _)) := by
  have hs : i.hom.hom.left ⁻¹' rationalPointImage G H ⊆
      rationalPointImage D (H.comap (rationalPoints.map i) : Set _) := by
    intro d hd'
    obtain ⟨x, hx, hxd⟩ := hd'
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp
      (mem_range_of_location_mem hi (x := x) ⟨d, hxd.symm⟩)
    exact ⟨y, hx, i.hom.hom.left.isOpenEmbedding.injective hxd⟩
  intro z
  exact closure_mono hs
    (i.hom.hom.left.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage
      (show z ∈ i.hom.hom.left ⁻¹' closure (rationalPointImage G H) from hd _))

end Geometric

section Descent

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "B" => GroupScheme.baseChange (baseMap k K)
local notation "GK" => baseChanged k K G
local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k K

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- On one geometric point each coefficient automorphism agrees with a
nonnegative power of arithmetic Frobenius. -/
theorem conjugate_mem (H : Subgroup (rationalPoints GK))
    (h : ∀ x ∈ H, rationalConjugate k K G φ x ∈ H)
    (σ : K ≃ₐ[k] K) (x : rationalPoints GK) (hx : x ∈ H) :
    rationalConjugate k K G σ x ∈ H := by
  classical
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let A := Langlands.AlgebraicGeometry.PointTopology.AffineCoordinateRing k G.X
  let e := GaloisPoint.coordinates k G K
  let c := baseChangeCoeffEquiv k K G
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨n, hn⟩ := Langlands.FieldTheory.exists_frobenius_pow_eq_on_finset k K σ
    (s.image (e (c x)))
  have he : rationalConjugate k K G σ x = rationalConjugate k K G (φ ^ n) x := by
    apply c.injective
    apply e.injective
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    dsimp only [e, c]
    rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalConjugate,
      GaloisPoint.coordinates_conjugate, GaloisPoint.coordinates_conjugate]
    exact (hn _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)).symm
  rw [he]
  clear he hn
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', rationalConjugate_mul]; exact h _ ih

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [Fintype k] [IsAlgClosure k K] in
private theorem closure_stable (H : Subgroup (rationalPoints GK))
    (σ : K ≃ₐ[k] K) (h : ∀ x ∈ H, rationalConjugate k K G σ x ∈ H)
    (x : rationalPoints GK) (hx : x ∈ pointClosureSubgroup GK H) :
    rationalConjugate k K G σ x ∈ pointClosureSubgroup GK H := by
  let f := coefficientSchemeMap k K G σ
  have hsub : f '' rationalPointImage GK H ⊆ rationalPointImage GK H := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, h y hy, rationalConjugate_point k K G σ y⟩
  rw [mem_pointClosureSubgroup]
  change (rationalConjugate k K G σ x).left (basePoint K) ∈ _
  rw [rationalConjugate_point]
  exact closure_mono hsub (image_closure_subset_closure_image f.continuous ⟨_, hx, rfl⟩)

/-- Descend the smooth closed subgroup representing the geometric closure.
Only forward stability of the original point group is needed. -/
theorem exists_closure (H : Subgroup (rationalPoints GK))
    (h : ∀ x ∈ H, rationalConjugate k K G φ x ∈ H) :
    ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (i : D ⟶ G),
      IsClosedSubgroup i ∧ Smooth D.X.hom ∧
      (rationalPoints.map ((B).map i)).range = pointClosureSubgroup GK H := by
  have : Smooth (GK).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom (baseMap k K)))
  have : IsAffineHom (GK).X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (baseMap k K)))
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  obtain ⟨Z, j, hj, hs, he⟩ := rationalPointClosureSubgroup K GK H
  have : Smooth Z.X.hom := hs
  have : IsReduced Z.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ Z.X.hom
  have hZ : (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) = pointClosureSubgroup GK H := by
    apply Subgroup.ext
    intro x
    rw [mem_pointClosureSubgroup, ← he]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · exact mem_range_of_location_mem hj
  have hstable (σ : K ≃ₐ[k] K) :
      SubgroupFunctor.range (radicalGaloisHom j σ) = SubgroupFunctor.range j := by
    have hj' : IsClosedSubgroup (radicalGaloisHom j σ) :=
      (hj.baseChange (galoisBaseMap k K σ)).comp_iso (descentBaseChangeIso _ _ _ G)
    let Z' := (GroupScheme.baseChange (galoisBaseMap k K σ)).obj Z
    have : Smooth Z'.X.hom := inferInstanceAs (Smooth (pullback.snd Z.X.hom (galoisBaseMap k K σ)))
    have : IsReduced Z'.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ Z'.X.hom
    have hmap : SubgroupFunctor.range (radicalGaloisHom j σ) =
        SubgroupFunctor.galoisTransport k K G σ (SubgroupFunctor.range j) :=
      (SubgroupFunctor.descentTransport_range (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) G j).symm
    have ht : (SubgroupFunctor.range (radicalGaloisHom j σ)).carrier (Over.mk (𝟙 _)) =
        (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) := by
      apply Subgroup.ext
      intro x
      obtain ⟨y, rfl⟩ := (rationalConjugate k K G σ).surjective x
      rw [hmap, rationalConjugate_mem_galoisTransport_iff, hZ]
      refine ⟨closure_stable H σ (conjugate_mem H h σ) y, fun hy => ?_⟩
      have hinv := closure_stable H σ⁻¹ (conjugate_mem H h σ⁻¹) _ hy
      rwa [← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one] at hinv
    exact le_antisymm (SubgroupFunctor.range_le_of_algClosed_points hj ht.le)
      (SubgroupFunctor.range_le_of_algClosed_points hj' ht.ge)
  obtain ⟨D, i, e, _, hi, hrec⟩ :=
    Descent.GaloisInvariantClosedSubgroup.exists_descent (k := k) (K := K) (G := G) hj hstable
  have : Flat (baseMap k K) := (fieldExtension_fpqc k K).2.1
  have : Surjective (baseMap k K) := (fieldExtension_fpqc k K).1
  have hD := smooth_of_baseChange (baseMap k K) D
    (smooth_of_over_iso ((Grp.forget _).mapIso e) hs)
  refine ⟨D, i, hi, hD, ?_⟩
  change (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap k K)).map i)).carrier
    (Over.mk (𝟙 _)) = _
  rw [hrec, SubgroupFunctor.range_iso_comp, hZ]

end Descent

end Langlands.GroupScheme.FrobeniusSplitRank
