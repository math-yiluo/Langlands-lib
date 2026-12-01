import Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTerm
import Langlands.Correspondence.Laumon.CurveFixedPoints
import Langlands.Correspondence.Laumon.LocalTermDecomposition

/-!
# Local terms of a curve automorphism, from one fixed point at a time

`CurveAutomorphismGraphPointLocalTermStatement` implies `CurveAutomorphismGraphLocalTermStatement`:
an open and closed part `B` of the fixed locus of a nonidentity automorphism of a curve has finitely
many points, all closed, so its local term is the sum of the local terms of its one-point open
subschemes, and the local ring of each of these is that of `B` at the point.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- `CurveAutomorphismGraphPointLocalTermStatement` implies
`CurveAutomorphismGraphLocalTermStatement`. -/
theorem curveAutomorphismGraphLocalTermPointReduction :
    CurveAutomorphismGraphLocalTermPointReductionStatement.{u} := by
  intro hP ℓ _ k _ _ _ _ C _ _ _ σ hσ F B _ _ j _ _
  have hs : σ.hom.left ≫ C.hom = C.hom := Over.w σ.hom
  have hs1 := left_ne_id_of_ne_id hσ
  have hιc : IsClosedImmersion F.ι.left :=
    isClosedImmersion_left_of_isLimit (X := C) (Y := C) (f := 𝟙 C) (g := σ.hom) F.ι F.w F.isLimit
  have : IsProper F.F.hom := by
    rw [← Over.w F.ι]
    infer_instance
  -- the points of `B` are fixed points of nonzero multiplicity
  have hg : Topology.IsClosedEmbedding fun b : B.left ↦ F.ι.left (j.left b) :=
    F.ι.left.isClosedEmbedding.comp j.left.isClosedEmbedding
  have hgS (b : B.left) : σ.hom.left (F.ι.left (j.left b)) = F.ι.left (j.left b) ∧
      fixedPointMultiplicity σ.hom.left (F.ι.left (j.left b)) ≠ 0 :=
    (mem_range_iff_fixedPointMultiplicity_ne_zero σ.hom F.ι F.w F.isLimit _).1 ⟨j.left b, rfl⟩
  -- so `B` is finite and discrete
  have : Finite B.left := by
    have := (finite_setOf_fixedPointMultiplicity_ne_zero σ.hom hσ).to_subtype
    exact Finite.of_injective
      (fun b ↦ (⟨F.ι.left (j.left b), hgS b⟩ :
        {x : C.left | σ.hom.left x = x ∧ fixedPointMultiplicity σ.hom.left x ≠ 0}))
      (fun b b' h ↦ hg.injective (congrArg Subtype.val h))
  have : T1Space B.left := ⟨fun b ↦ by
    rw [hg.isClosed_iff_image_isClosed, Set.image_singleton]
    exact isClosed_of_fixedPointMultiplicity_ne_zero C.hom σ.hom.left hs hs1 (hgS b).2⟩
  let _ : Fintype B.left := Fintype.ofFinite _
  rw [localTerm_eq_sum_localTerm_singletonOpens _ j, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hP ℓ k C σ hσ F _ (openSubOverι B (singletonOpens b) ≫ j) (singletonOpensPoint b)
    (eq_singletonOpensPoint b)]
  refine congrArg (fun n : ℕ∞ ↦ ((n.toNat : ℕ) :
    End (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)))) ?_
  rw [@length_stalk_eq_fixedPointMultiplicity _ _ σ.hom _ F.ι F.w F.isLimit hιc _
      (openSubOverι B (singletonOpens b) ≫ j).left _ (singletonOpensPoint b),
    @length_stalk_eq_fixedPointMultiplicity _ _ σ.hom _ F.ι F.w F.isLimit hιc _ j.left _ b]
  rfl

end Langlands.Henniart.Laumon
