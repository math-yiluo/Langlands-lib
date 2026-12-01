import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.OriginEndFieldComparison
import Langlands.Correspondence.Laumon.CompletionChoiceConjugation
import Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison
import Langlands.Correspondence.Laumon.CompletionWildInertia
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.CompletionConstants
import Langlands.Correspondence.Laumon.EndInertiaBridge
import Langlands.Correspondence.Laumon.TorsionCompletionSwanTransport
import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.Correspondence.Laumon.EndRingSimplePoints
import Langlands.Correspondence.Laumon.EndProjectiveStalk

/-!
# A completion at the origin compared with the end field at `0`

Let `k` be a finite field, `A = affineLine k`, `K = K(A)` its function field and `c` a
`PointCompletionChoice` at the origin `originPoint k` of `A`: an affine open `W` containing the
origin, a maximal ideal `Q` of the integral closure of `Γ(A, W)` in `K^sep` above the origin
(a place of `K^sep`), and a completion datum `D = c.datum`. The datum consists of a dense
embedding `D.ι₀ : K_Q → κ((t))` of the decomposition field `K_Q` of `Q`, an extension
`D.ι : K^sep → κ((t))^sep`, and an isomorphism `D.φ : Gal(κ((t))^sep/κ((t))) ≃ Gal(K^sep/K_Q)`
with `D.ι ∘ D.φ(σ) = σ ∘ D.ι`.

The main result, `exists_sepClosure_hom_endWildInertia`, gives an embedding
`j : K^sep → endGenericClosure k` into the separable closure of the end field, extending
`originFunctionFieldHom k : K → endField k`, such that for every `σ` in the wild inertia of
`κ((t))` there is `ρ ∈ endWildInertia k` with `j ∘ D.φ(σ) = ρ ∘ j`. It is proved in four steps.

1. `exists_sepClosure_hom_valuation_le_one_iff`: some `K`-embedding `j` of `K^sep` into
   `endGenericClosure k` pulls back the valuation `endClosureValuation k` to a valuation with
   the same valuation ring as the valuation `D.sepValuation` of the datum. The valuation of the
   datum is at most `1` on the integral closure of `Γ(A, W)` and less than `1` exactly on `Q`.
   For every `K`-embedding, the pulled-back valuation is at most `1` on `Γ(A, W)` and less than
   `1` exactly on the prime of the origin (`endClosureValuation_sections`). So
   `exists_algEquiv_valuation_le_one_iff` (conjugacy of the places above a prime) corrects an
   arbitrary embedding by an element of `Gal(K^sep/K)`.
2. `mem_bot_of_mem_placeDecompositionField`, `exists_placeDecompositionField_laurentSeries`:
   along such a `j`, the decomposition field `K_Q` lands in `k((t))`. The restrictions of the
   automorphisms of `k((t))^sep` preserve `endClosureValuation k`
   (`endClosureValuation_completionRestriction`). So they restrict to elements of the
   stabilizer of `Q`, which fix `K_Q`.
3. `denseRange_of_algebraMap_eq`, `vle_iff_of_algebraMap_eq`: the resulting embedding
   `K_Q → k((t))` has dense range, because its image contains `k(x)`, and it induces the same
   valuation relation as `D.ι₀`. By uniqueness of completions
   (`exists_ringEquiv_of_denseRange`) there is a continuous isomorphism `e : κ((t)) ≃ k((t))`
   compatible with the two embeddings.
4. `e` extends to an isomorphism `τ` of separable closures compatible with `D.ι` and `j`
   (`exists_ringEquiv_sepClosure_extending`, `exists_galois_intertwining`). Transport of
   automorphisms along `(e, τ)` carries wild inertia to wild inertia
   (`map_localWildInertia_of_semilinear`). Restriction to `endGenericClosure k` carries the wild
   inertia of `k((t))` into `endWildInertia k` (`mem_endWildInertia_completionRestriction`). This
   uses `mem_map_localWildInertia_iff`, the clause of the comparison of the henselian and complete
   ramification that describes the image of wild inertia, with `henselianCompletionGalois`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped NNReal Pointwise

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Langlands.LocalGalois.SepClosed (closureValuation closureValuation_algEquiv_apply)
open Langlands.Ramification.Local (localWildInertia semilinearAutCongr semilinearAutCongr_apply
  map_localWildInertia_of_semilinear)

section Valuation

variable (k : Type u) [Field k] [Finite k]

/-- An element of the end ring has valuation less than `1` exactly when it lies in the maximal
ideal. -/
theorem endClosureValuation_lt_one_iff (x : endRing k) :
    endClosureValuation k (algebraMap (endField k) (endGenericClosure k) (x : endField k)) < 1 ↔
      x ∈ maximalIdeal (endRing k) := by
  constructor
  · intro h
    by_contra hx
    have hu : IsUnit x := by
      rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h1 := congrArg (fun z : endRing k ↦
      endClosureValuation k (algebraMap (endField k) (endGenericClosure k) (z : endField k))) hy
    simp only [Subring.coe_mul, Subring.coe_one, map_mul, map_one] at h1
    have h2 := (mul_le_of_le_one_right zero_le (endClosureValuation_endRing_le_one k y)).trans_lt h
    rw [h1] at h2
    exact lt_irrefl _ h2
  · intro hx
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
      (irreducible_endUniformizer k .zero), Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    simp only [Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (endClosureValuation_endRing_le_one k y)).trans_lt
      (endClosureValuation_endUniformizer_lt_one k)

/-- The valuation of the separable generic closure is invariant under the restrictions of the
automorphisms of the separable closure of `k((t))`. -/
theorem endClosureValuation_completionRestriction
    (ρ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)) (z : endGenericClosure k) :
    endClosureValuation k (completionRestriction k ρ z) = endClosureValuation k z := by
  rw [endClosureValuation_apply, endClosureValuation_apply, completionRestriction_apply]
  exact closureValuation_algEquiv_apply _ _ ρ _

end Valuation

section Wild

variable (k : Type u) [Field k] [Finite k]

/-- The restriction of an element of the wild inertia of `k((t))` lies in the wild inertia of
the end field. -/
theorem mem_endWildInertia_completionRestriction
    {σ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)}
    (hσ : σ ∈ localWildInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))) :
    completionRestriction k σ ∈ endWildInertia k := by
  obtain ⟨hunr, hroot⟩ := (mem_map_localWildInertia_iff k (henselianCompletionGalois k)
    (completionRestriction k σ)).mp ⟨σ, hσ, rfl⟩
  have hconst := (mem_fixingSubgroup_endUnramifiedField_iff k _).mp hunr
  rw [endWildInertia, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  refine AlgEquiv.eq_self_of_mem_adjoin _ ?_ hz
  rintro y (hy | ⟨N, -, hpN, hyN⟩)
  · exact hconst ⟨y, hy⟩
  · exact hroot N hpN y hyN

end Wild

section Sections

variable {k : Type u} [Field k]

/-- On sections over the chart of a completion choice at the origin, the embedding of the
function field into the end field is the germ at the origin followed by the local ring map. -/
theorem originFunctionFieldHom_algebraMap_sections
    (c : PointCompletionChoice (affineLine k) (originPoint k)) (a : Γ(affineLine k, c.W)) :
    originFunctionFieldHom k (algebraMap Γ(affineLine k, c.W) (affineLine k).functionField a) =
      originStalkHom k ((affineLine k).presheaf.germ c.W (originPoint k) c.mem a) := by
  let : Algebra Γ(affineLine k, c.W) ((affineLine k).presheaf.stalk (originPoint k)) :=
    TopCat.Presheaf.algebra_section_stalk (affineLine k).presheaf (⟨originPoint k, c.mem⟩ : c.W)
  have : IsScalarTower Γ(affineLine k, c.W) ((affineLine k).presheaf.stalk (originPoint k))
      (affineLine k).functionField :=
    functionField_isScalarTower (affineLine k) c.W ⟨originPoint k, c.mem⟩
  rw [IsScalarTower.algebraMap_apply Γ(affineLine k, c.W)
    ((affineLine k).presheaf.stalk (originPoint k)) (affineLine k).functionField,
    originFunctionFieldHom_algebraMap]
  rfl

/-- A section over the chart of a completion choice at the origin has germ in the maximal ideal
of the end ring exactly when it lies in the place of the choice. -/
theorem stalkClosedPointTo_germ_mem_maximalIdeal_iff
    (c : PointCompletionChoice (affineLine k) (originPoint k)) (a : Γ(affineLine k, c.W)) :
    (Scheme.stalkClosedPointTo (endTraitToChart k .zero)).hom
        ((affineLine k).presheaf.germ c.W (originPoint k) c.mem a) ∈ maximalIdeal (endRing k) ↔
      algebraMap Γ(affineLine k, c.W)
        (integralClosure Γ(affineLine k, c.W) (SeparableClosure (affineLine k).functionField)) a ∈
          c.Q := by
  let : Algebra Γ(affineLine k, c.W) ((affineLine k).presheaf.stalk (originPoint k)) :=
    TopCat.Presheaf.algebra_section_stalk (affineLine k).presheaf (⟨originPoint k, c.mem⟩ : c.W)
  have : IsLocalization.AtPrime ((affineLine k).presheaf.stalk (originPoint k))
      (c.isAffineOpen.primeIdealOf ⟨originPoint k, c.mem⟩).asIdeal :=
    c.isAffineOpen.isLocalization_stalk ⟨originPoint k, c.mem⟩
  have h1 := IsLocalization.AtPrime.to_map_mem_maximal_iff
    ((affineLine k).presheaf.stalk (originPoint k))
    (c.isAffineOpen.primeIdealOf ⟨originPoint k, c.mem⟩).asIdeal a
  have h2 := Ideal.mem_comap.symm.trans (Iff.of_eq (congrArg (a ∈ ·) c.comap_eq))
  exact (map_mem_nonunits_iff _ _).trans (h1.trans h2.symm)

/-- The coordinate restricted to the chart of a completion choice at the origin is a nonzero
section lying in the place of the choice. -/
theorem exists_sections_ne_zero_mem (c : PointCompletionChoice (affineLine k) (originPoint k)) :
    ∃ r : Γ(affineLine k, c.W), r ≠ 0 ∧ algebraMap Γ(affineLine k, c.W)
      (integralClosure Γ(affineLine k, c.W) (SeparableClosure (affineLine k).functionField)) r ∈
        c.Q := by
  let r : Γ(affineLine k, c.W) :=
    (affineLine k).presheaf.map (homOfLE le_top : c.W ⟶ ⊤).op (lineCoordinate k)
  have hr : (Scheme.stalkClosedPointTo (endTraitToChart k .zero)).hom
      ((affineLine k).presheaf.germ c.W (originPoint k) c.mem r) = endUniformizer k .zero := by
    rw [TopCat.Presheaf.germ_res_apply]
    exact stalkClosedPointTo_endTraitToChart_germ k .zero
  refine ⟨r, fun h0 => ?_, ?_⟩
  · rw [h0, map_zero, map_zero] at hr
    exact endUniformizer_ne_zero k .zero hr.symm
  · rw [← stalkClosedPointTo_germ_mem_maximalIdeal_iff, hr]
    exact (irreducible_endUniformizer k .zero).not_isUnit

variable [Finite k]

/-- The valuation of the end field pulled back along an embedding over `K(A) → endField k` is at
most one on the sections over the chart of a completion choice at the origin, and less than one
exactly on the place of the choice. -/
theorem endClosureValuation_sections (c : PointCompletionChoice (affineLine k) (originPoint k))
    (j : SeparableClosure (affineLine k).functionField →+* endGenericClosure k)
    (hj : ∀ a, j (algebraMap (affineLine k).functionField _ a) =
      algebraMap (endField k) (endGenericClosure k) (originFunctionFieldHom k a))
    (a : Γ(affineLine k, c.W)) :
    endClosureValuation k (j (algebraMap Γ(affineLine k, c.W)
        (SeparableClosure (affineLine k).functionField) a)) ≤ 1 ∧
      (endClosureValuation k (j (algebraMap Γ(affineLine k, c.W)
          (SeparableClosure (affineLine k).functionField) a)) < 1 ↔
        algebraMap Γ(affineLine k, c.W)
          (integralClosure Γ(affineLine k, c.W) (SeparableClosure (affineLine k).functionField))
            a ∈ c.Q) := by
  rw [IsScalarTower.algebraMap_apply Γ(affineLine k, c.W) (affineLine k).functionField
    (SeparableClosure (affineLine k).functionField), hj,
    originFunctionFieldHom_algebraMap_sections]
  exact ⟨endClosureValuation_endRing_le_one k _,
    (endClosureValuation_lt_one_iff k _).trans (stalkClosedPointTo_germ_mem_maximalIdeal_iff c a)⟩

end Sections

section Embedding

variable {k : Type u} [Field k] [Finite k]

set_option synthInstance.maxHeartbeats 400000 in
/-- **An embedding adapted to a completion choice.** For a completion choice `c` at the origin,
there is an embedding `j` of the separable closure of `K(A)` into the separable generic closure
of the end field, extending `originFunctionFieldHom k`, along which the valuation of the end field
has the same valuation ring as the valuation of the completion datum of `c`. -/
theorem exists_sepClosure_hom_valuation_le_one_iff
    (c : PointCompletionChoice (affineLine k) (originPoint k)) :
    ∃ j : SeparableClosure (affineLine k).functionField →+* endGenericClosure k,
      (∀ a, j (algebraMap (affineLine k).functionField _ a) =
        algebraMap (endField k) (endGenericClosure k) (originFunctionFieldHom k a)) ∧
      ∀ x, c.datum.sepValuation x ≤ 1 ↔ endClosureValuation k (j x) ≤ 1 := by
  let : Algebra (affineLine k).functionField (endGenericClosure k) :=
    ((algebraMap (endField k) (endGenericClosure k)).comp (originFunctionFieldHom k)).toAlgebra
  have : IsSepClosed (endGenericClosure k) := IsSepClosure.sep_closed (endField k)
  let j₁ : SeparableClosure (affineLine k).functionField →ₐ[(affineLine k).functionField]
      endGenericClosure k := IsSepClosed.lift
  have : SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
  have := isDedekindDomain_of_isAffineOpen_of_smooth (affineLine k ↘ Spec (.of k)) c.isAffineOpen
  have := functionField_isFractionRing_of_isAffineOpen (affineLine k) c.W c.isAffineOpen
  have := c.isMaximal
  obtain ⟨r, hr, hrQ⟩ := exists_sections_ne_zero_mem c
  obtain ⟨τ, hτ⟩ := exists_algEquiv_valuation_le_one_iff (K := (affineLine k).functionField)
    c.datum.sepValuation
    ((endClosureValuation k).comap j₁.toRingHom) c.Q
    (fun b => by rw [c.datum.valuation_apply]; exact c.datum.integral b)
    (endClosureValuation_sections c j₁.toRingHom (fun a => j₁.commutes a)) hr hrQ
  refine ⟨j₁.toRingHom.comp τ.toRingEquiv.toRingHom, fun a => ?_, fun x => ?_⟩
  · change j₁ (τ (algebraMap _ _ a)) = _
    rw [AlgEquiv.commutes]
    exact j₁.commutes a
  · have h := hτ (τ x)
    rwa [AlgEquiv.symm_apply_apply] at h

set_option synthInstance.maxHeartbeats 400000 in
/-- Along an embedding as in `exists_sepClosure_hom_valuation_le_one_iff`, the decomposition
field of the place of `c` lands in `k((t))`: its image is fixed by the Galois group of
`k((t))`, whose restrictions to the separable generic closure come from the stabilizer of the
place. -/
theorem mem_bot_of_mem_placeDecompositionField
    (c : PointCompletionChoice (affineLine k) (originPoint k))
    (j : SeparableClosure (affineLine k).functionField →+* endGenericClosure k)
    (hj : ∀ a, j (algebraMap (affineLine k).functionField _ a) =
      algebraMap (endField k) (endGenericClosure k) (originFunctionFieldHom k a))
    (hv : ∀ x, c.datum.sepValuation x ≤ 1 ↔ endClosureValuation k (j x) ≤ 1)
    {x : SeparableClosure (affineLine k).functionField}
    (hx : x ∈ placeDecompositionField (affineLine k) c.W c.Q) :
    ((j x : endGenericClosure k) : SeparableClosure (LaurentSeries k)) ∈
      (⊥ : IntermediateField (LaurentSeries k) (SeparableClosure (LaurentSeries k))) := by
  rw [InfiniteGalois.mem_bot_iff_fixed]
  intro ρ
  let : Algebra (affineLine k).functionField (endField k) := (originFunctionFieldHom k).toAlgebra
  let : Algebra (affineLine k).functionField (endGenericClosure k) :=
    ((algebraMap (endField k) (endGenericClosure k)).comp (originFunctionFieldHom k)).toAlgebra
  have : IsScalarTower (affineLine k).functionField (endField k) (endGenericClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra (SeparableClosure (affineLine k).functionField) (endGenericClosure k) :=
    j.toAlgebra
  have : IsScalarTower (affineLine k).functionField
      (SeparableClosure (affineLine k).functionField) (endGenericClosure k) :=
    IsScalarTower.of_algebraMap_eq fun a => (hj a).symm
  let f : endGenericClosure k →ₐ[(affineLine k).functionField] endGenericClosure k :=
    ((completionRestriction k ρ).restrictScalars (affineLine k).functionField).toAlgHom
  let g := f.restrictNormal' (SeparableClosure (affineLine k).functionField)
  have hg : ∀ y, j (g y) = completionRestriction k ρ (j y) := fun y =>
    f.restrictNormal_commutes (SeparableClosure (affineLine k).functionField) y
  have hgQ : g ∈ MulAction.stabilizer
      Gal(SeparableClosure (affineLine k).functionField/(affineLine k).functionField) c.Q := by
    rw [c.datum.mem_stabilizer_iff]
    intro y
    rw [hv, hv, hg, endClosureValuation_completionRestriction]
  have hgx : g x = x := (IntermediateField.mem_fixedField_iff _ _).mp hx g hgQ
  rw [← completionRestriction_apply, ← hg, hgx]

/-- Along an embedding as in `exists_sepClosure_hom_valuation_le_one_iff`, the decomposition
field of the place of `c` embeds into `k((t))`. -/
theorem exists_placeDecompositionField_laurentSeries
    (c : PointCompletionChoice (affineLine k) (originPoint k))
    (j : SeparableClosure (affineLine k).functionField →+* endGenericClosure k)
    (hj : ∀ a, j (algebraMap (affineLine k).functionField _ a) =
      algebraMap (endField k) (endGenericClosure k) (originFunctionFieldHom k a))
    (hv : ∀ x, c.datum.sepValuation x ≤ 1 ↔ endClosureValuation k (j x) ≤ 1) :
    ∃ ι : placeDecompositionField (affineLine k) c.W c.Q →+* LaurentSeries k,
      ∀ x, algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k)) (ι x) =
        ((j x : endGenericClosure k) : SeparableClosure (LaurentSeries k)) := by
  let ψ : placeDecompositionField (affineLine k) c.W c.Q →+* SeparableClosure (LaurentSeries k) :=
    ((endGenericClosure k).val.toRingHom.comp j).comp
      (placeDecompositionField (affineLine k) c.W c.Q).val.toRingHom
  let ψ' := ψ.codRestrict
    (⊥ : IntermediateField (LaurentSeries k) (SeparableClosure (LaurentSeries k)))
    fun x => mem_bot_of_mem_placeDecompositionField c j hj hv x.2
  refine ⟨(IntermediateField.botEquiv (LaurentSeries k)
    (SeparableClosure (LaurentSeries k))).toRingEquiv.toRingHom.comp ψ', fun x => ?_⟩
  have h := congrArg (Subtype.val) ((IntermediateField.botEquiv (LaurentSeries k)
    (SeparableClosure (LaurentSeries k))).symm_apply_apply (ψ' x))
  rw [IntermediateField.botEquiv_symm] at h
  exact h

omit [Finite k] in
/-- The embedding of the decomposition field into `k((t))` has dense range: its image contains
the rational functions. -/
theorem denseRange_of_algebraMap_eq (c : PointCompletionChoice (affineLine k) (originPoint k))
    (j : SeparableClosure (affineLine k).functionField →+* endGenericClosure k)
    (hj : ∀ a, j (algebraMap (affineLine k).functionField _ a) =
      algebraMap (endField k) (endGenericClosure k) (originFunctionFieldHom k a))
    (ι : placeDecompositionField (affineLine k) c.W c.Q →+* LaurentSeries k)
    (hι : ∀ x, algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k)) (ι x) =
      ((j x : endGenericClosure k) : SeparableClosure (LaurentSeries k))) :
    DenseRange ι := by
  refine (LaurentSeries.coe_range_dense (K := k)).mono ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨a, ha⟩ := exists_originFunctionFieldHom_eq k f
  refine ⟨algebraMap (affineLine k).functionField
    (placeDecompositionField (affineLine k) c.W c.Q) a, ?_⟩
  apply (algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))).injective
  rw [hι]
  change ((j (algebraMap _ (SeparableClosure _) a) : endGenericClosure k) :
    SeparableClosure (LaurentSeries k)) = _
  rw [hj, ha]
  rfl

/-- The embedding of the decomposition field into `k((t))` induces the same valuation relation
as the completion datum of `c`. -/
theorem vle_iff_of_algebraMap_eq (c : PointCompletionChoice (affineLine k) (originPoint k))
    (j : SeparableClosure (affineLine k).functionField →+* endGenericClosure k)
    (hv : ∀ x, c.datum.sepValuation x ≤ 1 ↔ endClosureValuation k (j x) ≤ 1)
    (ι : placeDecompositionField (affineLine k) c.W c.Q →+* LaurentSeries k)
    (hι : ∀ x, algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k)) (ι x) =
      ((j x : endGenericClosure k) : SeparableClosure (LaurentSeries k)))
    (a b : placeDecompositionField (affineLine k) c.W c.Q) :
    c.datum.ι₀ a ≤ᵥ c.datum.ι₀ b ↔ ι a ≤ᵥ ι b := by
  rw [PlaceCompletionDatum.vle_iff_sepValuation,
    Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation (LaurentSeries k)),
    (Langlands.LocalGalois.SepClosed.closureValuation_extends (LaurentSeries k)
      (SeparableClosure (LaurentSeries k))).val_isEquiv_comap (ι a) (ι b)]
  simp only [Valuation.comap_apply, hι]
  exact (Valuation.isEquiv_iff_val_le_one.mpr (fun {x} => hv x) :
    c.datum.sepValuation.IsEquiv ((endClosureValuation k).comap j)) a b

end Embedding

section Wild

variable {k : Type u} [Field k] [Finite k]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Wild inertia at a completion choice at the origin.** For a completion choice `c` at the
origin there is an embedding `j` of the separable closure of `K(A)` into the separable generic
closure of the end field, extending `originFunctionFieldHom k`, such that the image under the
Galois isomorphism of `c` of every element of the wild inertia of `κ((t))` is intertwined by `j`
with an element of the wild inertia of the end field. This is the uniqueness of the completion
of `K(A)` at the origin, with the intrinsic nature of wild inertia. -/
theorem exists_sepClosure_hom_endWildInertia
    (c : PointCompletionChoice (affineLine k) (originPoint k)) :
    ∃ j : SeparableClosure (affineLine k).functionField →+* endGenericClosure k,
      (∀ a, j (algebraMap (affineLine k).functionField _ a) =
        algebraMap (endField k) (endGenericClosure k) (originFunctionFieldHom k a)) ∧
      ∀ σ ∈ localWildInertia (LaurentSeries c.datum.κ)
          (SeparableClosure (LaurentSeries c.datum.κ)),
        ∃ ρ ∈ endWildInertia k, ∀ x, j (c.datum.φ σ x) = ρ (j x) := by
  obtain ⟨j, hj, hv⟩ := exists_sepClosure_hom_valuation_le_one_iff c
  obtain ⟨ι, hι⟩ := exists_placeDecompositionField_laurentSeries c j hj hv
  obtain ⟨e, he, -, heι⟩ := exists_ringEquiv_of_denseRange c.datum.ι₀ ι c.datum.denseRange
    (denseRange_of_algebraMap_eq c j hj ι hι) (vle_iff_of_algebraMap_eq c j hv ι hι)
  obtain ⟨τ₁, hτ₁⟩ := exists_ringEquiv_sepClosure_extending
    (Ω := SeparableClosure (LaurentSeries c.datum.κ))
    (Ω' := SeparableClosure (LaurentSeries k)) e
  let ι' : SeparableClosure (affineLine k).functionField →+*
      SeparableClosure (LaurentSeries k) :=
    (endGenericClosure k).val.toRingHom.comp j
  obtain ⟨σ₀, hσ₀⟩ := exists_galois_intertwining
    (F := placeDecompositionField (affineLine k) c.W c.Q)
    (E := SeparableClosure (affineLine k).functionField) c.datum.ι₀ c.datum.ι
    (τ₁.symm.toRingHom.comp ι') (fun a ↦ c.datum.ι_eq a)
    (fun a ↦ by
      have h1 : ι' (algebraMap _ _ a) = τ₁ (algebraMap _ _ (c.datum.ι₀ a)) := by
        rw [hτ₁, heι]
        exact (hι a).symm
      change τ₁.symm (ι' (algebraMap _ _ a)) = _
      rw [h1, RingEquiv.symm_apply_apply])
    c.datum.φ.toMulEquiv c.datum.ι_φ
  let τ : SeparableClosure (LaurentSeries c.datum.κ) ≃+* SeparableClosure (LaurentSeries k) :=
    σ₀.toRingEquiv.trans τ₁
  have hτ : ∀ x, τ (algebraMap (LaurentSeries c.datum.κ) _ x) =
      algebraMap (LaurentSeries k) _ (e x) := fun x => by
    change τ₁ (σ₀ (algebraMap _ _ x)) = _
    rw [AlgEquiv.commutes, hτ₁]
  have hτι : ∀ x, τ (c.datum.ι x) = ι' x := fun x => by
    change τ₁ (σ₀ (c.datum.ι x)) = _
    rw [hσ₀ x]
    exact τ₁.apply_symm_apply _
  refine ⟨j, hj, fun σ hσ => ?_⟩
  let σ' := semilinearAutCongr e τ hτ σ
  have hσ' : σ' ∈ localWildInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k)) := by
    rw [← map_localWildInertia_of_semilinear e (vle_iff_of_continuous e he) τ hτ
      (semilinearAutCongr e τ hτ) (fun σ x ↦ by simp)]
    exact ⟨σ, hσ, rfl⟩
  refine ⟨completionRestriction k σ', mem_endWildInertia_completionRestriction k hσ',
    fun x => Subtype.ext ?_⟩
  rw [completionRestriction_apply]
  change ι' (c.datum.φ σ x) = σ' (ι' x)
  rw [← hτι, ← hτι, c.datum.ι_φ, semilinearAutCongr_apply, RingEquiv.symm_apply_apply]

end Wild

end Langlands.Henniart.Laumon
