import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CoverCompletionUpperRamification
import Langlands.Correspondence.Laumon.CompletionChoiceConjugation
import Langlands.LocalFactor.Ramification.Herbrand.UnramifiedExtension
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport

/-!
# Proof that the upper ramification groups at a point of a cover agree in both completions

This module proves `Langlands.Henniart.Laumon.CoverCompletionUpperRamificationStatement` as
`coverCompletionUpperRamification`. Let `f : Y → X`, `τ`, `cx`, `s`, `c` be as there, with
`a ↦ v_x(s (τ a))` and the valuation of `c` having the same valuation ring on `K(Y)^sep`, and
let `E = pointCoverCompletionField cx τ s ⊆ κ((t))^sep` carry its local-field structure.

* **Decomposition group.** `pointCoverCompletionHom cx τ s` takes values in the stabilizer of
  the place of `c` (`pointCoverCompletionHom_mem_stabilizer`): an element of the absolute Galois
  group of `E` preserves the valuation of `κ((t))^sep`, hence `v_c`.
* **A common dense subfield.** The decomposition field `K_c` of the place of `c` is fixed by that
  stabilizer, so `b ↦ ι(s(τ b))` maps it into `E` (`coverDecompositionEmbedding`). Its image is
  dense in `E` (`denseRange_coverDecompositionEmbedding`): the closure of the image is a subfield
  of `E` containing the image of the decomposition field of `cx`, dense in `κ((t))`, and the
  generators `ι(s(τ(K(Y))))` of `E` over `κ((t))`. The embedding `c.datum.ι₀` of `K_c` into
  `κ_c((t))` is dense by definition of the datum.
* **The same valuation.** Both embeddings induce on `K_c` the relation of `v_c`
  (`vle_iff_coverDecompositionEmbedding`), since the valuation of `E` is, up to equivalence, the
  restriction of the valuation of `κ((t))^sep`.
* **Uniqueness of completions.** Hence a continuous ring isomorphism `e : E ≃ κ_c((t))` extending
  the identity of `K_c` (`exists_ringEquiv_of_denseRange`), which preserves the valuation
  relation; it extends to separable closures, and correcting the extension by an element of the
  absolute Galois group of `κ_c((t))` (`exists_galois_intertwining`) gives
  `Θ : κ((t))^sep ≃ κ_c((t))^sep` over `e` with `Θ ∘ ι ∘ s ∘ τ = c.datum.ι`
  (`exists_pointCoverCompletion_semilinear`).
* **Transport.** Then `pointCoverCompletionHom cx τ s` is conjugation by `Θ` followed by the
  datum isomorphism of `c` (`pointCoverCompletionHom_eq_comp_semilinearAutCongr`), and conjugation
  by `Θ` carries the upper groups of `E` onto those of `κ_c((t))`
  (`Langlands.Ramification.Local.map_localAbsoluteUpperRamificationGroup_of_semilinear`).

This is the uniqueness of the completion of a valued field together with the fact that the upper
ramification filtration of a local field depends only on its valuation (Serre, *Local Fields*,
II §3 and IV §3).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ValuativeRel Topology
open scoped Pointwise

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Langlands.LocalGalois.SepClosed (closureValuation closureValuation_algEquiv_apply)

section Cover

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {x : X} {y : Y}
  (cx : PointCompletionChoice X x) (c : PointCompletionChoice Y y)
  (τ : SeparableClosure Y.functionField ≃+* SeparableClosure X.functionField)
  (s : Gal(SeparableClosure X.functionField/X.functionField))

set_option synthInstance.maxHeartbeats 400000 in
/-- The valuation of a completion datum is invariant under the absolute Galois group of the
completion, acting through `completionGaloisHom`. -/
theorem sepValuation_completionGaloisHom
    (σ : Gal(SeparableClosure (LaurentSeries cx.datum.κ)/LaurentSeries cx.datum.κ))
    (a : SeparableClosure X.functionField) :
    cx.datum.sepValuation (completionGaloisHom cx σ a) = cx.datum.sepValuation a := by
  rw [PlaceCompletionDatum.valuation_apply, PlaceCompletionDatum.valuation_apply,
    completionGaloisHom_ι]
  exact closureValuation_algEquiv_apply _ _ σ _

variable {cx c τ s}

/-- Two valuations with the same valuation ring define the same order. -/
theorem sepValuation_le_iff_of_le_one_iff
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    (a b : SeparableClosure Y.functionField) :
    cx.datum.sepValuation (s (τ a)) ≤ cx.datum.sepValuation (s (τ b)) ↔
      c.datum.sepValuation a ≤ c.datum.sepValuation b := by
  let f : SeparableClosure Y.functionField →+* SeparableClosure X.functionField :=
    s.toRingEquiv.toRingHom.comp τ.toRingHom
  have hf (z : SeparableClosure Y.functionField) : f z = s (τ z) := rfl
  have h : (cx.datum.sepValuation.comap f).IsEquiv c.datum.sepValuation :=
    Valuation.isEquiv_of_val_le_one fun z => by
      rw [Valuation.comap_apply, hf]
      exact hv z
  have h' : cx.datum.sepValuation (f a) ≤ cx.datum.sepValuation (f b) ↔
      c.datum.sepValuation a ≤ c.datum.sepValuation b := h a b
  rwa [hf, hf] at h'

set_option synthInstance.maxHeartbeats 400000 in
/-- `pointCoverCompletionHom` read through `s ∘ τ`: it is `completionGaloisHom cx` of the
element viewed over `κ((t))`. -/
theorem pointCoverCompletionHom_apply_eq
    (σ : Gal(SeparableClosure (LaurentSeries cx.datum.κ)/pointCoverCompletionField cx τ s))
    (a : SeparableClosure Y.functionField) :
    s (τ (pointCoverCompletionHom cx τ s σ a)) =
      completionGaloisHom cx (AlgEquiv.restrictScalars _ σ) (s (τ a)) := by
  rw [coverCompletionHom_apply, RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 400000 in
/-- The image of `pointCoverCompletionHom` lies in the decomposition group of the place of `c`. -/
theorem pointCoverCompletionHom_mem_stabilizer
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    (σ : Gal(SeparableClosure (LaurentSeries cx.datum.κ)/pointCoverCompletionField cx τ s)) :
    pointCoverCompletionHom cx τ s σ ∈
      MulAction.stabilizer Gal(SeparableClosure Y.functionField/Y.functionField) c.Q := by
  rw [c.datum.mem_stabilizer_iff]
  intro z
  rw [← hv, ← hv, pointCoverCompletionHom_apply_eq, sepValuation_completionGaloisHom]

set_option synthInstance.maxHeartbeats 400000 in
/-- The embedding `b ↦ ι(s(τ b))` maps the decomposition field of the place of `c` into
`pointCoverCompletionField cx τ s`: such elements are fixed by its absolute Galois group. -/
theorem mem_pointCoverCompletionField_of_mem
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    {b : SeparableClosure Y.functionField} (hb : b ∈ placeDecompositionField Y c.W c.Q) :
    cx.datum.ι (s (τ b)) ∈ pointCoverCompletionField cx τ s := by
  obtain ⟨e, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := pointCoverCompletionField cx τ s) (cx.datum.ι (s (τ b)))).mpr fun σ => by
      have hfix : pointCoverCompletionHom cx τ s σ b = b :=
        (IntermediateField.mem_fixedField_iff _ _).mp hb _
          (pointCoverCompletionHom_mem_stabilizer hv σ)
      have h1 := completionGaloisHom_ι cx (AlgEquiv.restrictScalars _ σ) (s (τ b))
      rw [← pointCoverCompletionHom_apply_eq, hfix] at h1
      exact h1.symm
  rw [← he]
  exact e.2

set_option synthInstance.maxHeartbeats 400000 in
/-- The preimage under `s ∘ τ` of the decomposition field of the place of `cx` lies in the
decomposition field of the place of `c`. -/
theorem symm_mem_placeDecompositionField [Algebra X.functionField Y.functionField]
    (hτ : ∀ a : X.functionField,
      τ (algebraMap Y.functionField (SeparableClosure Y.functionField)
          (algebraMap X.functionField Y.functionField a)) =
        algebraMap X.functionField (SeparableClosure X.functionField) a)
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    {k : SeparableClosure X.functionField} (hk : k ∈ placeDecompositionField X cx.W cx.Q) :
    τ.symm (s.symm k) ∈ placeDecompositionField Y c.W c.Q := by
  rw [placeDecompositionField, IntermediateField.mem_fixedField_iff]
  intro g hg
  let g' : Gal(SeparableClosure X.functionField/X.functionField) :=
    AlgEquiv.ofRingEquiv (f := (τ.symm.trans g.toRingEquiv).trans τ) fun a => by
      change τ (g (τ.symm (algebraMap _ _ a))) = algebraMap _ _ a
      rw [← hτ a, RingEquiv.symm_apply_apply]
      exact congrArg τ (g.commutes _)
  have hg' (z : SeparableClosure X.functionField) : g' z = τ (g (τ.symm z)) := rfl
  have hh : s * g' * s⁻¹ ∈ MulAction.stabilizer
      Gal(SeparableClosure X.functionField/X.functionField) cx.Q := by
    rw [cx.datum.mem_stabilizer_iff]
    intro z
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, hg', hv,
      c.datum.valuation_apply_of_mem_stabilizer hg, ← hv, RingEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  have h := (IntermediateField.mem_fixedField_iff _ _).mp hk _ hh
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, hg'] at h
  have h2 := congrArg (fun w => τ.symm (s.symm w)) h
  simpa only [AlgEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] using h2

set_option synthInstance.maxHeartbeats 400000 in
/-- The embedding `b ↦ ι(s(τ b))` of the decomposition field of the place of `c` into
`pointCoverCompletionField cx τ s`. -/
def coverDecompositionEmbedding
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1) :
    placeDecompositionField Y c.W c.Q →+* pointCoverCompletionField cx τ s :=
  (cx.datum.ι.comp (s.toRingEquiv.toRingHom.comp
      (τ.toRingHom.comp (placeDecompositionField Y c.W c.Q).val.toRingHom))).codRestrict
    (pointCoverCompletionField cx τ s) fun b => mem_pointCoverCompletionField_of_mem hv b.2

set_option synthInstance.maxHeartbeats 400000 in
@[simp]
theorem coe_coverDecompositionEmbedding
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    (b : placeDecompositionField Y c.W c.Q) :
    (coverDecompositionEmbedding hv b : SeparableClosure (LaurentSeries cx.datum.κ)) =
      cx.datum.ι (s (τ b)) :=
  rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- **Density.** For a topology on `E = pointCoverCompletionField cx τ s` making it a
topological field in which `κ((t)) → E` is continuous, the decomposition field of the place of
`c` is dense in `E`. The closure of its image is a subfield containing the image of the
decomposition field of `cx`, which is dense in `κ((t))`, and the generators `ι(s(τ(K(Y))))`
of `E`. -/
theorem denseRange_coverDecompositionEmbedding [Algebra X.functionField Y.functionField]
    (hτ : ∀ a : X.functionField,
      τ (algebraMap Y.functionField (SeparableClosure Y.functionField)
          (algebraMap X.functionField Y.functionField a)) =
        algebraMap X.functionField (SeparableClosure X.functionField) a)
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    [TopologicalSpace (pointCoverCompletionField cx τ s)]
    [IsTopologicalDivisionRing (pointCoverCompletionField cx τ s)]
    (hcont : Continuous
      (algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s))) :
    DenseRange (coverDecompositionEmbedding hv) := by
  let i := coverDecompositionEmbedding (cx := cx) (c := c) (τ := τ) (s := s) hv
  let M : Subfield (pointCoverCompletionField cx τ s) := i.fieldRange.topologicalClosure
  have hrange : ∀ b, i b ∈ M := fun b =>
    Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.mpr ⟨b, rfl⟩)
  have hF : ∀ a, algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s) a ∈ M := by
    have hclosed : IsClosed ((algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)) ⁻¹' (M : Set (pointCoverCompletionField cx τ s))) :=
      (Subfield.isClosed_topologicalClosure _).preimage hcont
    have hsub : Set.range cx.datum.ι₀ ⊆
        (algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)) ⁻¹' (M : Set (pointCoverCompletionField cx τ s)) := by
      rintro _ ⟨k, rfl⟩
      have hk := symm_mem_placeDecompositionField (c := c) hτ hv k.2
      have heq : algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s) (cx.datum.ι₀ k) = i ⟨_, hk⟩ := by
        apply Subtype.ext
        change algebraMap _ _ (cx.datum.ι₀ k) = cx.datum.ι (s (τ (τ.symm (s.symm k))))
        rw [RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, cx.datum.ι_eq]
      change algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s) (cx.datum.ι₀ k) ∈ M
      rw [heq]
      exact hrange _
    intro a
    exact closure_minimal hsub hclosed (cx.datum.denseRange a)
  let T : IntermediateField (LaurentSeries cx.datum.κ)
      (SeparableClosure (LaurentSeries cx.datum.κ)) :=
    (M.map ((pointCoverCompletionField cx τ s).val :
      pointCoverCompletionField cx τ s →+* SeparableClosure (LaurentSeries cx.datum.κ))).toIntermediateField
      fun a => Subfield.mem_map.mpr ⟨algebraMap _ (pointCoverCompletionField cx τ s) a, hF a, rfl⟩
  have hET : pointCoverCompletionField cx τ s ≤ T := by
    rw [pointCoverCompletionField, coverCompletionField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact Subfield.mem_map.mpr ⟨i (algebraMap Y.functionField _ a), hrange _, rfl⟩
  intro e
  obtain ⟨m, hm, hme⟩ := Subfield.mem_map.mp (hET e.2)
  have hme' : m = e := Subtype.ext hme
  have hM : (M : Set (pointCoverCompletionField cx τ s)) = closure (Set.range i) := by
    rw [← RingHom.coe_fieldRange]
    rfl
  rw [← hM, ← hme']
  exact hm

set_option synthInstance.maxHeartbeats 400000 in
/-- **The valuations agree on the decomposition field.** For a local-field structure on
`E = pointCoverCompletionField cx τ s` extending the valuation of `κ((t))`, the valuation of `E`
and that of the completion `κ_c((t))` of `c` induce the same relation on the decomposition field
of the place of `c`. Both are, up to equivalence, restrictions of valuations of separable
closures (`closureValuation_isEquiv`, `vle_iff_sepValuation`), and the hypothesis `hv` matches
those. -/
theorem vle_iff_coverDecompositionEmbedding
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    [ValuativeRel (pointCoverCompletionField cx τ s)]
    [TopologicalSpace (pointCoverCompletionField cx τ s)]
    [IsNonarchimedeanLocalField (pointCoverCompletionField cx τ s)]
    [ValuativeExtension (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)]
    (a b : placeDecompositionField Y c.W c.Q) :
    coverDecompositionEmbedding hv a ≤ᵥ coverDecompositionEmbedding hv b ↔
      c.datum.ι₀ a ≤ᵥ c.datum.ι₀ b := by
  rw [c.datum.vle_iff_sepValuation, ← sepValuation_le_iff_of_le_one_iff hv,
    Valuation.Compatible.vle_iff_le (v := valuation (pointCoverCompletionField cx τ s)),
    (Langlands.LocalGalois.SepClosed.closureValuation_extends (pointCoverCompletionField cx τ s)
      (SeparableClosure (LaurentSeries cx.datum.κ))).val_isEquiv_comap]
  exact (Langlands.Ramification.Local.closureValuation_isEquiv (LaurentSeries cx.datum.κ)
    (pointCoverCompletionField cx τ s) (SeparableClosure (LaurentSeries cx.datum.κ))
    (cx.datum.ι (s (τ a))) (cx.datum.ι (s (τ b)))).symm

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The two completions at `y` are isomorphic.** For a local-field structure on
`E = pointCoverCompletionField cx τ s` extending the valuation of `κ((t))` and in which
`κ((t)) → E` is continuous, there are a valuation-preserving ring isomorphism
`e : E ≃ κ_c((t))` and an isomorphism `Θ` of separable closures lying over `e` that carries
`ι ∘ s ∘ τ` to the embedding `c.datum.ι`. -/
theorem exists_pointCoverCompletion_semilinear [Algebra X.functionField Y.functionField]
    (hτ : ∀ a : X.functionField,
      τ (algebraMap Y.functionField (SeparableClosure Y.functionField)
          (algebraMap X.functionField Y.functionField a)) =
        algebraMap X.functionField (SeparableClosure X.functionField) a)
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    [ValuativeRel (pointCoverCompletionField cx τ s)]
    [TopologicalSpace (pointCoverCompletionField cx τ s)]
    [IsNonarchimedeanLocalField (pointCoverCompletionField cx τ s)]
    [ValuativeExtension (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)]
    (hcont : Continuous
      (algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s))) :
    ∃ (e : pointCoverCompletionField cx τ s ≃+* LaurentSeries c.datum.κ)
      (_ : ∀ a b, e a ≤ᵥ e b ↔ a ≤ᵥ b)
      (Θ : SeparableClosure (LaurentSeries cx.datum.κ) ≃+*
        SeparableClosure (LaurentSeries c.datum.κ))
      (_ : ∀ z : pointCoverCompletionField cx τ s,
        Θ (algebraMap _ (SeparableClosure (LaurentSeries cx.datum.κ)) z) =
          algebraMap (LaurentSeries c.datum.κ) _ (e z)),
      ∀ a, Θ (cx.datum.ι (s (τ a))) = c.datum.ι a := by
  let := IsTopologicalAddGroup.rightUniformSpace (pointCoverCompletionField cx τ s)
  have := isUniformAddGroup_of_addCommGroup (G := pointCoverCompletionField cx τ s)
  have hd := denseRange_coverDecompositionEmbedding (c := c) hτ hv hcont
  have hrel := vle_iff_coverDecompositionEmbedding (c := c) hv
  have hc : CompleteSpace (pointCoverCompletionField cx τ s) := inferInstance
  have hval : IsValuativeTopology (pointCoverCompletionField cx τ s) := inferInstance
  have hring : IsTopologicalRing (pointCoverCompletionField cx τ s) := inferInstance
  obtain ⟨e, he, -, hei⟩ := exists_ringEquiv_of_denseRange
    (F := placeDecompositionField Y c.W c.Q) (K := pointCoverCompletionField cx τ s)
    (K' := LaurentSeries c.datum.κ) (coverDecompositionEmbedding hv) c.datum.ι₀ hd
    c.datum.denseRange hrel
  obtain ⟨Θ₁, hΘ₁⟩ := exists_ringEquiv_sepClosure_extending
    (Ω := SeparableClosure (LaurentSeries cx.datum.κ))
    (Ω' := SeparableClosure (LaurentSeries c.datum.κ)) e
  obtain ⟨σ, hσ⟩ := exists_galois_intertwining (F := placeDecompositionField Y c.W c.Q)
    (E := SeparableClosure Y.functionField) c.datum.ι₀ c.datum.ι
    (Θ₁.toRingHom.comp (cx.datum.ι.comp (s.toRingEquiv.toRingHom.comp τ.toRingHom)))
    (fun a => c.datum.ι_eq a)
    (fun a => by
      change Θ₁ (cx.datum.ι (s (τ a))) = _
      rw [← coe_coverDecompositionEmbedding hv a, ← IntermediateField.algebraMap_apply, hΘ₁,
        hei])
    c.datum.φ.toMulEquiv c.datum.ι_φ
  refine ⟨e, vle_iff_of_continuous e he, Θ₁.trans σ.symm.toRingEquiv, fun z => ?_, fun a => ?_⟩
  · change σ.symm (Θ₁ (algebraMap _ _ z)) = _
    rw [hΘ₁, AlgEquiv.commutes]
  · change σ.symm (Θ₁ (cx.datum.ι (s (τ a)))) = _
    have h : σ (c.datum.ι a) = Θ₁ (cx.datum.ι (s (τ a))) := hσ a
    rw [← h, AlgEquiv.symm_apply_apply]

set_option synthInstance.maxHeartbeats 400000 in
/-- Through an isomorphism `Θ` as in `exists_pointCoverCompletion_semilinear`,
`pointCoverCompletionHom cx τ s` is conjugation by `Θ` followed by `completionGaloisHom c`. -/
theorem pointCoverCompletionHom_eq_comp_semilinearAutCongr
    (e : pointCoverCompletionField cx τ s ≃+* LaurentSeries c.datum.κ)
    (Θ : SeparableClosure (LaurentSeries cx.datum.κ) ≃+*
      SeparableClosure (LaurentSeries c.datum.κ))
    (hΘ : ∀ z : pointCoverCompletionField cx τ s,
      Θ (algebraMap _ (SeparableClosure (LaurentSeries cx.datum.κ)) z) =
        algebraMap (LaurentSeries c.datum.κ) _ (e z))
    (hι : ∀ a, Θ (cx.datum.ι (s (τ a))) = c.datum.ι a) :
    pointCoverCompletionHom cx τ s =
      (completionGaloisHom c).comp
        (Langlands.Ramification.Local.semilinearAutCongr e Θ hΘ).toMonoidHom := by
  refine MonoidHom.ext fun σ => AlgEquiv.ext fun a => c.datum.ι.injective ?_
  change c.datum.ι (pointCoverCompletionHom cx τ s σ a) =
    c.datum.ι (completionGaloisHom c (Langlands.Ramification.Local.semilinearAutCongr e Θ hΘ σ) a)
  rw [← hι, pointCoverCompletionHom_apply_eq, completionGaloisHom_ι, completionGaloisHom_ι,
    Langlands.Ramification.Local.semilinearAutCongr_apply, ← hι, RingEquiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The upper ramification groups agree.** For a local-field structure on
`E = pointCoverCompletionField cx τ s` extending the valuation of `κ((t))` and in which
`κ((t)) → E` is continuous, the images of the upper ramification groups `G^v` of `E` under
`pointCoverCompletionHom cx τ s` and of `κ_c((t))` under the datum of `c` coincide, for every
real `v`. -/
theorem map_pointCoverCompletionHom_localAbsoluteUpperRamificationGroup
    [Algebra X.functionField Y.functionField]
    (hτ : ∀ a : X.functionField,
      τ (algebraMap Y.functionField (SeparableClosure Y.functionField)
          (algebraMap X.functionField Y.functionField a)) =
        algebraMap X.functionField (SeparableClosure X.functionField) a)
    (hv : ∀ a, cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1)
    [ValuativeRel (pointCoverCompletionField cx τ s)]
    [TopologicalSpace (pointCoverCompletionField cx τ s)]
    [IsNonarchimedeanLocalField (pointCoverCompletionField cx τ s)]
    [ValuativeExtension (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)]
    (hcont : Continuous
      (algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)))
    (v : ℝ) :
    (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
        (pointCoverCompletionField cx τ s) (SeparableClosure (LaurentSeries cx.datum.κ)) v).map
        (pointCoverCompletionHom cx τ s) =
      (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
        (LaurentSeries c.datum.κ) (SeparableClosure (LaurentSeries c.datum.κ)) v).map
        ((AlgEquiv.restrictScalarsHom Y.functionField).comp
          c.datum.φ.toMulEquiv.toMonoidHom) := by
  obtain ⟨e, he, Θ, hΘ, hι⟩ := exists_pointCoverCompletion_semilinear hτ hv hcont
  rw [pointCoverCompletionHom_eq_comp_semilinearAutCongr e Θ hΘ hι, ← Subgroup.map_map,
    Langlands.Ramification.Local.map_localAbsoluteUpperRamificationGroup_of_semilinear e he Θ hΘ
      _ (fun σ z => by simp) v]
  rfl

end Cover

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Proof of `CoverCompletionUpperRamificationStatement`.** With the local-field structure
`localTopologicalData` on `E`, whose topology is the module topology over `κ((t))`, the
inclusion `κ((t)) → E` is continuous, and
`map_pointCoverCompletionHom_localAbsoluteUpperRamificationGroup` applies, for every `v`. -/
theorem coverCompletionUpperRamification : CoverCompletionUpperRamificationStatement.{u} := by
  intro k _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen _ τ hτ x cx s y _ c hv v _
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  have := finiteDimensional_pointCoverCompletionField cx τ hτ s
  let S := Langlands.Ramification.Local.localTopologicalData
    (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)
  let := S.topology
  let := S.valuativeRel
  let := S.valuativeExtension
  let := S.localField
  have := S.moduleTopology
  have hcont : Continuous
      (algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)) :=
    (continuous_id.smul continuous_const).congr fun a => (Algebra.algebraMap_eq_smul_one a).symm
  exact map_pointCoverCompletionHom_localAbsoluteUpperRamificationGroup hτ hv hcont v

end Langlands.Henniart.Laumon
