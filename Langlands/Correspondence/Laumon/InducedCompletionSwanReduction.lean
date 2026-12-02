import Langlands.Correspondence.Laumon.InducedCompletionSwanReductionStatement
import Langlands.Correspondence.Laumon.GaloisTransportOpenEmbedding
import Langlands.Correspondence.Laumon.CompletionSwanTransport
import Langlands.Correspondence.HenniartLadicInduction
import Langlands.Weil.Representation.InductionTransport
import WeilConjectures.AlgebraicGeometry.Curve.AdelicStructureSheaf

/-!
# Proof of the reduction of the Swan conductors of an induced representation at a point

`inducedCompletionSwanReduction` proves `InducedCompletionSwanReductionStatement`: the local
induction formula, the Mackey formula for the Swan conductor, the double cosets of the
decomposition group, and the invariants and Swan conductors of the completions of a finite cover
imply `InducedCompletionSwanStatement`.

Let `cx` be a completion choice at `x` with Laurent series field `F = κ((t))` and isomorphism
`φ : Gal(F^sep/F) ≃ D` onto the decomposition group, and `s_y` the double coset representatives
of `CoverPlaceDoubleCosetStatement`. The Mackey formula writes `sw_x(Ind A)` as the sum over the
points `y` above `x` of the Swan conductors along `φ⁻¹` of the representations of `D` induced
from `restrictInduceSubgroup`. Restricted along `φ`, such a representation is the representation
of `Gal(F^sep/F)` induced from the absolute Galois group of
`E_y = pointCoverCompletionField cx τ s_y` (`ladicSwan_induce_restrictInduceSubgroup_eq`), since
`φ⁻¹(D_y)` is the fixing group of `E_y` (`mem_fixingSubgroup_pointCoverCompletionField_iff`).
`LadicSwanInductionStatement` for `E_y / F`, with the invariants of
`CoverCompletionInvariantsStatement` and the Swan comparison of `CoverCompletionSwanStatement`,
gives the summand of `y` (`degreeOver_mul_ladicSwan_summand_eq`).

## Auxiliary results

* `ringChar_datum_κ`, `natCast_ne_zero_residue_datum`, `charP_laurentSeries_datum`: the residue
  field of a completion datum at a point of a `k`-scheme has the characteristic of `k`, so a prime
  `ℓ ≠ char k` is invertible in the residue field of `κ((t))`.
* `continuous_restrictInduceConj`, `Langlands.Henniart.LocalNumerical.isLadicContinuous_restrict`,
  `isLadicDefinedOverFiniteExtension_restrict_hom`: continuity and finite models are preserved by
  restriction.
* `pointCoverDecompositionHom`, `restrictInduceConj_comp_pointCoverDecompositionHom`,
  `continuous_pointCoverCompletionHom`, `isLadicContinuous_restrict_pointCoverCompletionHom`.
-/

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing ValuativeRel
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open scoped Langlands.ClassFieldTheory.Local
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Characteristic

/-- The residue field `κ` of a completion datum at a point of a scheme over `k` with integral
function field has the characteristic of `k`: `k → K(C) → K_Q → κ((t)) ← κ` are field maps. -/
theorem ringChar_datum_κ {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    [C.Over (Spec (.of k))] {z : C} (c : PointCompletionChoice C z) :
    ringChar c.datum.κ = ringChar k := by
  let := C.functionFieldAlgebra k
  let : Algebra (placeDecompositionField C c.W c.Q) (LaurentSeries c.datum.κ) :=
    c.datum.ι₀.toAlgebra
  rw [Algebra.ringChar_eq c.datum.κ (LaurentSeries c.datum.κ),
    ← Algebra.ringChar_eq (placeDecompositionField C c.W c.Q) (LaurentSeries c.datum.κ),
    ← Algebra.ringChar_eq C.functionField (placeDecompositionField C c.W c.Q),
    ← Algebra.ringChar_eq k C.functionField]

/-- A prime `ℓ` different from the characteristic of `k` is nonzero in the residue field of
`κ((t))` for the residue field `κ` of a completion datum. -/
theorem natCast_ne_zero_residue_datum {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    [C.Over (Spec (.of k))] {z : C} (c : PointCompletionChoice C z) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ringChar k ≠ ℓ) : ((ℓ : ℕ) : 𝓀[LaurentSeries c.datum.κ]) ≠ 0 := by
  have hk : (ℓ : c.datum.κ) ≠ 0 := fun h ↦ hℓ (by
    rw [← ringChar_datum_κ C c]
    exact (Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar c.datum.κ) Fact.out).mp
      ((CharP.cast_eq_zero_iff c.datum.κ (ringChar c.datum.κ) ℓ).mp h))
  intro h
  apply hk
  simpa only [map_natCast, map_zero] using
    congrArg (LocalField.Laurent.residueEquiv c.datum.κ) h

/-- `κ((t))` has the characteristic of `k`. -/
theorem charP_laurentSeries_datum {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    [C.Over (Spec (.of k))] {z : C} (c : PointCompletionChoice C z) :
    CharP (LaurentSeries c.datum.κ) (ringChar k) := by
  rw [← ringChar_datum_κ C c, Algebra.ringChar_eq c.datum.κ (LaurentSeries c.datum.κ)]
  exact ringChar.charP _

end Characteristic

section Continuity

variable {G D H : Type*} [Group G] [Group D] [Group H] [TopologicalSpace G]
  [IsTopologicalGroup G] [TopologicalSpace D] [TopologicalSpace H]

/-- `restrictInduceConj` is continuous when `ιD` is continuous and `ιH` an embedding. -/
theorem continuous_restrictInduceConj (ιD : D →* G) (hιD : Continuous ιD) (ιH : H →* G)
    (hιH : Topology.IsEmbedding ιH) (s : G) :
    Continuous (restrictInduceConj ιD ιH hιH.injective s) := by
  refine (InductionAlong.continuous_rangeInverse ιH hιH).comp ?_
  refine Continuous.subtype_mk ?_ _
  change Continuous fun d : restrictInduceSubgroup ιD ιH s ↦ s⁻¹ * ιD d * s⁻¹⁻¹
  exact (continuous_const.mul (hιD.comp continuous_subtype_val)).mul continuous_const

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] in
/-- Restriction preserves being defined over a finite extension of `ℚ_ℓ`. -/
theorem isLadicDefinedOverFiniteExtension_restrict_hom {ℓ : ℕ} [Fact ℓ.Prime] (φ : H →* G)
    {A : FiniteRepresentation (PadicAlgCl ℓ) G} (hA : IsLadicDefinedOverFiniteExtension ℓ A) :
    IsLadicDefinedOverFiniteExtension ℓ (FiniteRepresentation.restrict φ A) := by
  obtain ⟨L, hL, b, hb⟩ := hA
  exact ⟨L, hL, b, fun h i j ↦ hb (φ h) i j⟩

end Continuity

section Transport

variable {C : Scheme.{u}} [IsIntegral C] {z : C} (c : PointCompletionChoice C z)
  {KY : Type u} [Field KY] [Algebra C.functionField KY]
  (τ : SeparableClosure KY ≃+* SeparableClosure C.functionField)
  (hτ : ∀ a : C.functionField, τ (algebraMap KY (SeparableClosure KY)
      (algebraMap C.functionField KY a)) =
    algebraMap C.functionField (SeparableClosure C.functionField) a)
  (s : Gal(SeparableClosure C.functionField/C.functionField))

set_option synthInstance.maxHeartbeats 400000 in
/-- An automorphism `γ` of the separable closure of `κ((t))` fixes
`pointCoverCompletionField c τ s` exactly when `φ(γ)` lies in `restrictInduceSubgroup` for the
embeddings of the decomposition group and of `Gal(KY^sep/KY)` (by `galoisTransportHom τ hτ`). -/
theorem mem_fixingSubgroup_pointCoverCompletionField_iff
    (γ : Gal(SeparableClosure (LaurentSeries c.datum.κ)/LaurentSeries c.datum.κ)) :
    γ ∈ (pointCoverCompletionField c τ s).fixingSubgroup ↔
      c.datum.φ γ ∈ restrictInduceSubgroup
        (AlgEquiv.restrictScalarsHom C.functionField) (galoisTransportHom τ hτ) s := by
  rw [mem_restrictInduceSubgroup, range_galoisTransportHom]
  have key : ∀ b : KY, (s⁻¹ * AlgEquiv.restrictScalarsHom C.functionField (c.datum.φ γ) * s)
        (τ (algebraMap KY (SeparableClosure KY) b)) = τ (algebraMap KY (SeparableClosure KY) b) ↔
      γ (c.datum.ι (s (τ (algebraMap KY (SeparableClosure KY) b)))) =
        c.datum.ι (s (τ (algebraMap KY (SeparableClosure KY) b))) := fun b ↦ by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq,
      ← completionGaloisHom_ι c γ]
    exact c.datum.ι.injective.eq_iff.symm
  constructor
  · intro hγ
    rintro ⟨_, ⟨b, rfl⟩⟩
    exact (key b).mpr (hγ ⟨_, mem_coverCompletionField _ KY c.datum.ι τ s b⟩)
  · intro hγ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    refine (IntermediateField.forall_mem_adjoin_smul_eq_self_iff _ γ).mpr ?_
    rintro _ ⟨b, rfl⟩
    exact (key b).mp (hγ ⟨_, ⟨b, rfl⟩⟩)

set_option synthInstance.maxHeartbeats 400000 in
/-- The homomorphism `σ ↦ φ(σ)` from the absolute Galois group of
`pointCoverCompletionField c τ s` into `restrictInduceSubgroup`. -/
def pointCoverDecompositionHom :
    Gal(SeparableClosure (LaurentSeries c.datum.κ)/pointCoverCompletionField c τ s) →*
      restrictInduceSubgroup
        (AlgEquiv.restrictScalarsHom C.functionField :
          Gal(SeparableClosure C.functionField/placeDecompositionField C c.W c.Q) →*
            Gal(SeparableClosure C.functionField/C.functionField))
        (galoisTransportHom τ hτ) s :=
  (c.datum.φ.toMulEquiv.toMonoidHom.comp
    (AlgEquiv.restrictScalarsHom (LaurentSeries c.datum.κ) :
      Gal(SeparableClosure (LaurentSeries c.datum.κ)/pointCoverCompletionField c τ s) →*
        Gal(SeparableClosure (LaurentSeries c.datum.κ)/LaurentSeries c.datum.κ))).codRestrict
    _ fun σ ↦ (mem_fixingSubgroup_pointCoverCompletionField_iff c τ hτ s _).mp (by
      rw [← range_restrictScalarsHom_intermediateField]
      exact ⟨σ, rfl⟩)

set_option synthInstance.maxHeartbeats 400000 in
/-- `pointCoverCompletionHom` is `restrictInduceConj` after `pointCoverDecompositionHom`. -/
theorem restrictInduceConj_comp_pointCoverDecompositionHom :
    (restrictInduceConj
        (AlgEquiv.restrictScalarsHom C.functionField :
          Gal(SeparableClosure C.functionField/placeDecompositionField C c.W c.Q) →*
            Gal(SeparableClosure C.functionField/C.functionField))
        (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ) s).comp
        (pointCoverDecompositionHom c τ hτ s) =
      pointCoverCompletionHom c τ s := by
  refine MonoidHom.ext fun σ ↦ galoisTransportHom_injective τ hτ (AlgEquiv.ext fun x ↦ ?_)
  rw [MonoidHom.comp_apply, apply_restrictInduceConj, galoisTransportHom_apply,
    coverCompletionHom_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Mackey summand through the completion.** Restricted along the isomorphism `φ` of the
completion datum, the representation of the decomposition group induced from
`restrictInduceSubgroup` is the representation of `Gal(F^sep/F)` induced from the absolute Galois
group of `E = pointCoverCompletionField c τ s`, of `A` restricted along
`pointCoverCompletionHom`; so the two have the same Swan conductor. -/
theorem ladicSwan_induce_restrictInduceSubgroup_eq [FiniteDimensional C.functionField KY]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, u, v} (PadicAlgCl ℓ) Gal(SeparableClosure KY/KY)) :
    haveI := finiteDimensional_pointCoverCompletionField c τ hτ s
    ladicSwan c.datum.φ.symm.toMulEquiv.toMonoidHom
        (FiniteRepresentation.induce
          (restrictInduceSubgroup
            (AlgEquiv.restrictScalarsHom C.functionField :
              Gal(SeparableClosure C.functionField/placeDecompositionField C c.W c.Q) →*
                Gal(SeparableClosure C.functionField/C.functionField))
            (galoisTransportHom τ hτ) s)
          (FiniteRepresentation.restrict
            (restrictInduceConj
              (AlgEquiv.restrictScalarsHom C.functionField :
                Gal(SeparableClosure C.functionField/placeDecompositionField C c.W c.Q) →*
                  Gal(SeparableClosure C.functionField/C.functionField))
              (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ) s) A)) =
      ladicSwan (MonoidHom.id
          Gal(SeparableClosure (LaurentSeries c.datum.κ)/LaurentSeries c.datum.κ))
        (FiniteRepresentation.induceAlong
          (AlgEquiv.restrictScalarsHom (LaurentSeries c.datum.κ))
          (restrictScalarsHom_injective_intermediateField (LaurentSeries c.datum.κ)
            (pointCoverCompletionField c τ s))
          (FiniteRepresentation.restrict (pointCoverCompletionHom c τ s) A)) := by
  have := finiteDimensional_pointCoverCompletionField c τ hτ s
  have h1 := ladicSwan_comp_mulEquiv c.datum.φ.symm.toMulEquiv.toMonoidHom c.datum.φ.toMulEquiv
    (FiniteRepresentation.induce
      (restrictInduceSubgroup
        (AlgEquiv.restrictScalarsHom C.functionField :
          Gal(SeparableClosure C.functionField/placeDecompositionField C c.W c.Q) →*
            Gal(SeparableClosure C.functionField/C.functionField))
        (galoisTransportHom τ hτ) s)
      (FiniteRepresentation.restrict
        (restrictInduceConj
          (AlgEquiv.restrictScalarsHom C.functionField :
            Gal(SeparableClosure C.functionField/placeDecompositionField C c.W c.Q) →*
              Gal(SeparableClosure C.functionField/C.functionField))
          (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ) s) A) :
      FiniteRepresentation.{0, u, max u v} (PadicAlgCl ℓ) _)
  have h2 : c.datum.φ.symm.toMulEquiv.toMonoidHom.comp c.datum.φ.toMulEquiv.toMonoidHom =
      MonoidHom.id _ := by
    ext σ : 1
    exact c.datum.φ.symm_apply_apply σ
  rw [h2] at h1
  refine h1.symm.trans ?_
  refine (ladicSwan_eq_of_equiv _
    (FiniteRepresentation.restrictInduceAlongEquiv c.datum.φ.toMulEquiv
    _ (AlgEquiv.restrictScalarsHom (LaurentSeries c.datum.κ))
    (restrictScalarsHom_injective_intermediateField (LaurentSeries c.datum.κ)
      (pointCoverCompletionField c τ s))
    (pointCoverDecompositionHom c τ hτ s) (fun _ ↦ rfl) (fun γ ↦ by
      rw [range_restrictScalarsHom_intermediateField]
      exact mem_fixingSubgroup_pointCoverCompletionField_iff c τ hτ s γ) _)).trans ?_
  rw [← restrictInduceConj_comp_pointCoverDecompositionHom c τ hτ s]
  rfl

include hτ in
set_option synthInstance.maxHeartbeats 400000 in
/-- `pointCoverCompletionHom c τ s` is continuous for the Krull topologies. -/
theorem continuous_pointCoverCompletionHom [FiniteDimensional C.functionField KY] :
    Continuous (pointCoverCompletionHom c τ s) := by
  have : Algebra.IsIntegral (placeDecompositionField C c.W c.Q)
      (SeparableClosure C.functionField) := Algebra.IsIntegral.tower_top C.functionField
  have : Algebra.IsIntegral (pointCoverCompletionField c τ s)
      (SeparableClosure (LaurentSeries c.datum.κ)) :=
    Algebra.IsIntegral.tower_top (LaurentSeries c.datum.κ)
  rw [← restrictInduceConj_comp_pointCoverDecompositionHom c τ hτ s]
  refine (continuous_restrictInduceConj _ (BrauerComparison.krullRestrictScalars _ _ _).continuous _
    (isOpenEmbedding_galoisTransportHom τ hτ).isEmbedding s).comp ?_
  refine Continuous.subtype_mk ?_ _
  exact c.datum.φ.continuous.comp (BrauerComparison.krullRestrictScalars _ _ _).continuous

include hτ in
set_option synthInstance.maxHeartbeats 400000 in
/-- The restriction of a continuous ℓ-adic representation along `pointCoverCompletionHom` is
continuous. -/
theorem isLadicContinuous_restrict_pointCoverCompletionHom [FiniteDimensional C.functionField KY]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, u, v} (PadicAlgCl ℓ) Gal(SeparableClosure KY/KY))
    (hA : IsLadicContinuous ℓ A) :
    IsLadicContinuous ℓ (FiniteRepresentation.restrict (pointCoverCompletionHom c τ s) A) :=
  Langlands.Henniart.LocalNumerical.isLadicContinuous_restrict ℓ _
    (continuous_pointCoverCompletionHom c τ hτ s) hA

end Transport

/-- The arithmetic of the summand of a point. -/
theorem inducedCompletionSwan_summand_arith {dx dy fE eE δ δy d : ℕ} {ey : ℤ} {Ind L R : ℝ}
    (h4 : Ind = (fE : ℝ) * (L + ((δ : ℝ) + 1 - (eE : ℝ)) * (d : ℝ))) (h3 : L = R)
    (he : (eE : ℤ) = ey) (hf : fE * dx = dy) (hδ : δ = δy) :
    (dx : ℝ) * Ind = (dy : ℝ) * (R + (((δy : ℤ) + 1 - ey : ℤ) : ℝ) * ((d : ℤ) : ℝ)) := by
  subst h3 hδ he hf
  rw [h4]
  push_cast
  ring

set_option synthInstance.maxHeartbeats 400000 in
/-- The summand of a point `y` above `x`. -/
theorem degreeOver_mul_ladicSwan_induceAlong_eq
    (hLSI : LadicSwanInductionStatement.{u, u, v})
    (hC2 : CoverCompletionInvariantsStatement.{u}) (hC3 : CoverCompletionSwanStatement.{u, v})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (hsep : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField) :
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    haveI : FiniteDimensional X.left.functionField Y.left.functionField :=
      f.left.finiteDimensional_functionField hgen
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (A : FiniteRepresentation.{0, u, v} (PadicAlgCl ℓ)
        Gal(SeparableClosure Y.left.functionField/Y.left.functionField))
      (x : X.left.finitePoints) (cx : PointCompletionChoice X.left x.1)
      (s : Gal(SeparableClosure X.left.functionField/X.left.functionField))
      (y : Y.left.finitePoints), f.left y.1 = x.1 →
      ∀ c : PointCompletionChoice Y.left y.1,
        (∀ a : SeparableClosure Y.left.functionField,
          cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1) →
        haveI := finiteDimensional_pointCoverCompletionField cx τ hτ s
        IsLadicContinuous ℓ (FiniteRepresentation.restrict (pointCoverCompletionHom cx τ s) A) →
        IsLadicDefinedOverFiniteExtension ℓ
          (FiniteRepresentation.restrict (pointCoverCompletionHom cx τ s) A) →
        ∀ (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries cx.datum.κ) p],
        ((ℓ : ℕ) : 𝓀[LaurentSeries cx.datum.κ]) ≠ 0 →
        (X.hom.degreeOver x.1 : ℝ) *
            ladicSwan (MonoidHom.id (Gal(SeparableClosure (LaurentSeries cx.datum.κ)/
                LaurentSeries cx.datum.κ)))
              (FiniteRepresentation.induceAlong
                (AlgEquiv.restrictScalarsHom (LaurentSeries cx.datum.κ))
                (restrictScalarsHom_injective_intermediateField (LaurentSeries cx.datum.κ)
                  (pointCoverCompletionField cx τ s))
                (FiniteRepresentation.restrict (pointCoverCompletionHom cx τ s) A)) =
          (Y.hom.degreeOver y.1 : ℝ) *
            (ladicSwan c.datum.φ.symm.toMulEquiv.toMonoidHom
                (FiniteRepresentation.restrict
                  (AlgEquiv.restrictScalarsHom Y.left.functionField :
                    Gal(SeparableClosure Y.left.functionField/
                        placeDecompositionField Y.left c.W c.Q) →*
                      Gal(SeparableClosure Y.left.functionField/Y.left.functionField)) A) +
              ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1 : ℤ) *
                (Module.finrank (PadicAlgCl ℓ) A : ℤ)) := by
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  intro τ hτ A x cx s y hy c hv hcont hfin p _ _ hℓ
  have h2 := hC2 k X Y f hgen hsep τ hτ x cx s y hy c hv
  have := finiteDimensional_pointCoverCompletionField cx τ hτ s
  have h3 := hC3 k X Y f hgen hsep τ hτ x cx s y hy c hv ℓ A
  have h5 := hLSI p (LaurentSeries cx.datum.κ)
    (SeparableClosure (LaurentSeries cx.datum.κ)) (pointCoverCompletionField cx τ s)
    (Langlands.Ramification.Local.localTopologicalData _ _)
  have he := h2.1
  have hf := h2.2.1
  have hd := h2.2.2
  obtain ⟨δ, hδ, hind⟩ := h5
  have h4 := hind ℓ hℓ (FiniteRepresentation.restrict (pointCoverCompletionHom cx τ s) A)
    hcont hfin
  have hδ' : δ = curveDifferentExponent f.left y.1 := by
    let S := Langlands.Ramification.Local.localTopologicalData
      (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)
    let := S.topology
    let := S.valuativeRel
    let := S.valuativeExtension
    let := S.localField
    have hpow : maximalIdeal S.Integers ^ δ =
        maximalIdeal S.Integers ^ curveDifferentExponent f.left y.1 := hδ.symm.trans hd
    exact (Ideal.pow_right_strictAnti _ (IsDiscreteValuationRing.not_a_field _)
      (maximalIdeal.isMaximal _).ne_top).injective hpow
  exact inducedCompletionSwan_summand_arith h4 h3 he hf hδ'

set_option synthInstance.maxHeartbeats 400000 in
/-- The summand of a point `y` above `x` in the Mackey decomposition: `deg x` times the Swan
conductor of the representation of the decomposition group induced from
`restrictInduceSubgroup` is `deg y · (sw_y(A) + (δ_y + 1 − e_y) dim A)`. -/
theorem degreeOver_mul_ladicSwan_summand_eq
    (hLSI : LadicSwanInductionStatement.{u, u, v})
    (hC2 : CoverCompletionInvariantsStatement.{u}) (hC3 : CoverCompletionSwanStatement.{u, v})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (hsep : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField) :
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    haveI : FiniteDimensional X.left.functionField Y.left.functionField :=
      f.left.finiteDimensional_functionField hgen
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (A : FiniteRepresentation.{0, u, v} (PadicAlgCl ℓ)
        Gal(SeparableClosure Y.left.functionField/Y.left.functionField)),
      IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
      ∀ (x : X.left.finitePoints) (cx : PointCompletionChoice X.left x.1)
        (s : Gal(SeparableClosure X.left.functionField/X.left.functionField))
        (y : Y.left.finitePoints), f.left y.1 = x.1 →
        ∀ c : PointCompletionChoice Y.left y.1,
          (∀ a : SeparableClosure Y.left.functionField,
            cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1) →
          (X.hom.degreeOver x.1 : ℝ) *
              ladicSwan cx.datum.φ.symm.toMulEquiv.toMonoidHom
                (FiniteRepresentation.induce
                  (restrictInduceSubgroup
                    (AlgEquiv.restrictScalarsHom X.left.functionField :
                      Gal(SeparableClosure X.left.functionField/
                          placeDecompositionField X.left cx.W cx.Q) →*
                        Gal(SeparableClosure X.left.functionField/X.left.functionField))
                    (galoisTransportHom τ hτ) s)
                  (FiniteRepresentation.restrict
                    (restrictInduceConj
                      (AlgEquiv.restrictScalarsHom X.left.functionField :
                        Gal(SeparableClosure X.left.functionField/
                            placeDecompositionField X.left cx.W cx.Q) →*
                          Gal(SeparableClosure X.left.functionField/X.left.functionField))
                      (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ) s) A)) =
            (Y.hom.degreeOver y.1 : ℝ) *
              (ladicSwan c.datum.φ.symm.toMulEquiv.toMonoidHom
                  (FiniteRepresentation.restrict
                    (AlgEquiv.restrictScalarsHom Y.left.functionField :
                      Gal(SeparableClosure Y.left.functionField/
                          placeDecompositionField Y.left c.W c.Q) →*
                        Gal(SeparableClosure Y.left.functionField/Y.left.functionField)) A) +
                ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1 :
                  ℤ) * (Module.finrank (PadicAlgCl ℓ) A : ℤ)) := by
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  intro τ hτ A hAc hAf x cx s y hy c hv
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have hc := isLadicContinuous_restrict_pointCoverCompletionHom cx τ hτ s A hAc
  have hfin :=
    isLadicDefinedOverFiniteExtension_restrict_hom (pointCoverCompletionHom cx τ s) hAf
  have hℓ : ((ℓ : ℕ) : 𝓀[LaurentSeries cx.datum.κ]) ≠ 0 :=
    natCast_ne_zero_residue_datum (k := k) X.left cx ℓ (Fact.out : ringChar k ≠ ℓ)
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have := charP_laurentSeries_datum (k := k) X.left cx
  refine (congrArg (fun z : ℝ ↦ (X.hom.degreeOver x.1 : ℝ) * z)
    (ladicSwan_induce_restrictInduceSubgroup_eq cx τ hτ s A)).trans ?_
  exact degreeOver_mul_ladicSwan_induceAlong_eq hLSI hC2 hC3 k ℓ X Y f hgen hsep τ hτ A x cx
    s y hy c hv hc hfin (ringChar k) hℓ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Reduction of `InducedCompletionSwanStatement`** to the local induction formula, the Swan
conductor of the restriction of an induced representation, the double cosets of the
decomposition group, and the invariants and Swan conductors of the completions of the cover. -/
theorem inducedCompletionSwanReduction : InducedCompletionSwanReductionStatement.{u, v} := by
  intro hLSI hM hC1 hC2 hC3 k _ _ ℓ _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen hsep
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  intro τ hτ A hAc hAf x cx cy
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  obtain ⟨s, hbij, hval⟩ := hC1 k X Y f hgen hsep τ hτ x cx cy
  have hℓ : ((ℓ : ℕ) : 𝓀[LaurentSeries cx.datum.κ]) ≠ 0 :=
    natCast_ne_zero_residue_datum (k := k) X.left cx ℓ (Fact.out : ringChar k ≠ ℓ)
  have : Algebra.IsIntegral (placeDecompositionField X.left cx.W cx.Q)
      (SeparableClosure X.left.functionField) :=
    Algebra.IsIntegral.tower_top X.left.functionField
  have hιD : Continuous (AlgEquiv.restrictScalarsHom X.left.functionField :
      Gal(SeparableClosure X.left.functionField/placeDecompositionField X.left cx.W cx.Q) →*
        Gal(SeparableClosure X.left.functionField/X.left.functionField)) :=
    (BrauerComparison.krullRestrictScalars _ _ _).continuous
  have hbij' : ∀ g : Gal(SeparableClosure X.left.functionField/X.left.functionField),
      ∃! t : {y : Y.left.finitePoints // y ∈ fibreFinset f x.1},
        ∃ (d : Gal(SeparableClosure X.left.functionField/
              placeDecompositionField X.left cx.W cx.Q))
          (h : Gal(SeparableClosure Y.left.functionField/Y.left.functionField)),
          g = AlgEquiv.restrictScalarsHom X.left.functionField d * s t.1 *
            galoisTransportHom τ hτ h := by
    intro g
    obtain ⟨y, ⟨hy, d, h, hg⟩, huniq⟩ := hbij g
    refine ⟨⟨y, (mem_fibreFinset f y).mpr hy⟩, ⟨d, h, hg⟩, fun t ⟨d', h', hg'⟩ ↦ ?_⟩
    exact Subtype.ext (huniq t.1 ⟨(mem_fibreFinset f t.1).mp t.2, d', h', hg'⟩)
  have hM' := hM (LaurentSeries cx.datum.κ) (SeparableClosure (LaurentSeries cx.datum.κ)) ℓ hℓ
    Gal(SeparableClosure X.left.functionField/X.left.functionField)
    Gal(SeparableClosure X.left.functionField/placeDecompositionField X.left cx.W cx.Q)
    Gal(SeparableClosure Y.left.functionField/Y.left.functionField)
    cx.datum.φ.symm.toMulEquiv.toMonoidHom cx.datum.φ.symm.toHomeomorph.isEmbedding
    (fun σ _ ↦ ⟨cx.datum.φ σ, cx.datum.φ.symm_apply_apply σ⟩) _ hιD (galoisTransportHom τ hτ)
    (isOpenEmbedding_galoisTransportHom τ hτ) A hAc hAf
    {y : Y.left.finitePoints // y ∈ fibreFinset f x.1} (fun t ↦ s t.1) hbij'
  refine (congrArg (fun z : ℝ ↦ (X.hom.degreeOver x.1 : ℝ) * z) hM').trans ?_
  refine (Finset.mul_sum _ _ _).trans ?_
  refine Eq.trans ?_ (finsum_finitePoints_fibre_eq_sum f x.1 _).symm
  refine Eq.trans ?_ (Finset.sum_coe_sort (fibreFinset f x.1) _)
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have key := degreeOver_mul_ladicSwan_summand_eq hLSI hC2 hC3 k ℓ X Y f hgen hsep τ hτ A hAc
    hAf x cx (s t.1) t.1 ((mem_fibreFinset f t.1).mp t.2) (cy t.1)
    (hval t.1 ((mem_fibreFinset f t.1).mp t.2))
  -- the two sides agree syntactically; `rfl` at reducible transparency avoids unfolding them
  refine Eq.trans ?h1 (key.trans ?h2)
  case h1 => rfl
  case h2 => with_reducible_and_instances rfl

end Langlands.Henniart.Laumon
