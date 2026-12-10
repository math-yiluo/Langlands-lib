import Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates
import Langlands.Covering.KazhdanPatterson.KPIntertwiningTailFactorization

/-! # Comparison of the adelic and local intertwining coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Global Langlands.GeneralLinear Langlands.KTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open Langlands.NormalizedTwoCocycle.Extension (projection projection_surjective)
open Langlands.Global.AdelicGindikinKarpelevich (inversionEquiv)
open scoped Classical RestrictedProduct

namespace Langlands.KazhdanPatterson

universe u v

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem borelMatrixUpperUnipotent_weylInversionMatrix {F : Type u} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] {m : ℕ} (w : Equiv.Perm (Fin (m + 1)))
    (b : permutationInversions (m + 1) w⁻¹ → F) :
    borelMatrixUpperUnipotent (weylInversionMatrix w b) =
      (⟨((inversionCoordinates w).symm fun i => b (inversionEquiv w i)).val,
        inversionUnipotent_le_upperUnipotent w
          ((inversionCoordinates w).symm fun i => b (inversionEquiv w i)).2⟩ :
            upperUnipotent (m + 1) F) := by
  apply unitriangularEntryEquiv.injective
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  change ((borelMatrixUpperUnipotent (weylInversionMatrix w b)).val :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j =
    ((inversionCoordinates w).symm fun i => b (inversionEquiv w i)).val i j
  rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv_symm_apply_upper _ hij,
    inversionCoordinates_symm_entry]
  simp only [weylInversionMatrix, Matrix.of_apply, ite_eq_right hij.ne]
  by_cases h : IsInversionRoot w (i, j)
  · have hm : (i, j) ∈ permutationInversions (m + 1) w⁻¹ :=
      (inversionEquiv w ⟨(i, j), h⟩).2
    rw [dite_eq_left hm, dite_eq_left h]
    rfl
  · have hm : (i, j) ∉ permutationInversions (m + 1) w⁻¹ :=
      fun hm => h ((inversionEquiv w).symm ⟨(i, j), hm⟩).2
    rw [dite_eq_right hm, dite_eq_right h]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option hygiene false in
local notation "R" => (m + 1)
variable (v : FinitePlace K)

set_option hygiene false in
local notation "q" => (Sum.inl v : KTheory.NumberFieldPlace K)
set_option hygiene false in
local notation "Fv" => AbsoluteValue.Completion (NumberField.HeightOneSpectrum.adicAbv K v)

variable (C : CentralTwoCocycle (GeneralLinear R Fv) (rootsOfUnity n Fv))
variable (hn : (n : Fv) ≠ 0)
variable (B : LocalSplitData (projection C))

variable (e : (D.localCocycle q).Extension ≃* C.Extension)
variable (he : ∀ z : (D.localCocycle q).Extension, projection C (e z) =
  projection (D.localCocycle q) z)

include he in
private theorem kpLocalUpperUnipotentLift_transport (u : upperUnipotent R Fv) :
    e (kpLocalUpperUnipotentLift D hA q u) = kpUpperUnipotentLift C hn u := by
  let spl := glUpperUnipotentSplitting n hn (projection C) (projection_surjective C)
    C.ker_projection_le_center (C.ker_projection_pow n (fun a => Subtype.ext a.property))
  let transported : {s : upperUnipotent R Fv →* C.Extension // ∀ a, projection C (s a) = a.val} :=
    ⟨e.toMonoidHom.comp (kpLocalUpperUnipotentLift D hA q),
      fun t => (he _).trans (projection_kpLocalUpperUnipotentLift D hA q t)⟩
  exact congrArg (fun s => s.val u) (spl.uniq transported)

include he in
/-- Transport a finite factor of the flat integrand to the local inversion coordinates. -/
theorem kpFinitePlaceIntertwiningLocalFactor_eq
    (ν : Fin R → ℂ) (w : Equiv.Perm (Fin R)) (a x : D.RestrictedLocalCovers)
    (Φ : (D.localCocycle q).Extension → ℂ) (Ψ : C.Extension → ℂ)
    (hΨ : ∀ z, kpLocalHeightCharacter D ν q z * Φ z = Ψ (e z))
    (b : permutationInversions R w⁻¹ → Fv) :
    kpIntertwiningLocalFactor D hA ν w a x q Φ b =
      Ψ (e (a q) * kpInversionLift C hn w (fun i => b (inversionEquiv w i)) * e (x q)) := by
  unfold kpIntertwiningLocalFactor
  dsimp only
  rw [hΨ, map_mul, map_mul]
  erw [kpLocalUpperUnipotentLift_transport D hA v C hn e he,
    kpInversionLift, ← borelMatrixUpperUnipotent_weylInversionMatrix (F := Fv)]
  rfl

/-- In the coordinates and product measure of a finite-place factor of the
adelic intertwining integral, the local integrand agrees with the integrand
on the lifted radical intersection after transporting the scalar section. -/
def KPFinitePlaceIntertwiningIntegralComparisonStatement : Prop :=
  letI : MeasurableSpace Fv := borel _
  (∀ z, projection C (e z) = projection (D.localCocycle q) z) →
  ∀ (μ : Measure Fv), μ.IsAddHaarMeasure →
  ∀ (ν : Fin R → ℂ) (w : Equiv.Perm (Fin R)) (a x : D.RestrictedLocalCovers),
    let g := (e (a q))⁻¹
    ∀ (hg : projection C g = permutation R Fv w),
    ∀ (Φ : (D.localCocycle q).Extension → ℂ) (Ψ : C.Extension → ℂ),
    (∀ z, kpLocalHeightCharacter D ν q z * Φ z = Ψ (e z)) →
    let f := kpIntertwiningLocalFactor D hA ν w a x q Φ
    let f' := fun t : kpIntertwiningSubgroup C B hn g => Ψ (g⁻¹ * t.val * e (x q))
    let μ₀ := Measure.pi fun _ : permutationInversions R w⁻¹ => μ
    let μ₁ := kpInversionMeasure B hn hg μ
    (Integrable f μ₀ ↔ Integrable f' μ₁) ∧ (∫ y, f y ∂μ₀) = ∫ t, f' t ∂μ₁

theorem kpFinitePlaceIntertwiningIntegralComparison :
    KPFinitePlaceIntertwiningIntegralComparisonStatement D hA v C hn B e := by
  let : MeasurableSpace Fv := borel _
  intro he μ hμ ν w a x g hg Φ Ψ hΨ f f' μ₀ μ₁
  let : μ.IsAddHaarMeasure := hμ
  let : BorelSpace Fv := ⟨rfl⟩
  let : SecondCountableTopology Fv :=
    HarmonicAnalysis.GeneralLocalField.secondCountableTopology Fv
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : InversionRoot w => Fv) (inversionEquiv w).symm
  have hmeasure : MeasurePreserving reindex μ₀ (Measure.pi fun _ : InversionRoot w => μ) :=
    measurePreserving_piCongrLeft (fun _ => μ) (inversionEquiv w).symm
  let scalar := fun X : InversionRoot w → Fv =>
    Ψ (g⁻¹ * kpInversionLift C hn w X * e (x q))
  have hcomp : f = scalar ∘ reindex := by
    funext b
    change kpIntertwiningLocalFactor D hA ν w a x q Φ b =
      Ψ (g⁻¹ * kpInversionLift C hn w (fun i => b (inversionEquiv w i)) * e (x q))
    simpa only [g, inv_inv] using
      kpFinitePlaceIntertwiningLocalFactor_eq D hA v C hn e he ν w a x Φ Ψ hΨ b
  constructor
  · rw [integrable_kpInversionMeasure_iff hg μ f', hcomp]
    exact hmeasure.integrable_comp_emb reindex.measurableEmbedding
  · rw [integral_kpInversionMeasure hg μ f', hcomp]
    exact hmeasure.integral_comp' scalar

end Langlands.KazhdanPatterson
