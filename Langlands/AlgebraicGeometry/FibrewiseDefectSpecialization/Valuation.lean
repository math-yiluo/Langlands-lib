import Langlands.AlgebraicGeometry.FibrewiseDefectSpecialization.Fibre
import Langlands.AlgebraicGeometry.FibrewiseDefectSpecialization.Linear
import Langlands.AlgebraicGeometry.FibrewiseDefectExtensionProof

/-! # The valuation comparison for the equivariant normalization defect -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.AlgebraicGeometry.DefectSpecialization
open NormalizationModuli Defect Scheme.IdealSheafData

variable {Y A : Scheme.{u}} {y : Y ⟶ A} [IsProper y] {G : Type v} [Group G] [Finite G]
    {R K F : Type u} [CommRing R] [Field K] [Field F] {D : Y.IdealSheafData}
    {ρ : G →* Aut (Over.mk y)} {L : Type w} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : G →* (L ≃ₗ[ℤ] L))

private lemma valuation_le [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K]
    [IsAlgClosed K] [IsAlgClosed F]
    (hD : IsFiniteRelativeDivisor y D) (hb : AdmitsBound y D)
    (hy : ∀ (E : Type u) [Field E] [IsAlgClosed E] (a : Spec (.of E) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a))
    (hρ : ∀ g, D.comap (ρ g).asIso.hom.left = D)
    (b : Spec (.of R) ⟶ A) (φ : CommRingCat.of R ⟶ CommRingCat.of F) :
    fibrewiseNormalizationDefect y ρ κ K (Spec.algebraMap R K ≫ b) ≤
      fibrewiseNormalizationDefect y ρ κ F (Spec.map φ ≫ b) := by
  let J := D.comap (pullback.fst y b)
  have hJ : IsFiniteRelativeDivisor (pullback.snd y b) J := hD.baseChange (.of_hasPullback y b)
  have ha (g : G) : J.comap (changedAction ρ b g).asIso.hom = J := by
    unfold J
    rw [← comap_comp, changed_fst, comap_comp, hρ]
  let t := Spec.algebraMap R K
  obtain ⟨N, hn⟩ := realize κ ρ hb b t hy
  obtain ⟨W, hw⟩ := realize κ ρ hb b (Spec.map φ) hy
  have sq := fibre_square y b t
  obtain ⟨I, hI, he⟩ := SerreDelta.extend_numerator sq hJ N.bounded.isNumeratorIdeal
  have := finite_blowup hJ hI
  have h := hI.1.blowup
  have hi (g : G) : I.comap (changedAction ρ b g).asIso.hom ≤ I := by
    refine stable_numerator sq hI (η := N.η) ?_ (ha g) (fibreMap_comm K t g)
    rw [he]
    exact N.bounded
  choose a ea using fun g => lift_action h (ha g) (hi g)
  let action (g : G) := linear (ea g⁻¹) (changed_snd ρ b g⁻¹)
  have := finite_support hJ h
  have := finite_sections (pullback.snd y b) I.blowupMap
  have := free_sections hJ h
  have := W.finite_space hJ
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let := φ.hom.toAlgebra
  have hN := Fibre.compare hJ hI h ha ea (CommRingCat.ofHom (algebraMap R K)) N
  rw [CommRingCat.hom_ofHom, toAlgebra_algebraMap] at hN
  obtain ⟨e, ei, es, ec⟩ := hN
  obtain ⟨f, fi, _, fc⟩ := Fibre.compare hJ hI h ha ea φ W
  have hle := diagonal_le (R := R) (K := K) (F := F)
    (M := Sections (pullback.snd y b) I.blowupMap) (N := N.space) (W := W.space)
    κ action N.act W.act e f ⟨ei, es he⟩ fi ec fc
  rw [hn, hw]
  exact hle

lemma specialization [IsAlgClosed K] [IsAlgClosed F]
    (hD : IsFiniteRelativeDivisor y D) (hb : AdmitsBound y D)
    (hy : ∀ (E : Type u) [Field E] [IsAlgClosed E] (a : Spec (.of E) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a))
    (hρ : ∀ g, D.comap (ρ g).asIso.hom.left = D)
    {a : Spec (.of K) ⟶ A} {b : Spec (.of F) ⟶ A}
    (h : a (closedPoint K) ⤳ b (closedPoint F)) :
    fibrewiseNormalizationDefect y ρ κ K a ≤ fibrewiseNormalizationDefect y ρ κ F b := by
  obtain ⟨V, c, hc, E, _, r, s, he⟩ := SerreDelta.valuation_bridge h
  let d := Spec.algebraMap E (AlgebraicClosure E)
  have hd := fibrewiseDefectExtensionInvariant A Y y G ρ L κ F (AlgebraicClosure E) b (d ≫ s)
  rw [← hc, ← hd, Category.assoc, ← he, ← Category.assoc]
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (d ≫ r)
  rw [← hφ]
  exact valuation_le κ hD hb hy hρ c φ

end Langlands.AlgebraicGeometry.DefectSpecialization
