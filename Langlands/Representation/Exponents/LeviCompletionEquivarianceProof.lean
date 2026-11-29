import Langlands.Representation.Exponents.LeviCompletionEquivarianceStatement
import Langlands.Representation.Exponents.LeviCompletionStructure
import Langlands.Representation.Jacquet.IwahoriStablePairingData
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof

/-! # Proof of Levi equivariance and uniqueness for the completion comparison -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme Langlands.CompactCompletion
open Langlands.HarishChandraSchwartz (CompactOpenSubgroup)

set_option maxHeartbeats 400000 in
/-- The component formula on the cofinal contraction indices implies the
Levi-equivariant, natural and unique unnormalized completion comparison. -/
theorem leviCompletionEquivariance : LeviCompletionEquivarianceStatement.{u, v} := by
  intro hComparison k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P Pbar M N Nbar p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar
    hmulbar hLevi hPP
  have := hmbar.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology mbar hmbar
  have := leviPoints_nonarchimedeanGroup pbar mbar hpbar hmbar
  let r := leviUnnormalizedJacquetFunctor.{u, v} pbar mbar nbar hpbar hnbar hmbar
  let NG := pointImage (n ≫ p)
  let NbarG := pointImage (nbar ≫ pbar)
  let MG := pointImage (mbar ≫ pbar)
  let e := leviPointsEquiv pbar mbar hpbar hmbar
  let incM (z : rationalPoints M) : rationalPoints G := e z
  let Source (π : SmoothRep.{0, u, v} ℂ (rationalPoints G)) :=
    completionFixed π.representation π.isSmooth NG
  let Target (π : SmoothRep.{0, u, v} ℂ (rationalPoints G)) :=
    completion (r.obj π).representation (r.obj π).isSmooth
  have hMN : MG ≤ Subgroup.normalizer NG :=
    pointImage_opposite_levi_le_normalizer p m n hn pbar mbar hLevi
  have hMNbar : MG ≤ Subgroup.normalizer NbarG :=
    pointImage_le_normalizer pbar mbar nbar hnbar

  obtain ⟨χ, hPχ, hMχ⟩ :=
    DynamicLeviConjugacy.exists_cocharacter_parabolic_levi parabolicDynamic
      dynamicGeometricUnipotentRadical hG hpbar hmbar
  have hNbar : NbarG = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) :=
    pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical hG χ hpbar hPχ hnbar
  have hM : MG = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    dsimp only [MG]
    rw [pointImage_eq_range_carrier, hMχ]
  have hN : NG = (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier
      (Over.mk (𝟙 _)) := by
    apply pointImage_opposite_radical_eq_dynamic parabolicDynamic
      oppositeDynamicParabolicUniqueness hG χ mbar hPχ hMχ hp hm hn hLevi.symm
    rw [inf_comm, hPP, hLevi]
  obtain ⟨g, hc, hB⟩ :=
    RationalPointFamily.dynamic_exists_central_hasOppositeIwahoriContractionBasis hG χ
  have hcentral : ∀ z ∈ MG, z * g = g * z := by
    simpa only [hM] using hc
  have hBasis : Jacquet.HasOppositeIwahoriContractionBasis NbarG MG NG g := by
    simpa only [hNbar, hM, hN] using hB

  let hClosedM : IsClosed (MG : Set (rationalPoints G)) :=
    isClosed_leviPoints pbar mbar hpbar hmbar
  let J (K : CompactOpenSubgroup (rationalPoints G)) :=
    compactIndexComap e (Jacquet.leviCompactIndex MG hClosedM K)
  have hJ (K : CompactOpenSubgroup (rationalPoints G)) (z : rationalPoints M) :
      z ∈ (J K).1 ↔ incM z ∈ K.1 := Iff.rfl
  have hcofinal (A : CompactOpenSubgroup (rationalPoints M)) :
      ∃ K : CompactOpenSubgroup (rationalPoints G),
        Jacquet.IsIwahoriContraction K.1 NbarG MG NG g ∧ (J K).1 ≤ A.1 := by
    obtain ⟨_, ⟨K, hK, rfl⟩, hKA⟩ :=
      Jacquet.oppositeCompressionIndices_levi_cofinal NbarG MG NG g hClosedM hBasis
        (compactIndexComap e.symm A)
    have hle := compactIndexComap_mono e hKA
    rw [compactIndexComap_comap_symm] at hle
    exact ⟨K, hK.1, hle⟩
  have targetExt (π : SmoothRep.{0, u, v} ℂ (rationalPoints G))
      (b c : Target π)
      (hbc : ∀ K, Jacquet.IsIwahoriContraction K.1 NbarG MG NG g →
        b.1 (J K) = c.1 (J K)) : b = c := by
    apply Subtype.ext
    funext A
    obtain ⟨K, hK, hKA⟩ := hcofinal A
    rw [← b.property A (J K) hKA, ← c.property A (J K) hKA, hbc K hK]

  obtain ⟨F, hF, hFnat⟩ :=
    hComparison k G hG P Pbar M N Nbar p m n hp hm hn hmul
      pbar mbar nbar hpbar hmbar hnbar hmulbar hLevi hPP
  let φ (π : SmoothRep.{0, u, v} ℂ (rationalPoints G)) : Source π ≃ₗ[ℂ] Target π :=
    (F π).trans (leviJacquetCompletionNormalizationEquiv
      pbar mbar nbar hpbar hnbar hmbar hmulbar π)
  have hφ (π : SmoothRep.{0, u, v} ℂ (rationalPoints G)) (x : Source π)
      (K : CompactOpenSubgroup (rationalPoints G)) (g' : rationalPoints G)
      (hg' : ∀ z ∈ MG, z * g' = g' * z)
      (hK : Jacquet.IsIwahoriContraction K.1 NbarG MG NG g')
      (A : CompactOpenSubgroup (rationalPoints M))
      (hA : ∀ z, z ∈ A.1 ↔ incM z ∈ K.1) :
      (φ π x).1 A = Jacquet.Localization.mk π.representation NbarG 1 (x.1.1 K) := by
    rw [show MG = pointImage (m ≫ p) from congrArg pointImage hLevi] at hg' hK
    exact hF π x K g' hg' hK A hA
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · intro ψ hψ
    funext π
    apply LinearEquiv.ext
    intro x
    apply targetExt π
    intro K hK
    exact (hψ π x K g hcentral hK (J K) (hJ K)).trans
      (hφ π x K g hcentral hK (J K) (hJ K)).symm
  · intro π z x
    let a := incM z
    have ha : a ∈ MG := (e z).property
    have ha' : a⁻¹ ∈ MG := MG.inv_mem ha
    let y : Source π := ⟨action π.representation π.isSmooth a x.1, by
      intro t ht
      have ht' : a⁻¹ * t * a ∈ NG :=
        (Subgroup.mem_normalizer_iff''.mp (hMN ha) t).mp ht
      change translate π.representation t (translate π.representation a x.1.1) =
        translate π.representation a x.1.1
      rw [← translate_mul, show t * a = a * (a⁻¹ * t * a) by group,
        translate_mul, x.property _ ht']⟩
    refine ⟨y, rfl, ?_⟩
    apply targetExt π
    intro K hK
    have hK' : Jacquet.IsIwahoriContraction (K.conj a⁻¹).1 NbarG MG NG g := by
      simpa only [CompactOpenSubgroup.conj_eq_conjOpenSubgroup] using
        hK.conj_of_normalizes a⁻¹ (hMNbar ha') (MG.le_normalizer ha') (hMN ha')
          (hcentral _ ha')
    have hJ' (w : rationalPoints M) :
        w ∈ ((J K).conj z⁻¹).1 ↔ incM w ∈ (K.conj a⁻¹).1 := by
      rw [CompactOpenSubgroup.mem_conj, hJ, CompactOpenSubgroup.mem_conj]
      simp only [incM, a, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    change (φ π y).1 (J K) =
      (r.obj π).representation z ((φ π x).1 ((J K).conj z⁻¹))
    have hLeft := hφ π y K g hcentral hK (J K) (hJ K)
    have hRight := hφ π x (K.conj a⁻¹) g hcentral hK' ((J K).conj z⁻¹) hJ'
    refine hLeft.trans ?_
    exact congrArg ((r.obj π).representation z) hRight.symm
  · intro π σ f x
    apply Subtype.ext
    funext A
    exact hFnat π σ f x (mapFixed π.isSmooth σ.isSmooth NG (SmoothRep.hom f) x)
      (mapFixed_apply π.isSmooth σ.isSmooth NG (SmoothRep.hom f) x) A

end Langlands.Aubert.General.RepresentedParabolic
