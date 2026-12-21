import Langlands.AlgebraicGeometry.FibrewiseDefectSpecialization.Comparison
import Langlands.AlgebraicGeometry.SerreDeltaSpecializationProof
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

/-! # Equivariant comparison with a geometric fibre -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.DefectSpecialization
open NormalizationModuli Defect Scheme.IdealSheafData

private theorem simultaneous_over_field {K : Type u} [Field K] [IsAlgClosed K]
    {X Z : Scheme.{u}} {p : X ⟶ Spec (.of K)} {ξ : Z ⟶ X}
    (hp : IsReducedCurveFamily p) (hξ : IsCurveNormalization ξ) :
    IsReduced X ∧ IsSimultaneousNormalization p ξ := by
  have hf (s : Spec (.of K)) : IsIso (p.fiberι s) := by
    have := isIso_fromSpecResidueField_of_field K s
    change IsIso (pullback.fst p ((Spec (.of K)).fromSpecResidueField s))
    infer_instance
  have := hp.1.isProper
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  let s := IsLocalRing.closedPoint K
  obtain ⟨hr, hd⟩ := hp.2.2 s
  have : IsReduced X := isReduced_of_isOpenImmersion (inv (p.fiberι s))
  have hdim : topologicalKrullDim X ≤ 1 :=
    (inv (p.fiberι s)).topologicalKrullDim_le_of_locallyQuasiFinite.trans_eq hd
  obtain ⟨hfin, hn, hb⟩ := (curveNormalization X Z ξ).1.mp hξ
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_locallyOfFiniteType ξ
  have : IsRegular Z := IsRegular.of_isIntegrallyClosed_stalk
    (fun z => ⟨hn.stalk_isDomain z, hn.stalk_normal z⟩)
    (ξ.topologicalKrullDim_le_of_locallyQuasiFinite.trans hdim)
  obtain ⟨U, hu, -, hi⟩ := hξ.2.2
  refine ⟨inferInstance, ?_⟩
  exact ⟨inferInstance, hb, inferInstance, smooth_of_isRegular _, U, hi,
    fun t => hu.preimage (p.fiberι t).isOpenEmbedding.isOpenMap⟩

variable {Y A : Scheme.{u}} {y : Y ⟶ A} {G : Type v} [Group G]
    {R K : Type u} [CommRing R] [Field K] {b : Spec (.of R) ⟶ A}
    {ρ : G →* Aut (Over.mk y)} {t : Spec (.of K) ⟶ Spec (.of R)}
    {J I : (pullback y b).IdealSheafData}

lemma fibre_square (y : Y ⟶ A) (b : Spec (.of R) ⟶ A) (t : Spec (.of K) ⟶ Spec (.of R)) :
    IsPullback (fibreMap (y := y) (b := b) K t) (pullback.snd y (t ≫ b)) (pullback.snd y b) t := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback y b)
  · simp only [fibreMap, Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
    exact .of_hasPullback _ _
  · simp only [fibreMap, Category.assoc, pullbackLeftPullbackSndIso_inv_fst_snd]

/-- A normalization of the fibre with a bounded presentation and a lifted action. -/
structure Fibre (ρ : G →* Aut (Over.mk y)) (J : (pullback y b).IdealSheafData)
    (t : Spec (.of K) ⟶ Spec (.of R)) where
  W : Scheme.{u}
  η : W ⟶ pullback y (t ≫ b)
  H : (pullback y (t ≫ b)).IdealSheafData
  finite : IsFinite η
  dominant : IsSchemeTheoreticallyDominant η
  normal : IsNormal W
  noetherian : IsLocallyNoetherian W
  bounded : IsBoundedMap η (J.comap (fibreMap K t)) H
  σ : G →* Aut W
  comm : ∀ g, (σ g).asIso.hom ≫ η = η ≫ (fibreAction y ρ K (t ≫ b) g).asIso.hom

attribute [instance] Fibre.finite Fibre.dominant Fibre.normal Fibre.noetherian

abbrev Fibre.space (N : Fibre ρ J t) := Sections (pullback.snd y (t ≫ b)) N.η

def Fibre.act (N : Fibre ρ J t) (g : G) : N.space →ₗ[K] N.space :=
  linear (N.comm g⁻¹) (fibreAction_hom y ρ K (t ≫ b) g⁻¹)

lemma Fibre.finite_space (N : Fibre ρ J t) (hJ : IsFiniteRelativeDivisor (pullback.snd y b) J)
    [IsProper y] : Module.Finite K N.space := by
  have := finite_support (hJ.baseChange (fibre_square y b t)) N.bounded
  exact finite_sections _ _

variable {L : Type w} [AddCommGroup L] (κ : G →* (L ≃ₗ[ℤ] L))

lemma realize [IsAlgClosed K] [Finite G] {D : Y.IdealSheafData} (ρ : G →* Aut (Over.mk y))
    (hb : AdmitsBound y D) (b : Spec (.of R) ⟶ A) (t : Spec (.of K) ⟶ Spec (.of R))
    (hy : ∀ (F : Type u) [Field F] [IsAlgClosed F] (a : Spec (.of F) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a)) :
    ∃ N : Fibre ρ (D.comap (pullback.fst y b)) t,
      fibrewiseNormalizationDefect y ρ κ K (t ≫ b) = equivariantNormalizationDefect K
        (pullback.snd y (t ≫ b)) N.η (fibreAction y ρ K (t ≫ b)) N.σ N.comm
        (fibreAction_hom y ρ K (t ≫ b)) (dualLatticeAction K κ) := by
  obtain ⟨Z, ξ, hξ, σ, hσ, he⟩ := Nat.sInf_mem (defects_nonempty (ρ := ρ) K κ hy (t ≫ b))
  obtain ⟨hr, hs⟩ := simultaneous_over_field (hy K (t ≫ b)) hξ
  obtain ⟨H, hH, -⟩ := hb _ (t ≫ b) ⟨Z, ξ, hs⟩
  have := hs.2.1.isDominant
  have := hs.2.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian (ξ ≫ pullback.snd y (t ≫ b))
  refine ⟨⟨Z, ξ, H, hξ.1, IsSchemeTheoreticallyDominant.of_isDominant ξ, hξ.2.1,
    inferInstance, ?_, σ, hσ⟩, he⟩
  rw [← comap_comp]
  simp only [fibreMap, Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
  exact hH

lemma Fibre.compare [IsProper y] {Z : Scheme.{u}} {ξ : Z ⟶ pullback y b} [IsFinite ξ]
    (hJ : IsFiniteRelativeDivisor (pullback.snd y b) J)
    (hI : IsFlatNumeratorIdeal (pullback.snd y b) J I) (h : IsBoundedMap ξ J I)
    (ha : ∀ g, J.comap (changedAction ρ b g).asIso.hom = J)
    {a : G → (Z ⟶ Z)} (ea : ∀ g, a g ≫ ξ = ξ ≫ (changedAction ρ b g).asIso.hom)
    (φ : CommRingCat.of R ⟶ CommRingCat.of K) (N : Fibre ρ J (Spec.map φ)) :
    letI := φ.hom.toAlgebra
    ∃ e : K ⊗[R] Sections (pullback.snd y b) ξ →ₗ[K] N.space,
      Function.Injective e ∧ (I.comap (fibreMap K (Spec.map φ)) = N.H → Function.Surjective e) ∧
      ∀ g x, e (1 ⊗ₜ[R] linear (ea g⁻¹) (changed_snd ρ b g⁻¹) x) = N.act g (e (1 ⊗ₜ[R] x)) := by
  let := φ.hom.toAlgebra
  obtain ⟨e, hi, hs, p, hp, he⟩ := compare_sections (fibre_square y b (Spec.map φ)) hJ hI h N.bounded
  refine ⟨e, hi, hs, fun g x => ?_⟩
  rw [he, he]
  exact pull_square hp (ea g⁻¹) (N.comm g⁻¹) hp (fibreMap_comm K (Spec.map φ) g⁻¹).symm
    (compare_action h N.bounded hp (ea g⁻¹) (N.comm g⁻¹) (ha g⁻¹) (fibreMap_comm K (Spec.map φ) g⁻¹)) x

end Langlands.AlgebraicGeometry.DefectSpecialization
