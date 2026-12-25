import Langlands.Ngo.Counting.GeometricLocalH1
import Langlands.Ngo.Counting.GeometricPicardProjectionProof
import Langlands.Ngo.Counting.PeriodicActionH1Proof
import Langlands.Ngo.Counting.LaurentPicardProof
import Langlands.Ngo.Counting.CompletedTorusComparisonProof
import Langlands.GaloisCohomology.FiniteField.GeometricEvaluationProof

/-! # The local comparison by evaluation in geometric Picard twists -/

noncomputable section

namespace Langlands.Ngo.Counting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function BaseChange.Unitary ProfiniteCohomology

universe u v w r l

private theorem twistCongruence {P Q : Type*} [CommGroup P] [CommGroup Q]
    (s : P ≃* P) (t : Q ≃* Q) (e : P ≃* Q) (he : ∀ p, e (s p) = t (e p)) :
    ∃ d : TwistCoinvariants s ≃* TwistCoinvariants t,
      ∀ p, d (twistClass s p) = twistClass t (e p) := by
  have h : e.toMonoidHom.comp (twistChange s) = (twistChange t).comp e.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change e (x * (s x)⁻¹) = e x * (t (e x))⁻¹
    rw [map_mul, map_inv, he]
  have hr : (twistChange s).range.map e.toMonoidHom = (twistChange t).range := by
    rw [← MonoidHom.range_comp, h, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr e.surjective, Subgroup.map_top]
  exact ⟨QuotientGroup.congr _ _ e hr, fun _ => rfl⟩

private theorem comparePeriodicH1 (k : Type u) [Field k] [Finite k]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (Fr : Γ)
    {A : Type v} [CommGroup A] [MulDistribMulAction Γ A] {R : Type w} [CommGroup R]
    (j : fixedGroup I A →* R) {P : Type r} [CommGroup P] (s : P ≃* P) (φ : R →* P)
    {Q : Type l} [CommGroup Q] (t : Q ≃* Q) (ψ : R →* Q)
    (e : P ≃* Q) (he : ∀ p, e (s p) = t (e p)) (hφ : ∀ x, e (φ x) = ψ x)
    (hp : ∀ x, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n x)
    (hb : ∃! b, IsFrobeniusComparison I Fr j s φ b) :
    IdentifiesLocalH1 k I Fr j t ψ := by
  have hq (y : Q) : ∃ n : ℕ, 0 < n ∧ IsPeriodicPt t n y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨n, hn, hx⟩ := hp x
    exact ⟨n, hn, hx.map (show Semiconj e s t from he)⟩
  let Δ := Gal(AlgebraicClosure k/k)
  let f := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  obtain ⟨⟨a, ha, _⟩, hev⟩ := periodicActionH1 Δ f
    (isZHatGenerator_geometricFrobenius k) Q t hq
  let _ := a
  obtain ⟨c, hc, _⟩ := hev ha
  refine ⟨a, ha, c, hc, ?_⟩
  obtain ⟨d, hd⟩ := twistCongruence s t e he
  let dT := (d.subgroupMap (CommGroup.torsion _)).trans (MulEquiv.subgroupCongr d.map_torsion)
  let α := dT.trans c.symm
  have hα (x) : (c (α x)).val = d x.val := by
    change (c (c.symm (dT x))).val = _
    rw [c.apply_symm_apply]
    rfl
  have hα' (x) : d (α.symm x).val = (c x).val := by
    rw [← hα, α.apply_symm_apply]
  obtain ⟨b, hb, hu⟩ := hb
  refine ⟨b.trans α, ?_, ?_⟩
  · intro z hz y hy x hx
    change (c (α (b _))).val = _
    rw [hα, hb z hz y hy x hx, hd, hφ]
  intro b' hb'
  have eq : b'.trans α.symm = b := by
    apply hu
    intro z hz y hy x hx
    apply d.injective
    change d (α.symm (b' _)).val = _
    rw [hα', hd, hφ]
    exact hb' z hz y hy x hx
  apply MulEquiv.ext
  intro z
  rw [← eq]
  exact (α.apply_symm_apply (b' z)).symm

set_option maxHeartbeats 2000000 in
private theorem geometricLocalH1At (k : Type u) [Field k] [Finite k]
    {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel (LaurentSeries K)]
    [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K]))
    [IsIso b]
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
    (e : CompletedField F ≃ₐ[F] LaurentSeries K)
    (Fr : Gal(SeparableClosure F/F)) (τ : LaurentSeries K ≃ₐ[F] LaurentSeries K)
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F]) :
    let L := CompletedField F
    let E := LaurentSeries K
    let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    ∀ (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
      (hτ : ∀ z, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)),
      TransportsNeutralProjection e σ τ hσ hτ → GeometricLocalH1At k b hb e Fr τ := by
  intro L E σ hσ hτ ht T hT M _ hM A I φ
  obtain ⟨_, hh⟩ := completedTorusComparison F Fr hFr
  obtain ⟨hi, j, _, _, hj, _, hc, _⟩ := hh T hT M hM
  have : IsAffine T.X.left := hT.isMultiplicativeType.isAffine
  have : LocallyOfFiniteType T.X.hom := hT.isMultiplicativeType.locallyOfFiniteType
  have : Smooth M.group.X.hom := hM
  have : ConnectedSpace (integralSpecialFibre F M.group).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected M.group (IntegralModel.residueBaseMap ↥𝒪[F])
  obtain ⟨_, hp⟩ := completedPicard F Fr hFr
  obtain ⟨q, ⟨hq, hqs⟩, _⟩ := ht M
  obtain ⟨r, hr, hrAct, _⟩ := geometricPicardProjection b hb M hM
  obtain ⟨s, hs, _, hrs⟩ := hrAct τ hτ
  refine ⟨hi, j, s, hj, hs, ?_⟩
  refine comparePeriodicH1 k I Fr j (picardAut M L σ hσ) (picardClass M L) s φ (q.trans r)
    (fun y => (congrArg r (hqs y)).trans (hrs _))
    (fun x => (congrArg r (hq x)).trans (hr _)) ?_ ?_
  · with_reducible exact (hp T M).1
  · with_reducible exact hc

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension

set_option maxHeartbeats 5000000 in
/-- Local Galois cohomology is identified by Frobenius evaluation with
first cohomology of the geometric framed twists of a connected model. -/
theorem geometricLocalH1 : GeometricLocalH1Statement.{u} := by
  intro k K _ _ _ _ _ F L E b
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : IsIso b := by unfold b; infer_instance
  obtain ⟨hb, e, he, ha⟩ := laurentPicard k K
  refine ⟨hb, e, he, ?_⟩
  intro Fr hFr σ
  obtain ⟨τ, hσ, hτ, h, hg, ht⟩ := ha Fr hFr
  refine ⟨τ, h, hg, ?_⟩
  have hcomp := geometricLocalH1At (K := K) (F := F) k b hb e Fr τ hFr hσ hτ
  with_reducible exact hcomp ht

end Langlands.Ngo.Counting
