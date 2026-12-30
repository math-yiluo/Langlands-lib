import Langlands.Endoscopy.Weighted.FacetMaxApartmentRank
import Langlands.Endoscopy.Weighted.FacetPairedNormalizers
import Langlands.Endoscopy.Weighted.FacetMaxTorusOfComparison
import Langlands.Endoscopy.Weighted.FacetNormalizerCocycleReduction
import Langlands.Endoscopy.Weighted.FacetRechartProof
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeAlgebraicClosureInfiniteReduction
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof

/-! # Reduction of maximal apartment comparison to transfer on simply connected covers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'

set_option maxHeartbeats 1200000

namespace MaxTorusReduction

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {N : ℕ} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k}

local notation "K" => SeparableClosure F
local notation "baseF" => Spec (CommRingCat.of F)

section Projection

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem project_smul {G H : GroupScheme baseF} (f : G ⟶ H)
    (σ : Gal(K/F)) (a : GeometricLie.Points K G) :
    (σ • a) ≫ f.hom.hom = σ • (a ≫ f.hom.hom) := by
  change (_ ≫ a) ≫ f.hom.hom = _ ≫ a ≫ f.hom.hom
  rw [Category.assoc]

private theorem project_defect {G H : GroupScheme baseF} (f : G ⟶ H)
    (σ : Gal(K/F)) (a : GeometricLie.Points K G) :
    (a⁻¹ * (σ • a)) ≫ f.hom.hom =
      (a ≫ f.hom.hom)⁻¹ * (σ • (a ≫ f.hom.hom)) := by
  rw [MonObj.mul_comp, GrpObj.inv_comp, project_smul]

end Projection

private theorem stabilizes {T : CommGroupScheme baseF} (i : T.toGrp ⟶ C.G)
    (g : GeometricLie.Points K C.G)
    (h : Set.range (C.rechart g).point =
      Set.range (fun y : GeometricLie.Points K T.toGrp => y ≫ i.hom.hom))
    (σ : Gal(K/F)) (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ b, (g⁻¹ * (σ • g)) * (σ • C.point a) * (g⁻¹ * (σ • g))⁻¹ = C.point b := by
  have hmem : (C.rechart g).point a ∈ Set.range (fun y : GeometricLie.Points K T.toGrp =>
      y ≫ i.hom.hom) := by
    rw [← h]
    exact ⟨a, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  have hy' : (σ • y) ≫ i.hom.hom ∈ Set.range (C.rechart g).point := by
    rw [h]
    exact ⟨σ • y, rfl⟩
  obtain ⟨b, hb⟩ := hy'
  change y ≫ i.hom.hom = _ at hy
  have he : g * C.point b * g⁻¹ = σ • (g * C.point a * g⁻¹) := by
    exact (C.rechart_point g b).symm.trans (hb.trans ((project_smul i σ y).trans
      (congrArg (fun x : GeometricLie.Points K C.G => σ • x) (hy.trans (C.rechart_point g a)))))
  rw [smul_mul', smul_mul', smul_inv'] at he
  refine ⟨b, ?_⟩
  calc
    _ = g⁻¹ * ((σ • g) * (σ • C.point a) * (σ • g)⁻¹) * g := by group
    _ = C.point b := by rw [← he]; group

private theorem source (hconj : FacetTameConjugacyStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) (ht : C.Realizes t)
    {H J : GroupScheme baseF} [IsAffineHom J.X.hom] (d : H ⟶ C.G) (π : J ⟶ H)
    (hcover : IsSimplyConnectedDerivedCover d π) :
    ∃ a : GeometricLie.Points K J, (∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a) ∧
      (C.rechart (a ≫ (π ≫ d).hom.hom)).MaxApartment ∧
      ∀ (σ : Gal(K/F)) b,
        let z := (a⁻¹ * (σ • a)) ≫ (π ≫ d).hom.hom
        ∃ b', z * (σ • C.point b) * z⁻¹ = C.point b' := by
  obtain ⟨S, j, hj⟩ := exists_maximalSplitTorus C.G
  have hS : IsSplitTorus S.toGrp := hj.1.1
  obtain ⟨T, i, f, hi, hf⟩ :=
    EnvelopeInfiniteReduction.exists_isMaximalTorus_factor C.G j hS.isTorus hj.1.2
  let : IsAffineHom C.G.X.hom := C.redG.isAffineHom
  let : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  obtain ⟨a, ha, he⟩ := hconj hp hr ht d π hcover i hi
  let g := a ≫ (π ≫ d).hom.hom
  refine ⟨a, ha, ⟨S, hS.isAffineHom, j, hj, ?_⟩, ?_⟩
  · intro s
    have hmem : s ≫ j.hom.hom ∈ Set.range (C.rechart g).point := by
      rw [he]
      refine ⟨s ≫ f.hom.hom, ?_⟩
      change (s ≫ f.hom.hom) ≫ i.hom.hom = s ≫ j.hom.hom
      rw [← hf, Grp.comp_hom_hom, Category.assoc]
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, hb.symm⟩
  · intro σ b
    dsimp only
    rw [project_defect]
    exact stabilizes (C := C) i g he σ b

private theorem trivialize {J : GroupScheme baseF} [IsAffineHom J.X.hom]
    (hJ : IsSimplyConnected J) (c : TwistedConjugacy.Cocycle (Gal(K/F)) (GeometricLie.Points K J))
    (hc : IsLocallyConstant c.val) (hw : ∀ σ ∈ B.tameField.fixingSubgroup, c.val σ = 1) :
    ∃ a : GeometricLie.Points K J, (∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a) ∧
      ∀ σ : Gal(K/F), c.val σ = a⁻¹ * (σ • a) := by
  have he := (LocalDuality.simplyConnectedH1 F K J hJ c hc).symm
  obtain ⟨a, ha⟩ := Quotient.exact he
  have heq (σ : Gal(K/F)) : c.val σ = a⁻¹ * (σ • a) := by
    specialize ha σ
    change c.val σ = a⁻¹ * 1 * (σ • a) at ha
    rw [ha, mul_one]
  refine ⟨a, fun σ hσ => ?_, heq⟩
  exact (inv_mul_eq_one.mp ((heq σ).symm.trans (hw σ hσ))).symm

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {U : Set D.I}

local notation "K'" => SeparableClosure L

private theorem direct (hconj : FacetTameConjugacyStatement.{i,x,y,r,u})
    (htrans : FacetNormalizerCocycleStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (W : Words U) (t : Transport R k) (hc : C.NormalizedBy W) (he : E.NormalizedBy W)
    (ht : C.Realizes t) (ht' : E.Realizes t) :
    ∃ (g : GeometricLie.Points K C.G) (g' : GeometricLie.Points K' E.G),
      C.PairedTransporters E g g' ∧
      (C.rechart g).PairedTransporters (E.rechart g') g⁻¹ g'⁻¹ ∧ (C.rechart g).MaxApartment := by
  obtain ⟨H, J, d, π, h⟩ := simplyConnectedDerivedCoverExistence F C.G C.redG
  obtain ⟨H', J', d', π', h'⟩ := simplyConnectedDerivedCoverExistence L E.G E.redG
  have hJ := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have hJ' := h'.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  let : IsAffineHom J.X.hom := hJ.isAffineHom
  let : IsAffineHom J'.X.hom := hJ'.isAffineHom
  let : Smooth J.X.hom := hJ.smooth
  obtain ⟨a, ha, hmax, hnorm⟩ := source hconj hp hr ht d π h
  let c : TwistedConjugacy.Cocycle (Gal(K/F)) (GeometricLie.Points K J) :=
    ⟨fun σ => a⁻¹ * (σ • a), fun σ τ => by
      change a⁻¹ * ((σ * τ) • a) = a⁻¹ * (σ • a) * σ • (a⁻¹ * (τ • a))
      rw [mul_smul, smul_mul', smul_inv']
      group⟩
  have hlc : IsLocallyConstant c.val :=
    (LocalDuality.InnerFormGalois.isLocallyConstant_smul a).comp (fun y => a⁻¹ * y)
  have hw : ∀ σ ∈ B.tameField.fixingSubgroup, c.val σ = 1 := by
    intro σ hσ
    exact inv_mul_eq_one.mpr (ha σ hσ).symm
  obtain ⟨c', hlc', hw', hpairs⟩ := htrans hp hr W t hc he ht ht' d π d' π' h h' c hlc hw hnorm
  obtain ⟨a', ha', heq⟩ := trivialize h'.isSimplyConnectedCover.isSimplyConnected c' hlc' hw'
  let g := a ≫ (π ≫ d).hom.hom
  let g' := a' ≫ (π' ≫ d').hom.hom
  have hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g := by
    intro σ hσ
    exact (project_smul (π ≫ d) σ a).symm.trans (by rw [ha σ hσ])
  have hg' : ∀ σ' ∈ B'.tameField.fixingSubgroup, σ' • g' = g' := by
    intro σ' hσ'
    exact (project_smul (π' ≫ d') σ' a').symm.trans (by rw [ha' σ' hσ'])
  have pair (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/L))
      (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ') :
      C.PairedNormalizers E (g⁻¹ * (σ • g)) (g'⁻¹ * (σ' • g')) ∧
      C.PairedNormalizers E (g⁻¹ * (σ • g))⁻¹ (g'⁻¹ * (σ' • g'))⁻¹ := by
    have hpair := hpairs τ σ σ' hσ hσ'
    dsimp only [c] at hpair
    rw [heq, project_defect, project_defect] at hpair
    exact hpair
  exact ⟨g, g', ⟨hg, hg', fun τ σ σ' hs hs' => (pair τ σ σ' hs hs').1⟩,
    Chart.pairedTransporters_inverse hg hg' (fun τ σ σ' hs hs' => (pair τ σ σ' hs hs').2), hmax⟩

end MaxTorusReduction

open MaxTorusReduction in
/-- Choose a maximal apartment on the side of larger split rank, transfer the
normalizer cocycle, and compare the ranks using the new common transport. -/
theorem facetMaxTorus_of_cocycle
    (hconj : FacetTameConjugacyStatement.{i,x,y,r,u})
    (hconj' : FacetTameConjugacyStatement.{i,x,y,r,u'})
    (htrans : FacetNormalizerCocycleStatement.{i,x,y,r,u,u'})
    (htrans' : FacetNormalizerCocycleStatement.{i,x,y,r,u',u})
    (hrechart : FacetRechartStatement.{i,x,y,r,u,u'}) :
    FacetMaxTorusStatement.{i,x,y,r,u,u'} := by
  intro D R k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hc he ht ht'
  have hpair : ∃ (g : GeometricLie.Points (SeparableClosure F) C.G)
      (g' : GeometricLie.Points (SeparableClosure L) E.G), C.PairedTransporters E g g' ∧
      (C.rechart g).PairedTransporters (E.rechart g') g⁻¹ g'⁻¹ ∧
      ((C.rechart g).MaxApartment ∧ splitRank E.G ≤ splitRank C.G ∨
       (E.rechart g').MaxApartment ∧ splitRank C.G ≤ splitRank E.G) := by
    rcases le_total (splitRank E.G) (splitRank C.G) with hle | hle
    · obtain ⟨g, g', h, h', hm⟩ := direct hconj htrans hp hr W t hc he ht ht'
      exact ⟨g, g', h, h', Or.inl ⟨hm, hle⟩⟩
    · obtain ⟨g', g, h, h', hm⟩ := direct hconj' htrans' hp hr W t he hc ht' ht
      exact ⟨g, g', h.symm, h'.symm, Or.inr ⟨hm, hle⟩⟩
  obtain ⟨g, g', h, h', hm⟩ := hpair
  obtain ⟨s, hs, hs', -⟩ := hrechart hp hr W t hc he ht ht' (Set.Subset.refl R)
    (𝟙 C.G) (𝟙 E.G) (Chart.Restricts.refl C) (Chart.Restricts.refl E) g g' h
  change (C.rechart (g ≫ 𝟙 C.G.X)).Realizes s at hs
  change (E.rechart (g' ≫ 𝟙 E.G.X)).Realizes s at hs'
  rw [Category.comp_id] at hs hs'
  refine ⟨g, g', s, h, ?_, ?_, hs, hs', h'⟩
  · rcases hm with ⟨hm, -⟩ | ⟨hm, hle⟩
    · exact hm
    · exact hs.maxApartment_iff.mpr (hle.trans (hs'.maxApartment_iff.mp hm))
  · rcases hm with ⟨hm, hle⟩ | ⟨hm, -⟩
    · exact hs'.maxApartment_iff.mpr (hle.trans (hs.maxApartment_iff.mp hm))
    · exact hm

/-- Apply the normalizer comparison to each possible order of the fields. -/
theorem facetMaxTorusOfComparison : FacetMaxTorusOfComparisonStatement.{i,x,y,r,u,u'} := by
  intro hc hc' h h'
  exact facetMaxTorus_of_cocycle hc hc' (facetNormalizerCocycle_of_comparison h)
    (facetNormalizerCocycle_of_comparison h') facetRechart

end Langlands.Endoscopy.Weighted.Facet
