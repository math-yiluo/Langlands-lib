import Langlands.GroupScheme.Rational.QuadraticOppositeBorelExistence
import Langlands.GroupScheme.Rational.QuadraticOppositeBorelPinning
import Langlands.GroupScheme.Rational.GaloisBorelFaceRoots
import Langlands.GroupScheme.Rational.CubicSplitPinningTypeA2
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticSplitIsotropy
import Langlands.GroupScheme.Rational.RootFixedTorusSplitting
import Langlands.GroupScheme.Torus.SignedCharacterSplitting
import Langlands.GroupScheme.Reductive.TitsIndexCartanIsoComparison
import Langlands.LinearAlgebra.CartanD4StarFixedTypeA2

/-! # Isotropy of quadratically quasi-split type D4 over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.LinearAlgebra Langlands.RootDatumNegation

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

section DerivedTorus

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : GaloisPinningData F (SeparableClosure F) G}
  {ν : cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj p.torus)}
  {L : GaloisBorelFaceDerived p ν}

local notation "E" => SeparableClosure F
local notation "b" => algebraBaseMap F E
local notation "TE" => Functor.obj (CommGroupScheme.baseChange b) L.torus
local notation "τ" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) L.torusMap

private theorem derivedCharacterRestriction (R : L.RootModel)
    (χ : characterLattice p.toSplitPinning.torus) :
    R.face.weightMap χ = τ ≫ χ := by
  apply R.isSplit.isPerfPair_latticePairing.bijective_left.injective
  ext z
  change latticePairing TE (R.face.weightMap χ) z = latticePairing TE (τ ≫ χ) z
  have h := R.face.pairing_comm χ z
  rw [R.isRootDatum.1, p.isRootDatum.1, R.coweightMap_eq] at h
  exact h.trans (latticePairing_precomp τ χ z).symm

private theorem derivedTorus_signed (R : L.RootModel)
    (σ : E ≃ₐ[F] E)
    (h : (∀ i, p.rootDatum.root' i ν = 0 →
        characterLattice.galoisRepresentation F E p.torus σ (p.rootDatum.root i) =
          p.rootDatum.root i) ∨
      (∀ i, p.rootDatum.root' i ν = 0 →
        characterLattice.galoisRepresentation F E p.torus σ (p.rootDatum.root i) =
          -p.rootDatum.root i)) :
    (∀ χ : characterLattice TE, characterLattice.galoisRepresentation F E L.torus σ χ = χ) ∨
      (∀ χ : characterLattice TE, characterLattice.galoisRepresentation F E L.torus σ χ = -χ) := by
  let : IsAffineHom L.derived.X.hom := L.derivedAffine
  let : LocallyOfFiniteType L.derived.X.hom := L.derivedFiniteType
  have hsem := isSemisimpleFieldExtension F E L.derived L.isSimplyConnected.isSemisimple
  have hj : IsClosedSubgroup ((GroupScheme.baseChange b).map L.torusInclusion) :=
    L.torus_maximal.2.1.baseChange b
  let ρ := characterLattice.galoisRepresentation F E L.torus σ
  have hroot (a : R.rootIndex) :
      R.rootDatum.root a = τ ≫ p.rootDatum.root (R.face.indexEquiv a).val :=
    (R.face.root_eq a).trans (derivedCharacterRestriction R _)
  have hact (a : R.rootIndex) :
      ρ (R.rootDatum.root a) =
        τ ≫ characterLattice.galoisRepresentation F E p.torus σ
          (p.rootDatum.root (R.face.indexEquiv a).val) :=
    (congrArg ρ (hroot a)).trans (characterLattice.galoisRepresentation_naturality F E
      L.torusMap σ (p.rootDatum.root (R.face.indexEquiv a).val))
  rcases h with hpos | hneg
  · left
    intro χ
    apply hsem.character_eq_of_fixed_roots R.isSplit hj R.isRootDatum ρ
    intro α hα
    rw [← R.isRootDatum.2.1] at hα
    obtain ⟨a, rfl⟩ := hα
    exact (hact a).trans ((congrArg (τ ≫ ·) (hpos _ (R.face.root'_index a))).trans (hroot a).symm)
  · right
    intro χ
    have hfix : (-ρ) χ = χ := by
      apply hsem.character_eq_of_fixed_roots R.isSplit hj R.isRootDatum (-ρ)
      intro α hα
      rw [← R.isRootDatum.2.1] at hα
      obtain ⟨a, rfl⟩ := hα
      have ha := (hact a).trans (congrArg (τ ≫ ·) (hneg _ (R.face.root'_index a)))
      rw [Preadditive.comp_neg, ← hroot a] at ha
      exact (congrArg Neg.neg ha).trans (neg_neg _)
    exact neg_eq_iff_eq_neg.mp hfix

end DerivedTorus

section Isotropy

/-- A simply connected group of type D4 over a totally complex number field that
becomes quasi-split over a quadratic extension has positive split rank. -/
def NumberFieldTypeD4QuadraticQuasiSplitIsotropyStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F], IsTotallyComplex F →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 4),
      IsSimplyConnected G →
      (∀ a b, d.cartan a b = CartanMatrix.D 4 (e a) (e b)) →
      ∀ (Q : IntermediateField F (SeparableClosure F)) [FiniteDimensional F Q] [IsGalois F Q],
        Module.finrank F Q = 2 →
        IsQuasiSplit ((GroupScheme.baseChange (algebraBaseMap F Q)).obj G) → ¬ IsAnisotropic G

theorem numberFieldTypeD4QuadraticQuasiSplitIsotropy :
    NumberFieldTypeD4QuadraticQuasiSplitIsotropyStatement.{u} := by
  classical
  intro F _ _ hF G _ _ d e hsc hD Q _ _ hQ hqs hani
  let E := SeparableClosure F
  let b := algebraBaseMap F E
  let B := GroupScheme.baseChange b
  obtain ⟨T, t, ht⟩ := exists_quadraticOppositeBorelTorus hQ hsc.isSemisimple.isConnectedReductive hqs
  obtain ⟨p, eT, heT, v, hpair, _, hs⟩ := exists_quadraticOppositeBorelPinning t Q hQ hsc ht d e hD
  let eG : p.torus.toGrp ≅ T.toGrp :=
    ⟨CommGroupScheme.groupHom eT.hom, CommGroupScheme.groupHom eT.inv,
      congrArg CommGroupScheme.groupHom eT.hom_inv_id,
      congrArg CommGroupScheme.groupHom eT.inv_hom_id⟩
  have hmax : IsMaximalTorus p.inclusion := by
    rw [← heT]
    exact ht.2.1.iso_comp (T' := p.torus) eG
  let q : p.base.support ≃ Fin 4 := v.symm.trans e
  have hcart (i j : Fin 4) :
      p.rootDatum.pairing (q.symm i).val (q.symm j).val = CartanMatrix.D 4 i j := by
    change p.rootDatum.pairing (v (e.symm i)).val (v (e.symm j)).val = _
    rw [hpair, hD, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨s, hA, hfix⟩ := exists_reflection_fixed_pair_of_typeD4 p.rootDatum p.base q hcart
  let Δ := p.base.map s
  let p' : GaloisPinningData F E G :=
    { p with
      base := Δ
      pinning := RootPinning.ofSplitMaximalTorus p.isConnectedReductive p.isSplitTorus
        (B.map p.inclusion) p.isMaximalTorus p.rootDatum p.isRootDatum Δ }
  let w : p.base.support ≃ p'.base.support := s.indexEquiv.subtypeEquiv (by
    intro a
    change a ∈ p.base.support ↔ s.indexEquiv a ∈ Δ.support
    simp [Δ, RootPairing.Base.support_map_eq])
  let label : p'.base.support ≃ Fin 4 := w.symm.trans q
  let J : Set p'.base.support := {a | (label a).val < 2}
  have moved (i : Fin 4) : (label.symm i).val = s.indexEquiv (q.symm i).val := rfl
  obtain ⟨m, ν, hm, hν⟩ := p'.exists_faceCocharacter J
  have hν' (a : p'.base.support) : p'.rootDatum.root' a.val ν = if a ∈ J then 0 else m := by
    change p'.rootDatum.toLinearMap (p'.rootDatum.root a.val) ν = _
    rw [p'.isRootDatum.1]
    by_cases ha : a ∈ J
    · simpa only [ite_eq_left ha] using hν a
    · simpa only [ite_eq_right ha] using hν a
  have hdom (a : p'.base.support) : 0 ≤ p'.rootDatum.root' a.val ν := by
    rw [hν']
    split_ifs <;> omega
  have hzero (a : p'.base.support) : p'.rootDatum.root' a.val ν = 0 ↔ (label a).val < 2 := by
    change _ ↔ a ∈ J
    rw [hν']
    split_ifs with ha <;> simp [ha, hm.ne']
  have starFix (σ : E ≃ₐ[F] E) (i : p'.rootIndex) (hi : p'.rootDatum.root' i ν = 0) :
      (p.starAction σ).val.indexEquiv i = i := by
    apply indexEquiv_eq_of_root'_eq_zero p'.rootDatum p'.base ν (fun a ha => hdom ⟨a, ha⟩)
      (p.starAction σ).val _ hi
    intro a ha hz
    let a' : p'.base.support := ⟨a, ha⟩
    obtain ⟨i, hi⟩ := label.symm.surjective a'
    have hi' : i.val < 2 := by
      have hh := (hzero a').mp hz
      rwa [← hi, label.apply_symm_apply] at hh
    change (p.starAction σ).val.indexEquiv a'.val = a'.val
    rw [← hi, moved]
    exact hfix (p.starAction σ).val (p.starAction σ).property i hi'
  have ambientSign (σ : E ≃ₐ[F] E) :
      (∀ i, p'.rootDatum.root' i ν = 0 →
        p'.rootDatum.root ((p'.galoisAction σ).indexEquiv i) = p'.rootDatum.root i) ∨
      (∀ i, p'.rootDatum.root' i ν = 0 →
        p'.rootDatum.root ((p'.galoisAction σ).indexEquiv i) = -p'.rootDatum.root i) := by
    rcases hs σ with h | h
    · left
      intro i hi
      change p.rootDatum.root ((p.galoisAction σ).indexEquiv i) = _
      rw [h, starFix σ i hi]
    · right
      intro i hi
      change p.rootDatum.root ((p.galoisAction σ).indexEquiv i) = _
      rw [h]
      calc
        _ = -p.rootDatum.root ((p.starAction σ).val.indexEquiv i) :=
          ((negAut p.rootDatum).root_weightMap_apply p.rootDatum p.rootDatum
            ((p.starAction σ).val.indexEquiv i)).symm
        _ = _ := by rw [starFix σ i hi]
  have preserved (σ : E ≃ₐ[F] E) (i : p'.rootIndex) (hi : p'.rootDatum.root' i ν = 0) :
      p'.rootDatum.root' ((p'.galoisAction σ).indexEquiv i) ν = 0 := by
    change p'.rootDatum.toLinearMap (p'.rootDatum.root ((p'.galoisAction σ).indexEquiv i)) ν = 0
    rcases ambientSign σ with h | h
    · rw [h i hi]
      exact hi
    · rw [h i hi, map_neg, LinearMap.neg_apply, show p'.rootDatum.toLinearMap
        (p'.rootDatum.root i) ν = 0 from hi, neg_zero]
  have stable (σ : E ≃ₐ[F] E) (i : p'.rootIndex) :
      p'.rootDatum.root' ((p'.galoisAction σ).indexEquiv i) ν = 0 ↔
        p'.rootDatum.root' i ν = 0 := by
    refine ⟨fun hi => ?_, preserved σ i⟩
    have hh := preserved σ⁻¹ ((p'.galoisAction σ).indexEquiv i) hi
    have he : p'.galoisAction σ⁻¹ * p'.galoisAction σ = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    change p'.rootDatum.root' ((p'.galoisAction σ⁻¹ * p'.galoisAction σ).indexEquiv i) ν = 0 at hh
    rwa [he] at hh
  obtain ⟨L⟩ := exists_galoisBorelFaceDerived_of_invariantCentralizer p' hsc hmax ν
    (fun σ => p'.galoisTransport_centralizer_of_stable_zeroRoots σ ν (stable σ))
  let : IsAffineHom L.derived.X.hom := L.derivedAffine
  let : LocallyOfFiniteType L.derived.X.hom := L.derivedFiniteType
  obtain ⟨R⟩ := L.nonempty_rootModel (isSplitTorus_baseChange_separableClosure L.torus_maximal.1) hdom
  let small : {i : Fin 4 // i.val < 2} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨Fin.castLE (by decide) i, i.isLt⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }
  let face : R.face.base.support ≃ Fin 2 :=
    R.simpleEquiv.trans ((label.subtypeEquiv hzero).trans small)
  have hface (a : R.face.base.support) :
      (R.face.indexEquiv a.val).val =
        s.indexEquiv (q.symm (Fin.castLE (by decide) (face a))).val := by
    change (R.simpleEquiv a).val.val = _
    rw [← moved]
    exact congrArg Subtype.val (label.symm_apply_apply (R.simpleEquiv a).val).symm
  have hcartD (a c : R.face.base.support) :
      R.rootDatum.pairing a.val c.val = CartanMatrix.A 2 (face a) (face c) := by
    rw [R.face.pairing_eq, hface a, hface c]
    exact hA _ _
  have transportRoot (σ : E ≃ₐ[F] E) (i : p'.rootIndex) :
      characterLattice.galoisRepresentation F E p'.torus σ (p'.rootDatum.root i) =
        p'.rootDatum.root ((p'.galoisAction σ).indexEquiv i) :=
    (StarActionIndependence.galoisAction_weightMap_apply p' σ _).symm.trans
      ((p'.galoisAction σ).root_weightMap_apply p'.toSplitPinning.rootDatum
        p'.toSplitPinning.rootDatum i)
  have hsign (σ : E ≃ₐ[F] E) :=
    derivedTorus_signed R σ ((ambientSign σ).imp
      (fun h i hi => (transportRoot σ i).trans (h i hi))
      (fun h i hi => (transportRoot σ i).trans (h i hi)))
  have hsplit : ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
      (_ : IsGalois F K), Module.finrank F K = 2 ∧
        IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj L.torus).toGrp := by
    rcases L.torus_maximal.1.isSplit_or_exists_quadratic_of_signed_characters hsign with h | h
    · exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, hQ, h.baseChange _⟩
    · exact h
  obtain ⟨K, _, _, _, _, hK, hTK⟩ := hsplit
  let φ : K →ₐ[F] E := IsSepClosed.lift
  let : Algebra K E := φ.toAlgebra
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := F) K
  obtain ⟨pK, _, _⟩ := exists_galoisPinning_of_splitMaximalTorus
    L.isSimplyConnected.isSemisimple.isConnectedReductive L.torusInclusion L.torus_maximal hTK
  let r := pK.toSplitPinning.baseChange (F := E)
  let i := GaloisPointComparison.towerBaseChangeIso F K E L.derived
  obtain ⟨f, hf⟩ := r.exists_rootDatumEquiv_base_of_iso R.pinning.toSplitPinning i
  let g := f.indexEquiv.subtypeEquiv hf
  let n := (pK.toSplitPinning.baseChangeSimpleEquiv (F := E)).trans g
  let number := n.trans face
  have htype (a c : pK.toSplitPinning.base.support) :
      pK.toSplitPinning.rootDatum.pairing a.val c.val = CartanMatrix.A 2 (number a) (number c) := by
    have hbase := (pK.toSplitPinning.baseChangeRootDatumEquiv (F := E)).toHom.pairing
      (i := a.val) (j := c.val)
    have hin := f.toHom.pairing (i := (pK.toSplitPinning.baseChangeSimpleEquiv (F := E) a).val)
      (j := (pK.toSplitPinning.baseChangeSimpleEquiv (F := E) c).val)
    exact hbase.symm.trans (hin.symm.trans (hcartD (n a) (n c)))
  have hDani : IsAnisotropic L.derived := by
    change splitRank L.derived = 0
    exact nonpos_iff_eq_zero.mp ((splitRank_le_of_isClosedSubgroup
      (L.derivedInclusion ≫ L.inclusion) (L.isDerived.1.comp L.isClosed)).trans hani.le)
  let : Algebra.IsQuadraticExtension F K := ⟨hK⟩
  obtain ⟨_, ⟨model⟩⟩ := hDani.exists_quadratic_typeA_hermitian_presentation
    L.isSimplyConnected pK.toSplitPinning (by decide) number htype
  exact model.not_isAnisotropic_of_totallyComplex hF (by decide) hDani

end Isotropy

end Langlands.GroupScheme
