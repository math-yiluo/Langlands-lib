import Langlands.Stabilization.Geometric.Descent.LocalizeDescendant
import Langlands.Stabilization.Geometric.Descent.StableLocalization
import Langlands.Stabilization.Geometric.Descent.SemisimpleLift
import Langlands.GroupScheme.SemisimplePointCentralizerReductive
import Langlands.GroupScheme.Torus.RationalCharacterSeparation
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

/-! # The inverse image of the neutral centralizer under base change and conjugation -/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
universe u

namespace Langlands.Stabilization.Geometric.Descent
open GroupScheme GaloisPointComparison GroupScheme.IdentityComponent

open private represents_comap_iso from
  Langlands.Stabilization.Geometric.Descent.LocalizeDescendant

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
    {G Q : GroupScheme (Spec (CommRingCat.of k))}

/-- An induced central quotient remains one over an arbitrary extension field. -/
theorem CentralQuotient.extendField {Z : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : Z.toGrp ⟶ G} {q : G ⟶ Q} (h : CentralQuotient i q) :
    CentralQuotient (Z := (CommGroupScheme.baseChange (baseMap k L)).obj Z)
      ((GroupScheme.baseChange (baseMap k L)).map i)
      ((GroupScheme.baseChange (baseMap k L)).map q) := by
  refine ⟨?_, h.closed.baseChange _, h.central.baseChange _, ?_,
    connectedReductiveFieldExtensionStatement k L G h.source,
    connectedReductiveFieldExtensionStatement k L Q h.target⟩
  · obtain ⟨E, hE, aE, hfin, hgal, hs, _⟩ := h.induced
    obtain ⟨p, hp, hpE⟩ := IsGalois.is_separable_splitting_field k E
    let : p.IsSplittingField k E := hpE
    let p' := p.map (algebraMap k L)
    let K := p'.SplittingField
    let : IsGalois L K := IsGalois.of_separable_splitting_field (p := p') hp.map
    let j : E →ₐ[k] K := Polynomial.IsSplittingField.lift E p (by
      rw [IsScalarTower.algebraMap_eq k L K, ← Polynomial.map_map]
      exact Polynomial.SplittingField.splits p')
    let : Algebra E K := j.toRingHom.toAlgebra
    let : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
    exact h.induced.baseChange_of_common_splitting (M := K) (L := E) hs
  · have hq := h.quotient.baseChange (baseMap k L)
    rw [← SubgroupFunctor.range_baseChangeHom] at hq
    exact hq

variable [CharZero k] [CharZero L]

omit [CharZero L] in
private theorem matrix_extend_iff {n : ℕ} (ρ : MatrixRepresentation Q (Fin n))
    (x : rationalPoints Q) :
    Module.End.IsSemisimple ((ρ.baseChange (baseMap k L)).rationalMatrix
      (rationalExtend k L Q x)).val.toLin' ↔
    Module.End.IsSemisimple (ρ.rationalMatrix x).val.toLin' := by
  have he : ((ρ.baseChange (baseMap k L)).rationalMatrix (rationalExtend k L Q x)).val =
      (ρ.rationalMatrix x).val.map (algebraMap k L) := by
    rw [RationalCharacterSeparation.rationalExtend_eq_geometricRationalPointHom,
      geometricRationalPointHom_apply, ρ.rationalMatrix_baseChange_geometricRationalPoint]
    rfl
  rw [he]
  exact Langlands.BaseChange.isSemisimple_toLin'_map_iff (algebraMap k L) _

set_option maxHeartbeats 700000 in
/-- Semisimplicity is preserved after extension to an arbitrary characteristic-zero field.
Use one closed embedding over the original field, then test over the algebraic closure
of the extension. -/
theorem semisimple_rationalExtend (hQ : IsConnectedReductive Q) (x : rationalPoints Q)
    (hx : SemisimplePoint.IsSemisimple x) : SemisimplePoint.IsSemisimple (rationalExtend k L Q x) := by
  let K := AlgebraicClosure L
  have := hQ.isAffineHom
  have := hQ.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k Q inferInstance inferInstance
  let Q' := baseChanged k L Q
  let x' := rationalExtend k L Q x
  let ρ' := ρ.baseChange (baseMap k L)
  have hρ' : IsClosedSubgroup ρ' := ρ.isClosedSubgroup_baseChange _ hρ
  have hQ' := connectedReductiveFieldExtensionStatement k L Q hQ
  have hQ'' := connectedReductiveFieldExtensionStatement L K Q' hQ'
  have := hQ''.isAffineHom
  have : IsAffine (baseChanged L K Q').X.left := isAffine_of_isAffineHom (baseChanged L K Q').X.hom
  have hss : SemisimplePoint.IsSemisimple (rationalExtend L K Q' x') := by
    apply semisimple_of_closed_matrix (ρ'.baseChange (baseMap L K))
      (ρ'.isClosedSubgroup_baseChange _ hρ')
    exact (matrix_extend_iff K ρ' x').mpr ((matrix_extend_iff L ρ x).mpr (hx n ρ))
  intro m σ
  exact (matrix_extend_iff K σ x').mp (hss m _)

set_option maxHeartbeats 750000 in
private theorem neutral_extend_iso {Q' : GroupScheme (Spec (CommRingCat.of L))}
    (hQ : IsConnectedReductive Q) (hQ' : IsConnectedReductive Q') (x : rationalPoints Q)
    (e : baseChanged k L Q ≅ Q') :
    SubgroupFunctor.range ((GroupScheme.baseChange (baseMap k L)).map (neutralι hQ x) ≫ e.hom) =
      SubgroupFunctor.range (neutralι hQ' (rationalPoints.map e.hom (rationalExtend k L Q x))) := by
  let C := fullCentralizer hQ x
  let y := rationalPoints.map e.hom (rationalExtend k L Q x)
  let b := baseChangeIso C.group (algebraMap k L)
  let f := centralizerIso hQ hQ' x e
  have hf : f.hom ≫ (fullCentralizer hQ' y).hom =
      (GroupScheme.baseChange (baseMap k L)).map C.hom ≫ e.hom := centralizerIso_fac hQ hQ' x e
  have hb : b.hom ≫ identityComponentι _ =
      (GroupScheme.baseChange (baseMap k L)).map (identityComponentι C.group) :=
    baseChangeIso_hom_identityComponentι C.group (algebraMap k L)
  have he : (b ≪≫ mapIso f).hom ≫ neutralι hQ' y =
      (GroupScheme.baseChange (baseMap k L)).map (neutralι hQ x) ≫ e.hom := by
    rw [Iso.trans_hom, Category.assoc, neutralι, mapIso_hom_identityComponentι_assoc,
      ← Category.assoc, hb, hf, neutralι, Functor.map_comp, Category.assoc]
  rw [← he, SubgroupFunctor.range_iso_comp]

set_option maxHeartbeats 850000 in
/-- Base-changing and then conjugating a descendant transports its all-test image to
the descendant of the conjugate. -/
theorem descendant_extend_conj (hQ : IsConnectedReductive Q)
    (hQ' : IsConnectedReductive (baseChanged k L Q)) (x : rationalPoints Q)
    (q : G ⟶ Q) (a : rationalPoints (baseChanged k L G)) :
    let q' := (GroupScheme.baseChange (baseMap k L)).map q
    let b := rationalPoints.map q' a
    SubgroupFunctor.range ((GroupScheme.baseChange (baseMap k L)).map (descendantι hQ x q) ≫
      ((baseChanged k L G).innerIso a).hom) =
      SubgroupFunctor.range (descendantι hQ' (b * rationalExtend k L Q x * b⁻¹) q') := by
  intro q' b
  let e := (baseChanged k L G).innerIso a
  let f := (baseChanged k L Q).innerIso b
  have he : e.hom ≫ q' = q' ≫ f.hom := innerIso_hom_comp q' a
  have hj : ((SubgroupFunctor.range (neutralι hQ x)).comap q).IsRepresentedBy
      (descendantι hQ x q) := ⟨(descendantι_closed _ _ _).mono_overHom, range_descendantι _ _ _⟩
  have hb := hj.baseChange (baseMap k L)
  rw [SubgroupFunctor.comap_baseChange, ← SubgroupFunctor.range_baseChangeHom] at hb
  have hh := (represents_comap_iso e f he hb).2
  have hconj : rationalPoints.map f.hom (rationalExtend k L Q x) = b * rationalExtend k L Q x * b⁻¹ := by
    unfold f
    rw [rationalPoints_map_innerIso]
    rfl
  rw [neutral_extend_iso L hQ hQ' x f, hconj] at hh
  rw [range_descendantι]
  exact hh

end Langlands.Stabilization.Geometric.Descent
