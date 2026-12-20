import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryLevi
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryTest

/-! # Parabolic descent of individual auxiliary orbital integrals

Proof of `AuxiliaryOrbitStatement`: the ambient quotient measure downstairs is pushed from
`A\M × U × K`, the Levi and radical variables are lifted to the central extension, the
upstairs commutator on the radical is the lift of the downstairs commutator, and the
discriminant relation cancels the scalars as for source orbital integrals.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
  _root_.Topology
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

section Action

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType J.X.hom]

omit [LocallyOfFiniteType H.X.hom] in
/-- The action through lifts is jointly continuous, since the projection is an open
quotient map and twisted conjugation upstairs is jointly continuous. -/
theorem Auxiliary.Action.continuous_act₂ (A : E.Action) :
    Continuous (fun z : rationalPoints H × rationalPoints J => A.act z.1 z.2) := by
  have hp : IsOpenQuotientMap E.project := ⟨A.surjective, E.continuous_project, A.openMap⟩
  have hq : IsOpenQuotientMap
      (Prod.map E.project (id : rationalPoints J → rationalPoints J)) :=
    hp.prodMap IsOpenQuotientMap.id
  rw [← hq.continuous_comp_iff]
  have he : (fun z : rationalPoints H × rationalPoints J => A.act z.1 z.2) ∘
      Prod.map E.project id = fun z => (rationalTwist φ).conj z.1 z.2 := by
    funext z
    exact A.lifted z.1 z.2
  rw [he]
  change Continuous fun z : rationalPoints J × rationalPoints J =>
    z.1⁻¹ * z.2 * rationalPoints.map φ.hom z.1
  exact (continuous_fst.inv.mul continuous_snd).mul
    ((continuous_rationalPointMap F φ.hom.hom.hom).comp continuous_fst)

end Action

section Levi

variable {F : Type u} [Field F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  [TopologicalSpace F]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (L : AuxiliaryLevi E B)

namespace AuxiliaryLevi

/-- The Levi inclusions commute with the projections on rational points. -/
theorem project_i (n : rationalPoints N) :
    E.project (L.up.chart.i n) = L.down.chart.i (B.project n) := by
  rw [L.up.points, L.down.points]
  change (n ≫ (L.up.levi ≫ L.up.incl).hom.hom) ≫ E.π.hom.hom =
    (n ≫ B.π.hom.hom) ≫ (L.down.levi ≫ L.down.incl).hom.hom
  have h := congrArg (fun f : N ⟶ H => n ≫ f.hom.hom) L.inclusion
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

/-- Acting on the upstairs Levi chart by a downstairs Levi point is the action
inside the upstairs Levi. -/
theorem act_i (A : E.Action) (C : B.Action) (m : rationalPoints M) (y : rationalPoints N) :
    A.act (L.down.chart.i m) (L.up.chart.j y) = L.up.chart.j (C.act m y) := by
  obtain ⟨n, rfl⟩ := C.surjective m
  rw [← L.project_i, A.lifted, C.lifted, L.up.chart.conj_i]

/-- Points of the upstairs radical are determined by their projections. -/
theorem radical_ext {v w : L.up.chart.U} (h : E.project v.val = E.project w.val) : v = w := by
  have hv : E.project v.val = (L.radical.symm v).val := by
    conv_lhs => rw [← L.radical.apply_symm_apply v]
    exact L.sectionU _
  have hw : E.project w.val = (L.radical.symm w).val := by
    conv_lhs => rw [← L.radical.apply_symm_apply w]
    exact L.sectionU _
  apply L.radical.symm.injective
  apply Subtype.ext
  rw [← hv, ← hw, h]

/-- The upstairs commutator of a radical lift is the lift of the downstairs commutator. -/
theorem commutator_radical (y : rationalPoints N) (u : L.down.chart.U) :
    L.up.chart.commutator y (L.radical u) =
      L.radical (L.down.chart.commutator (B.project y) u) := by
  apply L.radical_ext
  rw [L.sectionU]
  have h1 := congrArg E.project (L.up.chart.conj_U y (L.radical u))
  rw [E.project_conj, E.project_right, L.sectionU, L.project, L.down.chart.conj_U] at h1
  exact (((rationalTwist θ).right_bijective _).injective h1).symm

/-- Acting on the upstairs Levi chart by a downstairs radical point is right
translation by the lifted commutator. -/
theorem act_radical (A : E.Action) (y : rationalPoints N) (u : L.down.chart.U) :
    A.act u.val (L.up.chart.j y) =
      (rationalTwist φ).right (L.up.chart.j y)
        (L.radical (L.down.chart.commutator (B.project y) u)).val := by
  rw [← L.sectionU u, A.lifted, L.up.chart.conj_U, L.commutator_radical]

end AuxiliaryLevi

end Levi

/-- Individual auxiliary orbital integrals compare before summing stably. -/
theorem auxiliaryOrbit : AuxiliaryOrbitStatement.{u} := by
  intro t change disc F _ _ _ _ _ H J M N _ _ _ _ _ _ _ _ _ _ θ φ σ ψ E B L S T _hχ hM h k p
    f g hg
  classical
  obtain ⟨e, he, hp⟩ := hM.common p
  obtain ⟨modulus, jac⟩ := change H M θ σ L.down
  have toral := L.toral S T t p
  have hJ := jac (B.project p.val.val) toral
  have hd := disc H M θ σ L.down (B.project p.val.val) toral
  rw [← modulus, NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg _)] at hd
  have ha : (L.down.jac (B.project p.val.val) : ℂ) ≠ 0 := by exact_mod_cast hJ.1.ne'
  have hroot : (L.down.chart.root (B.project p.val.val) : ℂ) ≠ 0 := by
    exact_mod_cast (L.down.chart.positive _).ne'
  let : SecondCountableTopology L.down.chart.U :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology L.down.chart.K :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace L.down.chart.U := L.down.chart.closed.locallyCompactSpace
  let : CompactSpace L.down.chart.K := isCompact_iff_compactSpace.mp L.down.chart.compact
  let : SecondCountableTopology (LeftQuotient (neutralPoints (T.projection p.val).i)) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient (neutralPoints (T.projection p.val).i)) :=
    leftQuotient_locallyCompactSpace _
  let : (T.measures p.val).ν.Regular := (T.measures p.val).compat.regular
  have hν := L.down.chart.quotientMeasure S.dg T.dg hM.iwasawa _ _ (T.measures p.val)
    (S.measures (L.up.ambient p)) e he hp
  have hc : Continuous L.down.chart.uk := by unfold ParabolicChart.uk; fun_prop
  set q := quotientProductMap (neutralPoints (T.projection p.val).i)
    (neutralPoints (S.projection (L.up.ambient p)).i) L.down.chart.i L.down.chart.uk
    (fun a => he a ▸ (e a).property) with hq
  have hqm : Measurable q := (continuous_quotientProductMap _ _ _ _ hc _).measurable
  set Rs := E.restriction S.χ S.action (L.up.ambient p) (S.projection (L.up.ambient p)) f
    with hRs
  set Rt := B.restriction T.χ T.action p.val (T.projection p.val) g with hRt
  have hf := h (L.up.ambient p) f
  change Integrable Rs (S.measures (L.up.ambient p)).ν at hf
  have hFm : AEStronglyMeasurable Rs (S.measures (L.up.ambient p)).ν := hf.aestronglyMeasurable
  rw [hν] at hf hFm
  have hfi : Integrable (Rs ∘ q)
      ((T.measures p.val).ν.prod (L.down.chart.du.prod L.down.chart.dk)) :=
    (integrable_map_measure hFm hqm.aemeasurable).mp hf
  have hamb : ∫ x, Rs x ∂(S.measures (L.up.ambient p)).ν =
      ∫ x, ∫ z, Rs (q (x, z)) ∂(L.down.chart.du.prod L.down.chart.dk)
        ∂(T.measures p.val).ν := by
    rw [hν, integral_map hqm.aemeasurable hFm]
    exact integral_prod (Rs ∘ q) hfi
  have hfc : Continuous f.val := f.property.1.continuous
  have hact := S.action.continuous_act₂
  have key : ∀ x, ∫ z, Rs (q (x, z)) ∂(L.down.chart.du.prod L.down.chart.dk) =
      ((L.down.jac (B.project p.val.val) : ℂ) *
        (L.down.chart.root (B.project p.val.val) : ℂ))⁻¹ * Rt x := by
    intro x
    induction x using Quotient.inductionOn with
    | h m =>
      let G : L.down.chart.U × L.down.chart.K → ℂ := fun z =>
        f.val (S.action.act z.2.val ((rationalTwist φ).right
          (L.up.chart.j (T.action.act m p.val.val)) (L.radical z.1).val))
      have hG : Continuous G :=
        hfc.comp (hact.comp ((continuous_subtype_val.comp continuous_snd).prodMk
          (L.up.chart.ambient.continuous_right.comp (continuous_const.prodMk
            (continuous_subtype_val.comp (L.radical.continuous.comp continuous_fst))))))
      have hcm : Measurable (L.down.chart.commutator
          ((rationalTwist σ).conj m (B.project p.val.val))) :=
        (((L.down.chart.adU _).symm.continuous.comp continuous_inv).mul
          continuous_id).measurable
      have h1 : ∀ z : L.down.chart.U × L.down.chart.K, Rs (q (Quotient.mk _ m, z)) =
          G (Prod.map (L.down.chart.commutator
            ((rationalTwist σ).conj m (B.project p.val.val))) id z) := by
        intro z
        change f.val (S.action.act (L.down.chart.i m * (z.1.val * z.2.val))
          (L.up.chart.j p.val.val)) = _
        rw [S.action.mul, S.action.mul, L.act_i S.action T.action, L.act_radical S.action,
          T.action.projects]
        rfl
      have h2 : ∫ z, G (Prod.map (L.down.chart.commutator
            ((rationalTwist σ).conj m (B.project p.val.val))) id z)
            ∂(L.down.chart.du.prod L.down.chart.dk) =
          ((L.down.jac (B.project p.val.val) : ℝ) : ℂ)⁻¹ *
            ∫ z, G z ∂(L.down.chart.du.prod L.down.chart.dk) := by
        rw [← integral_map (hcm.prodMap measurable_id).aemeasurable hG.aestronglyMeasurable,
          ← Measure.map_prod_map _ _ hcm measurable_id, (hJ.2 m).1, Measure.map_id,
          Measure.prod_smul_left, integral_smul_measure]
        simp [ENNReal.toReal_inv, Complex.real_smul]
      have h3 : Rt (Quotient.mk _ m) = (L.down.chart.root (B.project p.val.val) : ℂ) *
          ∫ z, G z ∂(L.down.chart.du.prod L.down.chart.dk) := by
        change g.val (T.action.act m p.val.val) = _
        rw [hg, AuxiliaryLevi.constant, T.action.projects, (hJ.2 m).2]
      simp_rw [h1]
      rw [h2, h3]
      field_simp
  change sqrtDiscriminant σ (B.project p.val.val) * ∫ x, Rt x ∂(T.measures p.val).ν =
    sqrtDiscriminant θ (E.project (L.up.chart.j p.val.val)) *
      ∫ x, Rs x ∂(S.measures (L.up.ambient p)).ν
  rw [hamb]
  simp_rw [key]
  rw [integral_const_mul, L.project, hd]
  field_simp

end Langlands.Endoscopy.SimultaneousTransfer
