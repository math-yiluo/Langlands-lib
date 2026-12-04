import Langlands.Geometry.Building.TameDescent.FiniteGroupDescentAuxiliary
import Langlands.Geometry.Building.TameDescent.FiniteFixedSmooth
import Langlands.Geometry.Building.TameDescent.FiniteFixedMorphism
import Langlands.Geometry.Building.TameDescent.SmoothUnipotentTorusLift
import Langlands.GroupScheme.Torus.HenselianSplitRank
import Langlands.GroupScheme.IntegralModelReduction

/-! # Split rank of fixed groups under a smooth residue map with unipotent kernel -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

variable {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]

local notation "κ" => IsLocalRing.ResidueField R
local notation "bκ" => IntegralModel.residueBaseMap R
local notation "bK" => Spec.algebraMap R K

variable [IsAlgClosed (IsLocalRing.ResidueField R)]
variable {H C G : GroupScheme (Spec (CommRingCat.of K))}
variable [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
variable {Θ : Type u} [Group Θ] [Finite Θ] {θ : Θ →* Aut H}

/-- Over a Noetherian Henselian local domain with algebraically closed
residue field, let a finite group of invertible order act compatibly on a
smooth affine integral model and on its generic group, and let `q` be a
smooth equivariant homomorphism with unipotent kernel from the special
fibre to a smooth affine residue group. Then the split rank of a fixed
representative of the residue group is at most that of the connected
reductive open subgroup of the generic fixed group. -/
def FixedResidueSplitRankStatement [IsNoetherianRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] [Finite Θ] : Prop :=
  ∀ (c : C ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (j : G ⟶ C), IsOpenImmersion j.hom.hom.left → IsConnectedReductive G →
      IsUnit (Nat.card Θ : R) →
      ∀ (M : IntegralModel R K H), M.IsSmooth →
        ∀ (θM : Θ →* Aut M.group),
          (∀ t, (GroupScheme.baseChange bK).map (θM t).asIso.hom ≫ M.genericIso.hom =
            M.genericIso.hom ≫ (θ t).asIso.hom) →
          ∀ (Q : GroupScheme (Spec (CommRingCat.of κ))) [IsAffineHom Q.X.hom] [Smooth Q.X.hom]
            (θQ : Θ →* Aut Q) (q : M.specialFibre ⟶ Q),
            Smooth q.hom.hom.left → IsUnipotent (kernel q) →
            (∀ t, (GroupScheme.baseChange bκ).map (θM t).asIso.hom ≫ q =
              q ≫ (θQ t).asIso.hom) →
            ∀ (D : GroupScheme (Spec (CommRingCat.of κ))) (d : D ⟶ Q),
              IsFixedPointRepresentation θQ d → splitRank D ≤ splitRank G

set_option maxHeartbeats 2400000 in
/-- Lift split tori first through the smooth map of fixed special fibres,
then compare residue and generic ranks in the smooth integral fixed group. -/
theorem fixedResidueSplitRank :
    FixedResidueSplitRankStatement (R := R) (H := H) (C := C) (G := G) (θ := θ) := by
  intro c hc j hj hG hn M hM θM hθM Q _ _ θQ q hq hqK hθQ D d hd
  let : Fintype Θ := Fintype.ofFinite Θ
  let : Smooth M.group.X.hom := hM
  obtain ⟨E, e, he, hec, hes⟩ := finiteFixedSubgroupSmooth (CommRingCat.of R) M.group Θ hn θM
  let : Smooth E.X.hom := hes
  let : IsClosedImmersion e.hom.hom.left := hec
  let : IsAffineHom E.X.hom := by rw [← Over.w e.hom.hom]; infer_instance
  let S := GroupScheme.baseChange bκ
  let J := GroupScheme.baseChange bK
  let eκ := S.map e
  let θS := (S.mapAut M.group).comp θM
  have heκ : IsFixedPointRepresentation θS eκ := he.baseChange _
  have heκc : IsClosedSubgroup eκ := hec.baseChange _
  have hdc : IsClosedSubgroup d := hd.isClosedSubgroup
  let : IsClosedImmersion d.hom.hom.left := hdc
  let : IsAffineHom D.X.hom := by rw [← Over.w d.hom.hom]; infer_instance
  let : IsAffineHom M.specialFibre.X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd M.group.X.hom bκ))
  let : Smooth M.specialFibre.X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd M.group.X.hom bκ))
  have hnκ : IsUnit (Fintype.card Θ : κ) := by
    simpa only [map_natCast, Nat.card_eq_fintype_card] using hn.map (IsLocalRing.residue R)
  let : Smooth D.X.hom := smooth_of_isFixedPointRepresentation θQ hnκ d hd hdc
  let : Smooth (S.obj E).X.hom := inferInstanceAs (Smooth (Limits.pullback.snd E.X.hom bκ))
  obtain ⟨p, hp, hps⟩ := smoothFiniteFixedMorphism κ M.specialFibre Q Θ hnκ θS θQ
    (S.obj E) D eκ d heκ hd heκc hdc q hq hθQ
  let : IsAffineHom (kernel q).X.hom := isAffineHom_kernel_of_closed q
  let : LocallyOfFiniteType (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  let n := SubgroupFunctor.KernelCell.kernelHom p q eκ d hp.symm
  have hnclosed : IsClosedSubgroup n :=
    SubgroupFunctor.KernelCell.isClosedSubgroup_kernelHom p q eκ d hp.symm heκc
  have hpK := unipotentClosedSubgroup κ (kernel q) (kernel p) n hnclosed hqK
  have hResidue : splitRank D ≤ splitRank (S.obj E) := by
    refine iSup_le fun I => iSup_le fun hI => iSup_le fun a => iSup_le fun ha => ?_
    let : Finite I := hI
    obtain ⟨f, hf, _⟩ := smoothUnipotentTorusLift κ (S.obj E) D p hps hpK
      (splitTorus.commGroupScheme (Spec (CommRingCat.of κ)) I) a
      ⟨isSplitTorus_splitTorus I, ha⟩
    exact card_le_splitRank I f hf
  have hChange : splitRank (S.obj E) ≤ splitRank (J.obj E) := by
    simpa only [S, J, IntegralModel.residueBaseMap, Spec.algebraMap,
      IsLocalRing.ResidueField.algebraMap_eq] using splitRank_residue_le
        (K := K) (IsLocalRing.residue_surjective (R := R)) E
  have heFixed (t : Θ) : J.map e ≫ J.map (θM t).asIso.hom = J.map e := by
    have h : e ≫ (θM t).asIso.hom = e := by
      apply Grp.hom_ext
      rw [Grp.comp_hom_hom]
      exact (he.2 _ _).mp ⟨𝟙 _, Category.id_comp _⟩ t
    rw [← CategoryTheory.Functor.map_comp, h]
  have hGeneric : splitRank (J.obj E) ≤ splitRank G := by
    refine iSup_le fun I => iSup_le fun hI => iSup_le fun a => iSup_le fun ha => ?_
    let : Finite I := hI
    let aH := a ≫ J.map e ≫ M.genericIso.hom
    have hac : IsClosedSubgroup aH := ha.comp ((hec.baseChange bK).comp_iso M.genericIso)
    have hfix (t : Θ) : aH ≫ (θ t).asIso.hom = aH := by
      have h : (J.map e ≫ M.genericIso.hom) ≫ (θ t).asIso.hom =
          J.map e ≫ M.genericIso.hom := by
        rw [Category.assoc, ← hθM t, ← Category.assoc, heFixed t]
      change (a ≫ J.map e ≫ M.genericIso.hom) ≫ _ = _
      rw [Category.assoc, h]
    obtain ⟨f, hf, _⟩ := hc.exists_splitSubtorus_factor_open hj hG
      (S := splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I)
      ⟨isSplitTorus_splitTorus I, hac⟩ hfix
    exact card_le_splitRank I f hf.2
  exact hResidue.trans (hChange.trans hGeneric)

end Langlands.Geometry.Building
