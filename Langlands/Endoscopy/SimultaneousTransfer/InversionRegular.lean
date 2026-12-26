import Langlands.Endoscopy.SimultaneousTransfer.InversionTwist
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.MuFiniteEtaleProof
import Langlands.GroupScheme.SmoothConnectedZeroDimensional
import Langlands.GroupScheme.Torus.HeightExistence
import Langlands.GroupScheme.Torus.SplitSolvableProof

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion
open Langlands.GroupScheme
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000

variable {F : Type} [Field F]

private theorem maximal {G H : GroupScheme (Spec (CommRingCat.of F))}
    (i : H ⟶ G) (f : G ⟶ H) (hi : IsClosedSubgroup i) (e : f ≫ i = 𝟙 G) : IsIso f := by
  have := hi.mono_overHom
  refine ⟨i, e, ?_⟩
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  change ((i ≫ f) ≫ i).hom.hom = ((𝟙 H) ≫ i).hom.hom
  rw [Category.assoc, e, Category.comp_id, Category.id_comp]

private theorem splitPair (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (h : IsSplitTorus T.toGrp) : IsBorelPair (𝟙 T.toGrp) (𝟙 T.toGrp) := by
  have hc : IsClosedSubgroup (𝟙 T.toGrp) := by
    change IsClosedImmersion (𝟙 T.X.left)
    infer_instance
  exact ⟨⟨hc, h.smooth, h.connectedSpace, h.isSolvableGroupScheme,
      fun _ i f hi _ _ _ e => maximal i f hi e⟩,
    ⟨h.isTorus, hc, fun _ i f _ hi e => maximal i f hi e⟩, 𝟙 _, Category.id_comp _⟩

theorem semisimple (p : rationalPoints (torus F)) : TwistedSemisimple (twist F) p := by
  let b := toAlgebraicClosure F
  let T := (CommGroupScheme.baseChange b).obj (Gm (Spec (CommRingCat.of F)))
  let a := (GroupScheme.baseChange b).mapIso (adjointAt (twist F) p)
  refine ⟨T.toGrp, T, 𝟙 T.toGrp, 𝟙 T.toGrp, splitPair T (isSplitTorus_gm.baseChange b), a, a, ?_, ?_⟩
  all_goals exact (Category.id_comp a.hom).trans (Category.comp_id a.hom).symm

/-- The full centralizer model, including the disconnected component. -/
abbrev signs (F : Type) [Field F] := (mu (Spec (CommRingCat.of F)) 2).toGrp

def signsInclusion (F : Type) [Field F] : signs F ⟶ torus F := torsionι (torus F) 2

theorem represents (p : rationalPoints (torus F)) :
    (endomorphismFixedSubgroup (adjointAt (twist F) p).hom).IsRepresentedBy (signsInclusion F) := by
  rw [adjoint_eq]
  have hm : Mono (signsInclusion F).hom.hom := by
    unfold signsInclusion
    infer_instance
  refine ⟨hm, SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_⟩
  rw [SubgroupFunctor.mem_range, mem_endomorphismFixedSubgroup]
  change (∃ y : T ⟶ (signs F).X, y ≫ (signsInclusion F).hom.hom = x) ↔
    x ≫ (inverseMap F).hom.hom = x
  rw [comp_inverseMap, inv_eq_iff_mul_eq_one]
  have hv := existsUnique_torsion_lift_iff (torus F) ((2 : ℕ) : ℤ) T x
  rw [zpow_natCast, sq] at hv
  refine ⟨fun ⟨y, hy⟩ => hv.mp ⟨y, hy, ?_⟩, fun hx => (hv.mpr hx).exists⟩
  exact fun z hz => (cancel_mono (signsInclusion F).hom.hom).mp (hz.trans hy.symm)

variable [CharZero F]

private theorem signs_geometry (F : Type) [Field F] [CharZero F] :
    IsFinite (signs F).X.hom ∧ Etale (signs F).X.hom := by
  apply muFiniteEtale _ 2 (by decide)
  have h : IsUnit ((2 : ℕ) : F) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_natCast] using h.map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom

scoped instance signs_etale : Etale (signs F).X.hom := (signs_geometry F).2
scoped instance signs_affine : IsAffineHom (signs F).X.hom := by
  have := (signs_geometry F).1
  infer_instance

private theorem component_etale : Etale (identityComponent (signs F)).X.hom := by
  rw [← Over.w (identityComponentι (signs F)).hom.hom]
  infer_instance

theorem component_trivial {T : Over (Spec (CommRingCat.of F))}
    (x : T ⟶ (identityComponent (signs F)).X) : x = 1 := by
  let G := identityComponent (signs F)
  have : Etale G.X.hom := component_etale
  have : IsIso G.X.hom := Langlands.AlgebraicGeometry.isIso_of_connected_etale_section
    G.X.hom η[G.X].left η[G.X].w
  apply Over.OverMorphism.ext
  apply (cancel_mono G.X.hom).mp
  exact (Over.w x).trans (Over.w (1 : T ⟶ G.X)).symm

theorem component_torus (F : Type) [Field F] [CharZero F] :
    IsTorus (identityComponent (signs F)) := by
  let G := identityComponent (signs F)
  let H := Grp.trivial (Over (Spec (CommRingCat.of F)))
  have eG : (𝟙 G) = 0 := Grp.hom_ext _ _ (component_trivial (𝟙 G.X))
  have eH : (𝟙 H) = 0 := Grp.hom_ext _ _ (CartesianMonoidalCategory.toUnit_unique _ _)
  let e : G ≅ H := ⟨0, 0, by rw [Limits.zero_comp, eG], by rw [Limits.zero_comp, eH]⟩
  exact (IsSplitTorus.of_iso e (isSplitTorus_trivial _)).isTorus

theorem neutral_eq_bot (F : Type) [Field F] [CharZero F] :
    neutralPoints (signsInclusion F) = ⊥ := by
  apply bot_unique
  rintro _ ⟨x, rfl⟩
  rw [component_trivial x, map_one]
  exact Subgroup.one_mem _

/-- A strongly regular model at every rational point of the inversion twist. -/
def regularModel (p : rationalPoints (torus F)) : RegularModel (twist F) p where
  semisimple := semisimple p
  Z := signs F
  i := signsInclusion F
  represents := represents p
  commutative := inferInstance
  torus := component_torus F

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
