import Langlands.Stabilization.Geometric.Descent.GlobalLocalization
import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.GroupScheme.CentralIsogeny.Uniqueness
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # The split component and ellipticity for groups with anisotropic centre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.TorusExistence

namespace Langlands.Stabilization.Geometric.Descent

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The centre has no nontrivial cocharacter defined over the base field. -/
def HasTrivialSplitCenter (G : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, IsCentral ν → ν = 0

namespace TrivialQuotient

private theorem cancel_zero {H D : GroupScheme (Spec (CommRingCat.of F))}
    {i : H ⟶ G} (hi : IsClosedSubgroup i) {f : D ⟶ H} (hf : f ≫ i = 0) : f = 0 := by
  have := hi.mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  exact congrArg (fun g => g.hom.hom) (hf.trans zero_comp.symm)

theorem splitComponent_of_trivial_central_cocharacters (hG : IsConnectedReductive G)
    (hz : HasTrivialSplitCenter G) : IsSplitComponent (trivialTorusHom G) := by
  let := hG.isAffineHom
  refine ⟨⟨⟨isSplitTorus_splitTorus PEmpty, isClosedSubgroup_trivialTorusHom G⟩, central⟩, ?_⟩
  intro A i hi f _
  have ha : 𝟙 A = 0 := by
    apply hi.1.1.hom_ext_of_cocharacters_over_field
    intro ν
    rw [Category.comp_id, comp_zero]
    have hv := cancel_zero hi.1.2 (hz _ (hi.2.comp (CommGroupScheme.groupHom ν)))
    exact congrArg Additive.ofMul hv
  refine ⟨0, hom_ext _ _, ?_⟩
  rw [zero_comp]
  exact (congrArg (fun g => CommGroupScheme.groupHom g) ha).symm

theorem trivial_central_cocharacters (hG : IsSemisimple G) : HasTrivialSplitCenter G := by
  intro ν hν
  have hm : IsSplitTorus (Gm (Spec (CommRingCat.of F))).toGrp := isSplitTorus_gm
  have := hm.smooth
  have := hm.isAffineHom
  have := hm.connectedSpace
  obtain ⟨Z, z, hz, hfin⟩ := hG.hasFiniteCenter
  have hr := hz.isRepresentedBy
  have hl := hr.liftOfLE_comp ν ((isCentral_iff_range_le_center ν).1 hν)
  let q : Z ⟶ Grp.trivial (Over (Spec (CommRingCat.of F))) := default
  have : IsFinite q.hom.hom.left := by
    have hw : q.hom.hom.left = Z.X.hom :=
      (Category.comp_id _).symm.trans (Over.w q.hom.hom)
    rw [hw]
    exact hfin
  have hab := finiteHom_cancel q (a := hr.liftOfLE ν ((isCentral_iff_range_le_center ν).1 hν))
    (b := 0) (Subsingleton.elim _ _)
  rw [← hl, hab, zero_comp]

theorem splitComponent (hG : IsSemisimple G) : IsSplitComponent (trivialTorusHom G) :=
  splitComponent_of_trivial_central_cocharacters hG.isConnectedReductive
    (trivial_central_cocharacters hG)

variable [CharZero F]

theorem isElliptic_iff (hG : IsConnectedReductive G) (hz : HasTrivialSplitCenter G)
    (x : rationalPoints G) : IsElliptic hG x ↔
      HasTrivialSplitCenter (identityComponent (fullCentralizer hG x).group) := by
  refine ⟨fun he ν hν => ?_, isElliptic_of_trivial_central_cocharacters hG x⟩
  exact cancel_zero (neutralι_closed hG x) (hz _ (he ν hν))

theorem elliptic_of_isElliptic (C : Component F) (hz : HasTrivialSplitCenter C.G)
    (s : C.points) (hs : C.Semisimple s) (he : IsElliptic C.reductive s)
    (hc : IsConnectedReductive (identityComponent (fullCentralizer C.reductive s).group)) :
    C.Elliptic s := by
  refine ⟨hs, trivialTorus F, trivialTorusHom _,
    splitComponent_of_trivial_central_cocharacters hc ((isElliptic_iff _ hz s).mp he), ?_⟩
  rw [hom_ext (trivialTorusHom _ ≫ neutralι C.reductive s) (trivialTorusHom C.G)]
  exact splitComponent_of_trivial_central_cocharacters C.reductive hz

end TrivialQuotient
end Langlands.Stabilization.Geometric.Descent
