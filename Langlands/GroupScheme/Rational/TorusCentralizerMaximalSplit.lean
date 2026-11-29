import Langlands.GroupScheme.Rational.TorusDerivedCentralRank
import Langlands.GroupScheme.Rational.TorusCentralizerDerivedSplit
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.Derived.RelativeMaximalTorusInverse
import Langlands.GroupScheme.CentralIsogeny.BaseChange

/-! # Maximal tori split by a field splitting the derived and central tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

section Ambient

variable {k : Type u} [Field k]
  {G M : GroupScheme (Spec (CommRingCat.of k))}
  {A T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A maximal torus of a connected reductive torus centralizer is maximal in
its ambient group. The ambient centralizer and the two torus maps are actual. -/
theorem IsMaximalTorus.comp_torusCentralizer
    {t : T.toGrp ⟶ M} (ht : IsMaximalTorus t) (hM : IsConnectedReductive M)
    (a : A.toGrp ⟶ G) (j : M ⟶ G)
    (hj : (torusCentralizer a).IsRepresentedBy j) (hjc : IsClosedSubgroup j) :
    IsMaximalTorus (t ≫ j) := by
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : Smooth M.X.hom := hM.smooth
  let c := relativeMaximalTorusCentralFactor hM.isReductive ht.1.isRelativeTorus
    t ht.2.1 ht.isFibrewiseMaximalTorus (torusCentralizerFactor a hj)
    (isCentral_torusCentralizerFactor a hj)
  have hc : c ≫ (t ≫ j) = a := by
    rw [← Category.assoc, relativeMaximalTorusCentralFactor_comp, torusCentralizerFactor_comp]
  refine ⟨ht.1, ht.2.1.comp hjc, ?_⟩
  intro U u f hU hu hf
  have hcu : (c ≫ f) ≫ u = a := by rw [Category.assoc, hf, hc]
  let uM := hj.factorHom u (range_le_torusCentralizer_of_factor a u (c ≫ f) hcu)
  have huM : uM ≫ j = u := hj.factorHom_comp _ _
  have hfac : f ≫ uM = t := hj.hom_ext (by rw [Category.assoc, huM, hf])
  exact ht.2.2 U uM f hU (IsClosedSubgroup.of_comp hjc (huM.symm ▸ hu)) hfac

end Ambient

section Split

variable (F L : Type u) [Field F] [Field L] [Algebra F L]
  {M D : GroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F L
local notation "B" => GroupScheme.baseChange b
local notation "C" => CommGroupScheme.baseChange b

private theorem isSplitTorus_baseChange_of_product_isogeny
    {Z : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : Z ⊗ U.toGrp ⟶ T.toGrp) (he : IsIsogeny e) (hT : RelativeTorus.IsTorus T.toGrp)
    (hZ : IsSplitTorus ((B).obj Z)) (hU : IsSplitTorus ((C).obj U).toGrp) :
    IsSplitTorus ((C).obj T).toGrp := by
  let Tₗ := (C).obj T
  have hsource : IsSplitTorus ((B).obj (Z ⊗ U.toGrp)) :=
    IsSplitTorus.of_iso (baseChangeTensorIso b Z U.toGrp) (hZ.tensor hU)
  let : IsAffineHom Tₗ.toGrp.X.hom := (hT.baseChange b).isAffineHom
  let : Smooth Tₗ.toGrp.X.hom := (hT.baseChange b).smooth
  exact hsource.of_surjective_hom_to_smooth ((B).map e) (he.baseChange b).2.2

/-- If a field splits a connected reductive group and a particular maximal
rational torus of its actual derived group, that torus extends to a maximal
rational torus split by the same field. -/
theorem IsDerivedSubgroup.exists_maximalTorus_extension_split
    {d : D ⟶ M} (hd : IsDerivedSubgroup d) (hM : IsConnectedReductive M)
    (hMs : HasSplitMaximalTorus ((B).obj M))
    (u : U.toGrp ⟶ D) (hu : IsMaximalTorus u) (hU : IsSplitTorus ((C).obj U).toGrp) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ M),
      IsMaximalTorus t ∧ IsSplitTorus ((C).obj T).toGrp ∧
        ∃ f : U.toGrp ⟶ T.toGrp, f ≫ t = u ≫ d := by
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : Smooth M.X.hom := hM.smooth
  have hD := (derivedSubgroupSemisimple F M D d hM hd).isConnectedReductive
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : Smooth D.X.hom := hD.smooth
  obtain ⟨Z, z, hz, hp⟩ := hd.exists_maximalCentralRelativeTorus_product hM
  have hML : IsConnectedReductive ((B).obj M) :=
    connectedReductiveFieldExtensionStatement F L M hM
  have hZs : IsSplitTorus ((B).obj Z) :=
    (hz.2.2.1.baseChange b).isTorus.isSplitTorus_of_central_closed_in_split_reductive
      hML hMs ((B).map z) (hz.1.baseChange b) (hz.2.1.baseChange b)
  obtain ⟨T, t, e, hT, ht, hTf, he, heq, _⟩ := RelativeDerivedTorus.exists_extension
    hM.isReductive hD.isReductive z hz.2.1 hz.2.2.1 d hd.1 hp
    u hu.1.isRelativeTorus hu.2.1 hu.isFibrewiseMaximalTorus
  have hmax : IsMaximalTorus t := isMaximalTorus_of_torusCentralizer_eq hT.isTorus ht
    (relativeTorusCentralizer_eq_range_of_fibrewiseMaximal hM.isReductive hT t ht hTf)
  have hTs := isSplitTorus_baseChange_of_product_isogeny F L e he hT hZs hU
  refine ⟨T, t, hmax, hTs, prodInr Z U.toGrp ≫ e, ?_⟩
  rw [Category.assoc, heq, prodInr_prodHom]

end Split

/-- Extension along the derived subgroup while retaining the prescribed
splitting field of a rational maximal torus. -/
def DerivedMaximalTorusExtensionSplitStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L]
    (M D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ M)
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (u : U.toGrp ⟶ D),
    let b := algebraBaseMap F L
    let C := CommGroupScheme.baseChange b
    IsDerivedSubgroup d → IsConnectedReductive M →
    HasSplitMaximalTorus ((GroupScheme.baseChange b).obj M) →
    IsMaximalTorus u → IsSplitTorus (C.obj U).toGrp →
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ M),
      IsMaximalTorus t ∧ IsSplitTorus (C.obj T).toGrp ∧
        ∃ f : U.toGrp ⟶ T.toGrp, f ≫ t = u ≫ d

/-- The central product construction proves the split-field extension statement. -/
theorem derivedMaximalTorusExtensionSplit : DerivedMaximalTorusExtensionSplitStatement.{u} := by
  intro F L _ _ _ M D d U u b C hd hM hMs hu hU
  exact hd.exists_maximalTorus_extension_split F L hM hMs u hu hU

end Langlands.GroupScheme
