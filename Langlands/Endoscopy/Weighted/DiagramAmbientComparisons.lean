import Langlands.Endoscopy.Weighted.DiagramGeometricAlignment
import Langlands.Endoscopy.Weighted.DiagramStandardLeviProof
import Langlands.Endoscopy.Weighted.HenselianFixedCosetTorus
import Langlands.GroupScheme.Rational.CocharacterCentralizers
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Geometric centralizer comparisons in the ambient group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates

universe v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F]

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

namespace DiagramAmbientComparisons

theorem torus_ext {S : Scheme} {T : CommGroupScheme S} {G : GroupScheme S}
    (hT : IsSplitTorus T.toGrp) {f g : T.toGrp ⟶ G}
    (h : ∀ y : cocharacterLattice T, CommGroupScheme.groupHom y ≫ f =
      CommGroupScheme.groupHom y ≫ g) : f = g := by
  obtain ⟨I, _, π, s, hsum⟩ := hT.exists_sum_comp_eq_id
  apply GroupScheme.hom_ext_points
  intro V t
  have ht : t = ∏ j, t ≫ (CommGroupScheme.groupHom (π j ≫ s j)).hom.hom := by
    rw [← comp_groupHom_sum, hsum]
    exact (Category.comp_id t).symm
  rw [ht]
  refine Finset.prod_induction _ (fun x : V ⟶ T.X => x ≫ f.hom.hom = x ≫ g.hom.hom)
    (fun x y hx hy => ?_) ?_ (fun j _ => ?_)
  · rw [MonObj.mul_comp, MonObj.mul_comp, hx, hy]
  · rw [MonObj.one_comp, MonObj.one_comp]
  · have hj := congrArg (fun a => (t ≫ (CommGroupScheme.groupHom (π j)).hom.hom) ≫
      a.hom.hom) (h (s j))
    simpa only [Grp.comp_hom_hom, ← Category.assoc, ← comp_groupHom_comp] using hj

variable {M G N : GroupScheme (Spec (CommRingCat.of F))}

/-- Galois conjugates of the embedding differ by an inner automorphism
of its domain. -/
def Inner (j : (𝔹).obj M ⟶ (𝔹).obj G) : Prop :=
  ∀ σ : Ω ≃ₐ[F] Ω, ∃ z : rationalPoints ((𝔹).obj M),
    Descent.pullHom (galoisBaseMap F Ω σ) (galoisBaseMap_over F Ω σ)
      (galoisBaseMap_over F Ω σ) j = (((𝔹).obj M).innerIso z).hom ≫ j

theorem inner_comparison {j : (𝔹).obj M ⟶ (𝔹).obj G}
    {R : SubgroupFunctor ((𝔹).obj G)} (hj : R.IsRepresentedBy j) (hd : Inner j)
    (i : N ⟶ G) (e : (𝔹).obj N ≅ (𝔹).obj M) (he : e.hom ≫ j = (𝔹).map i) :
    DiagramInnerComparison e := by
  intro σ
  obtain ⟨z, hz⟩ := hd σ
  let b := galoisBaseMap F Ω σ
  have hb := galoisBaseMap_over F Ω σ
  have hh := Descent.pullHom_comp b hb hb hb e.hom j
  rw [he, Descent.pullHom_map, hz, ← Category.assoc] at hh
  have heq := hj.hom_ext (he.trans hh)
  refine ⟨z⁻¹ ≫ e.inv.hom.hom, Iso.ext ?_⟩
  rw [Descent.pullIso_hom, Iso.trans_hom, GroupScheme.innerIso_hom_comp,
    Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id,
    innerIso_inv_hom]
  exact (Iso.eq_comp_inv _).mpr heq.symm

variable {g n : DiagramPinned F (SeparableClosure F)} {ν : g.datum.Y}

theorem geometric (N : DiagramStandardFace g n ν) :
    (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫
      g.pin.toSplitPinning.inclusion)).IsRepresentedBy ((𝔹).map N.incl) := by
  have h := Dynamic.isRepresentedBy_centralizer_baseChange
    (algebraBaseMap F Ω) _ N.centralizer
  rw [Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic,
    N.lift] at h
  exact h

theorem torus (N : DiagramStandardFace g n ν)
    (d : n.pin.toSplitPinning.torus ≅ g.pin.toSplitPinning.torus)
    (hd : ∀ y : n.datum.Y, y ≫ d.hom = N.push y) :
    n.pin.toSplitPinning.inclusion ≫ (𝔹).map N.incl =
      CommGroupScheme.groupHom d.hom ≫ g.pin.toSplitPinning.inclusion := by
  apply torus_ext (T := n.pin.toSplitPinning.torus) n.pin.isSplitTorus
  intro y
  rw [← Category.assoc (CommGroupScheme.groupHom y) (CommGroupScheme.groupHom d.hom)]
  change _ = CommGroupScheme.groupHom (y ≫ d.hom) ≫ _
  rw [hd]
  exact N.torus y

end DiagramAmbientComparisons

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {m a h b g n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}
  {ν : g.datum.Y}

/-- The source comparison and the embedding of the connected twisted
centralizer as a cocharacter centralizer in the ambient barred group. -/
structure DiagramAmbientComparisons (Q : DiagramUnramified O ε)
    (L : DiagramLieData m a h b g) (C : DiagramReferenceCoordinates D L.D m.datum)
    (ν : g.datum.Y) where
  charts : DiagramUnramifiedCharts Q L C
  left : (𝔹).obj m.group ≅ (𝔹).obj Q.pair.E
  innerLeft : DiagramInnerComparison left
  source : m.pin.toSplitPinning.inclusion ≫ left.hom = charts.source
  j : (𝔹).obj Q.point.twist.D ⟶ (𝔹).obj g.group
  centralizer : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫
    g.pin.toSplitPinning.inclusion)).IsRepresentedBy j
  inner : DiagramAmbientComparisons.Inner j
  target : charts.target ≫ j = g.pin.toSplitPinning.inclusion

namespace DiagramAmbientComparisons

theorem comparisons (A : DiagramAmbientComparisons Q L C ν) (n : DiagramPinned F Ω)
    (N : DiagramStandardFace g n ν) :
    Nonempty (DiagramCentralizerComparisons Q L C n N.push) := by
  obtain ⟨d, hd⟩ := DiagramGeometricAlignment.torus n g N.push
  let e := (geometric N).isoOfIsRepresentedBy A.centralizer
  have he : e.hom ≫ A.j = (𝔹).map N.incl :=
    (geometric N).isoOfIsRepresentedBy_hom_comp A.centralizer
  refine ⟨⟨A.left, e, A.innerLeft, inner_comparison A.centralizer A.inner N.incl e he,
    A.charts.first, d ≪≫ A.charts.second, A.source, ?_, A.charts.first_eq, ?_⟩⟩
  · apply A.centralizer.hom_ext
    change (_ ≫ e.hom) ≫ A.j =
      ((CommGroupScheme.groupHom d.hom ≫ CommGroupScheme.groupHom A.charts.second.hom) ≫
        (𝔹).map Q.torus.a) ≫ A.j
    rw [Category.assoc, he, torus N d hd, Category.assoc, Category.assoc]
    rw [← A.target]
    rfl
  · intro y
    rw [Iso.trans_hom, ← Category.assoc, hd, A.charts.second_eq]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem inner_of_comparison {N G M : GroupScheme (Spec (CommRingCat.of F))}
    (i : N ⟶ G) (e : (𝔹).obj N ≅ (𝔹).obj M)
    (he : DiagramInnerComparison e) : Inner (e.inv ≫ (𝔹).map i) := by
  intro σ
  obtain ⟨z, hz⟩ := he σ
  let b := galoisBaseMap F Ω σ
  have hb := galoisBaseMap_over F Ω σ
  refine ⟨z⁻¹ ≫ e.hom.hom.hom, ?_⟩
  rw [Descent.pullHom_comp b hb hb hb, Descent.pullHom_map]
  have hh : Descent.pullHom b hb hb e.inv = e.inv ≫ (((𝔹).obj N).innerIso z).inv := by
    rw [← Iso.trans_inv, ← hz, ← cancel_epi (Descent.pullIso b hb hb e).hom,
      Iso.hom_inv_id, Descent.pullIso_hom, ← Descent.pullHom_comp b hb hb hb,
      e.hom_inv_id, ← (𝔹).map_id N, Descent.pullHom_map]
  rw [hh, ← Category.assoc, ← innerIso_inv_hom, innerIso_hom_comp, Category.assoc z⁻¹,
    ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- A comparison at one realization of the face suffices to supply
the embedding and the ambient torus coordinates. -/
theorem of_comparisons (N : DiagramStandardFace g n ν)
    (A : DiagramCentralizerComparisons Q L C n N.push) :
    Nonempty (DiagramAmbientComparisons Q L C ν) := by
  obtain ⟨d, hd⟩ := DiagramGeometricAlignment.torus n g N.push
  have hd' (y : g.datum.Y) : y ≫ d.inv = N.push.symm y := by
    apply N.push.injective
    rw [← hd, Category.assoc, d.inv_hom_id, LinearEquiv.apply_symm_apply]
    exact Category.comp_id (show cocharacterLattice g.pin.toSplitPinning.torus from y)
  let Y : DiagramUnramifiedCharts Q L C := {
    first := A.first
    second := d.symm ≪≫ A.second
    first_eq := A.first_eq
    second_eq := fun y => by
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, A.second_eq, hd',
        LinearEquiv.apply_symm_apply] }
  refine ⟨⟨Y, A.left, A.innerLeft, A.source, A.right.inv ≫ (𝔹).map N.incl,
    SubgroupFunctor.IsRepresentedBy.iso_hom_comp A.right.symm (geometric N),
    inner_of_comparison N.incl A.right A.innerRight, ?_⟩⟩
  change ((CommGroupScheme.groupHom d.inv ≫ CommGroupScheme.groupHom A.second.hom) ≫
    (𝔹).map Q.torus.a) ≫ _ = _
  rw [Category.assoc (CommGroupScheme.groupHom d.inv), ← A.target,
    Category.assoc, Category.assoc, A.right.hom_inv_id_assoc,
    torus N d hd, ← Category.assoc]
  change CommGroupScheme.groupHom (d.inv ≫ d.hom) ≫ _ = _
  rw [d.inv_hom_id]
  exact Category.id_comp _

theorem iff (N : DiagramStandardFace g n ν) :
    Nonempty (DiagramAmbientComparisons Q L C ν) ↔
      Nonempty (DiagramCentralizerComparisons Q L C n N.push) :=
  ⟨fun ⟨A⟩ => A.comparisons n N, fun ⟨A⟩ => of_comparisons N A⟩

end DiagramAmbientComparisons

end Langlands.Endoscopy.Weighted
