import Langlands.GroupScheme.RationalPointOrbit
import Langlands.GroupScheme.SmoothFieldComponent

/-! # The connected closed stabilizer of a rational translation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GroupTranslationChart

open Langlands.AlgebraicGeometry
open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [IsAlgClosed k]

local notation "K₀" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

private theorem exists_factor_in_open (H : GroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType H.X.hom] [IrreducibleSpace H.X.left]
    (V : H.X.left.Opens) (he : (1 : K₀ ⟶ H.X).left (IsLocalRing.closedPoint k) ∈ V)
    (g : K₀ ⟶ H.X) :
    ∃ (u v : K₀ ⟶ H.X), u.left (IsLocalRing.closedPoint k) ∈ V ∧
      v.left (IsLocalRing.closedPoint k) ∈ V ∧ u * v = g := by
  let σ := ι[H.X] ≫ (GrpObj.mulRight g).hom
  have hunit : toUnit K₀ = 𝟙 K₀ := toUnit_unit
  have hσ (u : K₀ ⟶ H.X) : u ≫ σ = u⁻¹ * g := by
    change (u ≫ ι[H.X] ≫ ((𝟙 H.X) * (toUnit H.X ≫ g))) = _
    simp only [← Hom.inv_def, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc,
      hunit, Category.id_comp]
  let W := σ.left ⁻¹ᵁ V
  have hW : (W : Set H.X.left).Nonempty := by
    refine ⟨g.left (IsLocalRing.closedPoint k), ?_⟩
    change (g ≫ σ).left (IsLocalRing.closedPoint k) ∈ V
    rwa [hσ, inv_mul_cancel]
  have hV : Dense (V : Set H.X.left) := V.isOpen.dense ⟨_, he⟩
  have hVW : ((V : Set H.X.left) ∩ (W : Set H.X.left)).Nonempty :=
    (hV.inter_open_nonempty _ W.isOpen hW).mono (Set.inter_comm _ _).le
  have : JacobsonSpace H.X.left := LocallyOfFiniteType.jacobsonSpace H.X.hom
  obtain ⟨p, hp, hpc⟩ := nonempty_inter_closedPoints hVW
    (V.isOpen.inter W.isOpen).isLocallyClosed
  let u := closedPointOver H.X p hpc
  have hu : u.left (IsLocalRing.closedPoint k) = p := closedPointOver_apply _ _ _
  refine ⟨u, u ≫ σ, hu.symm ▸ hp.1, ?_, ?_⟩
  · change σ.left (u.left (IsLocalRing.closedPoint k)) ∈ V
    rw [hu]
    exact hp.2
  · rw [hσ, mul_inv_cancel_left]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [X.left.IsSeparated]
  (B : GroupTranslationChart G X)

/-- For a model locally of finite type, a strict generalization of the
unit in the orbit fiber produces a nontrivial smooth connected closed
subgroup whose entire product with the point lies in the translation
domain and fixes the point. -/
def SmoothFixedStabilizerStatement [LocallyOfFiniteType X.hom] : Prop :=
  have := ‹IsAlgClosed k›;
  ∀ (x : K₀ ⟶ X) (e : K₀ ⟶ B.pointOrbitDomain x),
    e ≫ B.pointOrbitInclusion x = 1 →
    e ≫ B.pointOrbitMap x = x →
    (∃ y : (B.pointOrbitDomain x).left,
      y ≠ e.left (IsLocalRing.closedPoint k) ∧
      y ⤳ e.left (IsLocalRing.closedPoint k) ∧
      (B.pointOrbitMap x).left y = x.left (IsLocalRing.closedPoint k)) →
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (i : H ⟶ G)
      (b : H.X ⟶ B.domainOver B),
      IsClosedSubgroup i ∧ Smooth H.X.hom ∧ ConnectedSpace H.X.left ∧ Nontrivial H.X.left ∧
      b ≫ B.domainInclusion B = lift i.hom.hom (toUnit H.X ≫ x) ∧
      b ≫ B.actionHom B = toUnit H.X ≫ x

set_option maxHeartbeats 5000000 in
theorem exists_smoothFixedStabilizer [LocallyOfFiniteType X.hom] :
    SmoothFixedStabilizerStatement B := by
  intro x e he hex hy
  have : QuasiCompact G.X.hom := quasiCompact_of_smooth_connected G
  let U := B.pointOrbitDomain x
  let j := B.pointOrbitInclusion x
  let m := B.pointOrbitMap x
  let c := IsLocalRing.closedPoint k
  have hefix : B.FixesAt x 1 := (fixesAt_iff_pointOrbit B x 1).mpr ⟨e, he, hex⟩
  let M := B.pointStabilizerMonoid x hefix
  obtain ⟨L, l, hl, hLs, hrange⟩ := exists_rationalMonoidClosure (k := k) G M
  have : IsClosedImmersion l.hom.hom.left := hl
  let : Smooth L.X.hom := hLs
  let H := SmoothFieldComponent.group L
  let inc := SmoothFieldComponent.inclusion L
  let i : H ⟶ G := inc ≫ l
  have hclosed : IsClosedSubgroup i :=
    inferInstanceAs (IsClosedImmersion (inc.hom.hom.left ≫ l.hom.hom.left))
  have : Smooth H.X.hom := inferInstanceAs (Smooth (SmoothFieldComponent.group L).X.hom)
  have : ConnectedSpace H.X.left := inferInstanceAs (ConnectedSpace (SmoothFieldComponent.group L).X.left)
  have : GeometricallyConnected H.X.hom := group_geometricallyConnected H
  have : IsIntegral H.X.left := isIntegral_of_smooth_geometricallyConnected H.X.hom
  let S := rationalPointImage G (M : Set _)
  have hpre : j.left ⁻¹' closure S = m.left ⁻¹' {x.left c} :=
    stabilizerClosure_preimage B x hefix
  let eL : K₀ ⟶ L.X := 1
  let eH : K₀ ⟶ H.X := 1
  have hel : eL ≫ l.hom.hom = e ≫ j := (MonObj.one_comp _).trans he.symm
  have heinc : eH ≫ inc.hom.hom = eL := MonObj.one_comp _
  have hnon : Nontrivial H.X.left := by
    obtain ⟨y, hyne, hys, hym⟩ := hy
    have hycl : j.left y ∈ closure S := by
      change y ∈ j.left ⁻¹' closure S
      rw [hpre]
      exact hym
    obtain ⟨q, hq⟩ : j.left y ∈ Set.range l.hom.hom.left := hrange.symm ▸ hycl
    have heq : l.hom.hom.left (eL.left c) = j.left (e.left c) :=
      congrArg (fun f : K₀ ⟶ G.X ↦ f.left c) hel
    have hqspec : q ⤳ eL.left c := by
      apply l.hom.hom.left.isClosedEmbedding.isInducing.specializes_iff.mp
      rw [hq, heq]
      exact hys.map j.left.continuous
    have hre : eL.left c ∈ Set.range inc.hom.hom.left :=
      ⟨eH.left c, congrArg (fun f : K₀ ⟶ L.X ↦ f.left c) heinc⟩
    have hrq : q ∈ Set.range inc.hom.hom.left :=
      hqspec.mem_open inc.hom.hom.left.isOpenEmbedding.isOpen_range hre
    obtain ⟨v, hv⟩ := hrq
    refine ⟨v, eH.left c, fun h ↦ hyne (j.left.isOpenEmbedding.injective ?_)⟩
    have hvq : q = eL.left c := hv.symm.trans
      ((congrArg inc.hom.hom.left h).trans (congrArg (fun f : K₀ ⟶ L.X ↦ f.left c) heinc))
    rw [← hq, hvq, heq]
  let V : H.X.left.Opens := i.hom.hom.left ⁻¹ᵁ j.left.opensRange
  have heV : eH.left c ∈ V := by
    change (eH ≫ i.hom.hom).left c ∈ Set.range j.left
    rw [show eH ≫ i.hom.hom = e ≫ j from (MonObj.one_comp _).trans he.symm]
    exact ⟨e.left c, rfl⟩
  have hFixV (g : K₀ ⟶ H.X) (hg : g.left c ∈ V) : B.FixesAt x (g ≫ i.hom.hom) := by
    let g' := g ≫ i.hom.hom
    let t := liftOver j g' (by
      rintro _ ⟨y, rfl⟩
      have hy : y = c := Subsingleton.elim (α := PrimeSpectrum k) _ _
      rw [hy]
      exact hg)
    have ht : t ≫ j = g' := liftOver_fac _ _ _
    have hcl : g'.left c ∈ closure S := by
      rw [← hrange]
      exact ⟨(g ≫ inc.hom.hom).left c, rfl⟩
    have hmem : t.left c ∈ j.left ⁻¹' closure S := by
      change (t ≫ j).left c ∈ closure S
      rwa [ht]
    have hv : m.left (t.left c) = x.left c := by
      rwa [hpre] at hmem
    refine (fixesAt_iff_pointOrbit B x _).mpr ⟨t, ht, ?_⟩
    apply Over.OverMorphism.ext
    exact ext_of_apply_closedPoint_eq X.hom (Over.w (t ≫ m)) (Over.w x) hv
  have hFix (g : K₀ ⟶ H.X) : B.FixesAt x (g ≫ i.hom.hom) := by
    obtain ⟨u, v, hu, hv, huv⟩ := exists_factor_in_open H V heV g
    have hu' : u ≫ i.hom.hom ∈ M := hFixV u hu
    have hv' : v ≫ i.hom.hom ∈ M := hFixV v hv
    have hm := M.mul_mem hu' hv'
    rwa [← MonObj.mul_comp, huv] at hm
  let pair := lift i.hom.hom (toUnit H.X ≫ x)
  let jD := B.domainInclusion B
  have hunit : toUnit K₀ = 𝟙 K₀ := toUnit_unit
  have hcomp (g : K₀ ⟶ H.X) :
      g ≫ pair = lift (g ≫ i.hom.hom) x := by
    simp only [pair, comp_lift, comp_toUnit_assoc, hunit, Category.id_comp]
  have hr : Set.range pair.left ⊆ Set.range jD.left := by
    have : JacobsonSpace H.X.left := LocallyOfFiniteType.jacobsonSpace H.X.hom
    let C := pair.left ⁻¹' (Set.range jD.left)ᶜ
    have hC : IsClosed C :=
      (jD.left.isOpenEmbedding.isOpen_range.isClosed_compl).preimage pair.left.continuous
    rintro _ ⟨y, rfl⟩
    by_contra hy
    obtain ⟨q, hq, hqc⟩ := nonempty_inter_closedPoints (Z := C) ⟨y, hy⟩ hC.isLocallyClosed
    let g := closedPointOver H.X q hqc
    have hg : g.left c = q := closedPointOver_apply _ _ _
    obtain ⟨w, hw, _⟩ := hFix g
    have hwPair : w ≫ jD = g ≫ pair := hw.trans (hcomp g).symm
    have hh : jD.left (w.left c) = pair.left q := by
      rw [← hg]
      exact congrArg (fun f : K₀ ⟶ G.X ⊗ X ↦ f.left c) hwPair
    exact hq ⟨w.left c, hh⟩
  let b := liftOver jD pair hr
  have hb : b ≫ jD = pair := liftOver_fac _ _ _
  have hbX : b ≫ B.actionHom B = toUnit H.X ≫ x := by
    have : IsSeparated X.hom :=
      IsSeparated.of_comp X.hom (terminal.from (Spec (CommRingCat.of k)))
    have : LocallyOfFiniteType ((b ≫ B.actionHom B).left ≫ X.hom) := by rw [Over.w]; infer_instance
    apply Over.OverMorphism.ext
    apply ext_of_apply_eq X.hom Set.univ isClosed_univ.isLocallyClosed dense_univ
    · intro q _ hqc
      let g := closedPointOver H.X q hqc
      have hg : g.left c = q := closedPointOver_apply _ _ _
      obtain ⟨w, hw, hwx⟩ := hFix g
      have hgwb : g ≫ b = w := by
        apply (cancel_mono jD).mp
        rw [Category.assoc, hb, hcomp]
        exact hw.symm
      have hEq : g ≫ (b ≫ B.actionHom B) = g ≫ (toUnit H.X ≫ x) := by
        rw [← Category.assoc, hgwb, hwx, comp_toUnit_assoc, hunit, Category.id_comp]
      rw [← hg]
      exact congrArg (fun f : K₀ ⟶ X ↦ f.left c) hEq
    · exact (Over.w (b ≫ B.actionHom B)).trans (Over.w (toUnit H.X ≫ x)).symm
  exact ⟨H, i, b, hclosed, inferInstance, inferInstance, hnon, hb, hbX⟩

end Langlands.GroupScheme.GroupTranslationChart
