import Langlands.GroupScheme.Descent.ConnectedTestDatum

/-! # Connected-test comparisons over a coproduct of covering schemes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.Descent

/-- Factorization of a scheme morphism through a specified summand of a coproduct. -/
structure CoproductFactor {I : Type u} (X : I → Scheme.{u}) {T : Scheme.{u}} (a : T ⟶ ∐ X) where
  index : I
  map : T ⟶ X index
  fac : map ≫ Sigma.ι X index = a

namespace CoproductFactor

variable {I : Type u} {X : I → Scheme.{u}} {T Z : Scheme.{u}} {a : T ⟶ ∐ X}

instance [Nonempty T] : Subsingleton (CoproductFactor X a) where
  allEq e f := by
    obtain ⟨i, b, hb⟩ := e
    obtain ⟨j, c, hc⟩ := f
    let t := Classical.arbitrary T
    have hij := congrArg (fun m : T ⟶ ∐ X => ((sigmaMk X).symm (m t)).1) (hb.trans hc.symm)
    simp only [Scheme.Hom.comp_apply, ← sigmaMk_mk, Homeomorph.symm_apply_apply] at hij
    subst j
    obtain rfl : b = c := (cancel_mono (Sigma.ι X i)).mp (hb.trans hc.symm)
    rfl

/-- A map from a connected scheme to a coproduct factors through a summand. -/
def ofConnected [ConnectedSpace T] (a : T ⟶ ∐ X) : CoproductFactor X a := by
  let t := Classical.arbitrary T
  let i := ((sigmaMk X).symm (a t)).1
  let V := ((sigmaMk X).symm ∘ a) ⁻¹' Set.range (Sigma.mk i)
  have hv : IsClopen V := isClopen_range_sigmaMk.preimage ((sigmaMk X).symm.continuous.comp a.continuous)
  have ht : t ∈ V := ⟨((sigmaMk X).symm (a t)).2, rfl⟩
  have hV : ∀ t' : T, t' ∈ V := by
    have hsub := hv.connectedComponent_subset ht
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hsub
    exact fun t' => hsub (Set.mem_univ t')
  have h : Set.range a ⊆ Set.range (Sigma.ι X i) := by
    rintro _ ⟨t', rfl⟩
    obtain ⟨x, hx⟩ := hV t'
    exact ⟨x, by rw [← sigmaMk_mk, hx, Function.comp_apply, Homeomorph.apply_symm_apply]⟩
  exact ⟨i, IsOpenImmersion.lift (Sigma.ι X i) a h, IsOpenImmersion.lift_fac _ _ _⟩

/-- Precomposition keeps the specified summand and precomposes its factor map. -/
def precomp (e : CoproductFactor X a) (k : Z ⟶ T) : CoproductFactor X (k ≫ a) :=
  ⟨e.index, k ≫ e.map, by rw [Category.assoc, e.fac]⟩

end CoproductFactor

section Pullback

variable {U V T Z : Scheme.{u}}

@[simp] private theorem pullbackComparison_refl (f : V ⟶ U) (a : T ⟶ V) (G : GroupScheme U) :
    pullbackComparison f a (a ≫ f) rfl G = (baseChangeCompIso f a G).symm := by
  simp [pullbackComparison]

private theorem pullbackComparison_assoc (f : V ⟶ U) (a : T ⟶ V) (k : Z ⟶ T)
    {d : T ⟶ U} {a' : Z ⟶ V} {d' : Z ⟶ U}
    (hd : a ≫ f = d) (ha' : k ≫ a = a') (hd' : k ≫ d = d') (h : a' ≫ f = d')
    (G : GroupScheme U) :
    (pullbackComparison a k a' ha' ((baseChange f).obj G)).hom ≫
        (pullbackComparison f a' d' h G).hom =
      (baseChange k).map (pullbackComparison f a d hd G).hom ≫
        (pullbackComparison d k d' hd' G).hom := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
      pullbackComparison_hom_fst, pullbackComparison_hom_fst_assoc]
    have hm : ((baseChange k).map (pullbackComparison f a d hd G).hom).hom.hom.left ≫
        pullback.fst ((baseChange d).obj G).X.hom k =
        pullback.fst ((baseChange a).obj ((baseChange f).obj G)).X.hom k ≫
          (pullbackComparison f a d hd G).hom.hom.hom.left := pullback.lift_fst _ _ _
    simp only [reassoc_of% hm, pullbackComparison_hom_fst]
  · exact (Over.w (_ ≫ _)).trans (Over.w (_ ≫ _)).symm

/-- Compare a pullback along a map factoring through a chart to the pullback
of the chart group using the chart isomorphism. -/
def chartPullbackIso {f : V ⟶ U} {a : T ⟶ V} {d : T ⟶ U} (hd : a ≫ f = d)
    {G : GroupScheme U} {H : GroupScheme V} (e : (baseChange f).obj G ≅ H) :
    (baseChange d).obj G ≅ (baseChange a).obj H :=
  (pullbackComparison f a d hd G).symm ≪≫ (baseChange a).mapIso e

/-- The chart isomorphism commutes with further pullback. -/
theorem chartPullbackIso_restrict (k : Z ⟶ T)
    {f : V ⟶ U} {a : T ⟶ V} {d : T ⟶ U} {a' : Z ⟶ V} {d' : Z ⟶ U}
    (hd : a ≫ f = d) (ha' : k ≫ a = a') (hd' : k ≫ d = d') (h : a' ≫ f = d')
    {G : GroupScheme U} {H : GroupScheme V} (e : (baseChange f).obj G ≅ H) :
    (pullbackComparison d k d' hd' G).symm ≪≫
      (baseChange k).mapIso (chartPullbackIso hd e) ≪≫
        pullbackComparison a k a' ha' H = chartPullbackIso h e := by
  have hcomp := pullbackComparison_assoc f a k hd ha' hd' h G
  apply Iso.ext
  simp only [chartPullbackIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, pullbackComparison_naturality]
  have hc : (pullbackComparison d k d' hd' G).inv ≫
      (baseChange k).map (pullbackComparison f a d hd G).inv ≫
        (pullbackComparison a k a' ha' ((baseChange f).obj G)).hom =
      (pullbackComparison f a' d' h G).inv := by
    apply (cancel_mono (pullbackComparison f a' d' h G).hom).mp
    simp only [Category.assoc, hcomp, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    rw [(baseChange k).map_id ((baseChange d).obj G), Category.id_comp, Iso.inv_hom_id]
  rw [reassoc_of% hc]

end Pullback

/-- Isomorphisms over common connected tests of a family of covering schemes. -/
structure ConnectedChartIsos {B : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}}
    (g : ∀ i, X i ⟶ B) (H : ∀ i, GroupScheme (X i)) where
  iso (T : Scheme.{u}) [IsLocallyNoetherian T] [ConnectedSpace T] {i j : I}
      (a : T ⟶ X i) (b : T ⟶ X j) (h : a ≫ g i = b ≫ g j) :
      (baseChange a).obj (H i) ≅ (baseChange b).obj (H j)
  restrict {T Z : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
      [IsLocallyNoetherian Z] [ConnectedSpace Z] (k : Z ⟶ T) {i j : I}
      (a : T ⟶ X i) (b : T ⟶ X j) (h : a ≫ g i = b ≫ g j) :
      baseChangeCompIso a k (H i) ≪≫
        (baseChange k).mapIso (iso T a b h) ≪≫ (baseChangeCompIso b k (H j)).symm =
          iso Z (k ≫ a) (k ≫ b) (by simp only [Category.assoc, h])
  trans {T : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j l : I}
      (a : T ⟶ X i) (b : T ⟶ X j) (c : T ⟶ X l)
      (hab : a ≫ g i = b ≫ g j) (hbc : b ≫ g j = c ≫ g l) :
      iso T a b hab ≪≫ iso T b c hbc = iso T a c (hab.trans hbc)

namespace ConnectedChartIsos

variable {B : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} {g : ∀ i, X i ⟶ B}
    {H : ∀ i, GroupScheme (X i)} (F : ConnectedChartIsos g H)
    {G : GroupScheme (∐ X)} (e : ∀ i, (baseChange (Sigma.ι X i)).obj G ≅ H i)

private theorem square {T : Scheme.{u}} {a b : T ⟶ ∐ X}
    (A : CoproductFactor X a) (C : CoproductFactor X b) (h : a ≫ Sigma.desc g = b ≫ Sigma.desc g) :
    A.map ≫ g A.index = C.map ≫ g C.index := by
  simpa only [← Sigma.ι_comp_desc g, ← Category.assoc, A.fac, C.fac] using h

local notation "chart" A:max => chartPullbackIso (A).fac (e (A).index)

/-- Compute the comparison on a connected test using the specified chart lifts. -/
def isoOnFactors {T : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
    {a b : T ⟶ ∐ X} (A : CoproductFactor X a) (C : CoproductFactor X b)
    (h : a ≫ Sigma.desc g = b ≫ Sigma.desc g) : (baseChange a).obj G ≅ (baseChange b).obj G :=
  chart A ≪≫ F.iso T A.map C.map (square A C h) ≪≫ (chart C).symm

private theorem isoOnFactors_precomp {T Z : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
    [IsLocallyNoetherian Z] [ConnectedSpace Z] (k : Z ⟶ T)
    {a b : T ⟶ ∐ X} (A : CoproductFactor X a) (C : CoproductFactor X b)
    (h : a ≫ Sigma.desc g = b ≫ Sigma.desc g) :
    pullIso k rfl rfl (F.isoOnFactors e A C h) =
      F.isoOnFactors e (A.precomp k) (C.precomp k) (by simp only [Category.assoc, h]) := by
  let B := A.precomp k
  let D := C.precomp k
  have ha : (pullbackComparison a k (k ≫ a) rfl G).symm ≪≫
      (baseChange k).mapIso (chart A) ≪≫
        pullbackComparison A.map k (k ≫ A.map) rfl (H A.index) = chart B :=
    chartPullbackIso_restrict k A.fac rfl rfl B.fac (e A.index)
  have hc : (pullbackComparison b k (k ≫ b) rfl G).symm ≪≫
      (baseChange k).mapIso (chart C) ≪≫
        pullbackComparison C.map k (k ≫ C.map) rfl (H C.index) = chart D :=
    chartPullbackIso_restrict k C.fac rfl rfl D.fac (e C.index)
  let x := F.iso T A.map C.map (square A C h)
  have hlocal := F.restrict k A.map C.map (square A C h)
  have h' : (k ≫ a) ≫ Sigma.desc g = (k ≫ b) ≫ Sigma.desc g := by simp only [Category.assoc, h]
  let y := F.iso Z B.map D.map (square B D h')
  change baseChangeCompIso A.map k (H A.index) ≪≫
    (baseChange k).mapIso x ≪≫ (baseChangeCompIso C.map k (H C.index)).symm = y at hlocal
  have ha' := congrArg Iso.hom ha
  have hc' := congrArg Iso.inv hc
  have hlocal' := congrArg Iso.hom hlocal
  have haeq : (pullbackComparison a k (k ≫ a) rfl G).inv ≫
        (baseChange k).map (chart A).hom =
      (chart B).hom ≫ (baseChangeCompIso A.map k (H A.index)).hom := by
    have he := congrArg (fun m => m ≫
      (pullbackComparison A.map k (k ≫ A.map) rfl (H A.index)).inv) ha'
    simpa only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, pullbackComparison_refl] using he
  have hceq : (baseChange k).map (chart C).inv ≫
        (pullbackComparison b k (k ≫ b) rfl G).hom =
      (baseChangeCompIso C.map k (H C.index)).inv ≫ (chart D).inv := by
    have he := congrArg (fun m =>
      (pullbackComparison C.map k (k ≫ C.map) rfl (H C.index)).hom ≫ m) hc'
    simpa only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc, pullbackComparison_refl] using he
  apply Iso.ext
  change (pullbackComparison a k (k ≫ a) rfl G).inv ≫
      (baseChange k).map ((chart A).hom ≫ x.hom ≫ (chart C).inv) ≫
        (pullbackComparison b k (k ≫ b) rfl G).hom = (chart B).hom ≫ y.hom ≫ (chart D).inv
  simp only [Functor.map_comp, Category.assoc, reassoc_of% haeq, hceq]
  rw [← reassoc_of% hlocal']
  rfl

/-- Use the connected factor maps and chart comparisons to produce the
connected-test datum on the whole covering coproduct. -/
def toConnectedTestIsos : ConnectedTestIsos (Sigma.desc g) G where
  iso T _ _ a b h := F.isoOnFactors e (CoproductFactor.ofConnected a) (CoproductFactor.ofConnected b) h
  restrict k a b h := by
    rw [Subsingleton.elim (CoproductFactor.ofConnected (k ≫ a)) ((CoproductFactor.ofConnected a).precomp k),
      Subsingleton.elim (CoproductFactor.ofConnected (k ≫ b)) ((CoproductFactor.ofConnected b).precomp k)]
    exact F.isoOnFactors_precomp e k (CoproductFactor.ofConnected a) (CoproductFactor.ofConnected b) h
  trans a b c hab hbc := by
    let A := CoproductFactor.ofConnected a
    let B := CoproductFactor.ofConnected b
    let C := CoproductFactor.ofConnected c
    have hlocal := congrArg Iso.hom (F.trans A.map B.map C.map (square A B hab) (square B C hbc))
    simp only [Iso.trans_hom] at hlocal
    apply Iso.ext
    change (F.isoOnFactors e A B hab ≪≫ F.isoOnFactors e B C hbc).hom =
      (F.isoOnFactors e A C (hab.trans hbc)).hom
    simp only [isoOnFactors, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, reassoc_of% hlocal]

/-- A specified pair of factors computes the comparison on the coproduct. -/
theorem toConnectedTestIsos_iso {T : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
    {a b : T ⟶ ∐ X} (A : CoproductFactor X a) (C : CoproductFactor X b)
    (h : a ≫ Sigma.desc g = b ≫ Sigma.desc g) :
    (F.toConnectedTestIsos e).iso T a b h = F.isoOnFactors e A C h := by
  change F.isoOnFactors e _ _ h = _
  rw [Subsingleton.elim (CoproductFactor.ofConnected a) A,
    Subsingleton.elim (CoproductFactor.ofConnected b) C]

end ConnectedChartIsos

end Langlands.GroupScheme.Descent
