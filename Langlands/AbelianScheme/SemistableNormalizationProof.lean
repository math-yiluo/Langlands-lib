import Langlands.AbelianScheme.SemistableNormalizationStatement
import Langlands.AbelianScheme.SmoothLocusNormalization
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # A proper semistable curve is a nodal pinching -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

private theorem appLE_eq_of_hom_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g)
    {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem bijective_app_of_disjoint_cover {Y : Scheme.{u}} {ι : Type v}
    (W : ι → Y.Opens) (hcover : ∀ y : Y, ∃ i, y ∈ W i)
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (V : Y.Opens) :
    Function.Bijective (fun (t : Γ(Y, V)) (i : ι) ↦ (W i).ι.app V t) := by
  let V' : ι → Y.Opens := fun i ↦ (W i).ι.opensRange ⊓ V
  let iV (i : ι) : V' i ⟶ V := homOfLE inf_le_right
  have hcov : V ≤ ⨆ i, V' i := by
    intro y hy
    obtain ⟨i, hi⟩ := hcover y
    exact Opens.mem_iSup.mpr ⟨i, ⟨(W i).opensRange_ι.symm ▸ hi, hy⟩⟩
  let E (i : ι) : Γ((W i).toScheme, (W i).ι ⁻¹ᵁ V) ≅ Γ(Y, V' i) :=
    IsOpenImmersion.ΓIso (W i).ι V
  have hE (i : ι) (s : Γ(Y, V)) :
      (E i).inv (Y.presheaf.map (iV i).op s) = (W i).ι.app V s := by
    exact congrArg (fun f : Γ(Y, V) ⟶ Γ((W i).toScheme, (W i).ι ⁻¹ᵁ V) ↦ f s)
      (IsOpenImmersion.map_ΓIso_inv (W i).ι V)
  constructor
  · intro s t h
    apply Y.sheaf.eq_of_locally_eq' V' V iV hcov s t
    intro i
    apply (E i).symm.commRingCatIsoToRingEquiv.injective
    change (E i).inv (Y.presheaf.map (iV i).op s) = (E i).inv (Y.presheaf.map (iV i).op t)
    rw [hE, hE]
    exact congrFun h i
  · intro g
    let a (i : ι) : Γ(Y, V' i) := (E i).hom (g i)
    have hcompat : TopCat.Presheaf.IsCompatible Y.sheaf.1 V' a := by
      intro i j
      by_cases he : i = j
      · subst j
        rfl
      · apply Y.IsSheaf.section_ext
        intro y hy
        have hy' : y ∈ W i ⊓ W j :=
          ⟨(W i).opensRange_ι ▸ hy.1.1, (W j).opensRange_ι ▸ hy.2.1⟩
        exact False.elim ((disjoint_iff_inf_le.mp (hdisj he)) hy')
    obtain ⟨s₀, hs, -⟩ := Y.sheaf.existsUnique_gluing' V' V iV hcov a hcompat
    obtain ⟨s, rfl⟩ : ∃ s : Γ(Y, V), s = s₀ := ⟨s₀, rfl⟩
    refine ⟨s, funext fun i ↦ ?_⟩
    have hi : Y.presheaf.map (iV i).op s = a i := hs i
    change (W i).ι.app V s = g i
    rw [← hE, hi]
    exact congrArg (fun f : Γ((W i).toScheme, (W i).ι ⁻¹ᵁ V) ⟶ _ ↦ f (g i)) (E i).hom_inv_id

private theorem app_restrict {X Y : Scheme.{u}} (f : Y ⟶ X)
    {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
    f.app V (X.presheaf.map (homOfLE h).op s) =
      Y.presheaf.map (homOfLE (f.preimage_mono h)).op (f.app U s) :=
  congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ V) ↦ φ s) (f.naturality (homOfLE h).op)

private theorem exists_app_eq_of_local_preimages {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hinj : ∀ V : X.Opens, Function.Injective (f.app V)) {U : X.Opens} (g : Γ(Y, f ⁻¹ᵁ U))
    (hloc : ∀ x ∈ U, ∃ (V : X.Opens) (hle : V ≤ U), x ∈ V ∧
      ∃ s : Γ(X, V), f.app V s = Y.presheaf.map (homOfLE (f.preimage_mono hle)).op g) :
    ∃ s : Γ(X, U), f.app U s = g := by
  choose V hVU hxV a ha using fun x : U ↦ hloc x x.2
  have hcov : U ≤ ⨆ x : U, V x := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  have ha' (x : U) {T : X.Opens} (ht : T ≤ V x) :
      f.app T (X.presheaf.map (homOfLE ht).op (a x)) =
        Y.presheaf.map (homOfLE (f.preimage_mono (ht.trans (hVU x)))).op g := by
    rw [app_restrict, ha x, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 V a := by
    intro i j
    apply hinj (V i ⊓ V j)
    exact (ha' i inf_le_left).trans (ha' j inf_le_right).symm
  obtain ⟨s₀, hs, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x ↦ homOfLE (hVU x)) hcov a hcomp
  obtain ⟨s, rfl⟩ : ∃ s : Γ(X, U), s = s₀ := ⟨s₀, rfl⟩
  refine ⟨s, Y.IsSheaf.section_ext fun y hy ↦ ?_⟩
  let x : U := ⟨f y, hy⟩
  refine ⟨f ⁻¹ᵁ V x, f.preimage_mono (hVU x), hxV x, ?_⟩
  have hs' : X.presheaf.map (homOfLE (hVU x)).op s = a x := hs x
  rw [← app_restrict f (hVU x) s, hs', ha x]

private theorem top_le_preimage_of_apply_mem {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Spec (.of k) ⟶ Y) {U : Y.Opens} (h : q default ∈ U) : ⊤ ≤ q ⁻¹ᵁ U := by
  intro z _
  exact (Subsingleton.elim z default).symm ▸ h

section Descend

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  [LocallyOfFinitePresentation p] [IsLocallyNoetherian X]

local notation "Y" => smoothLocusNormalization p
local notation "ν" => fromSmoothLocusNormalization p

set_option backward.isDefEq.respectTransparency false in
private theorem exists_app_eq_on_nodeChart [IsReduced X] {x : X} (V : SemistableNodeNeighborhood p x)
    (q : Bool → (Spec (.of k) ⟶ Y)) (hq : ∀ b, q b ≫ ν ≫ p = 𝟙 _)
    (hbranch : ∀ y : Y, ν y = x → ∃ b, q b default = y) (g : Γ(Y, ν ⁻¹ᵁ V.U))
    (hb : ∀ b, ⊤ ≤ q b ⁻¹ᵁ ν ⁻¹ᵁ V.U)
    (he : (q false).appLE _ ⊤ (hb false) g = (q true).appLE _ ⊤ (hb true) g) :
    ∃ s : Γ(X, V.U), (ν).app V.U s = g := by
  let value := (q false).appLE _ ⊤ (hb false) g
  let s₀ : Γ(X, V.U) := p.appLE ⊤ V.U (by simp) value
  let t := g - (ν).app V.U s₀
  have hconst (b : Bool) : (q b).appLE _ ⊤ (hb b) ((ν).app V.U s₀) = value := by
    have H : p.appLE ⊤ V.U (by simp) ≫ (ν).app V.U ≫ (q b).appLE _ ⊤ (hb b) = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appLE, Scheme.Hom.appLE_comp_appLE]
      trans (𝟙 (Spec (.of k)) :).appLE ⊤ ⊤ (by simp)
      · exact appLE_eq_of_hom_eq ((Category.assoc _ _ _).trans (hq b)) _ _
      · simp [Scheme.Hom.appLE]
    exact congrArg (fun φ : Γ(Spec (.of k), ⊤) ⟶ Γ(Spec (.of k), ⊤) ↦ φ value) H
  have hvan : ∀ y : Y, ν y = x → y ∉ (Y).basicOpen t := by
    intro y hy
    obtain ⟨b, rfl⟩ := hbranch y hy
    have hzero : (q b).appLE _ ⊤ (hb b) t = 0 := by
      dsimp only [t]
      rw [map_sub, hconst, sub_eq_zero]
      cases b
      · rfl
      · exact he.symm
    have hopen := Scheme.basicOpen_appLE (q b) ⊤ _ (hb b) t
    rw [hzero, Scheme.basicOpen_zero] at hopen
    intro hmem
    exact (hopen.symm ▸ ⟨trivial, hmem⟩ : (default : Spec (.of k)) ∈ (⊥ : (Spec (.of k)).Opens))
  obtain ⟨s, hs⟩ := V.exists_app_eq_of_vanishes t hvan
  refine ⟨s + s₀, ?_⟩
  rw [map_add, hs]
  exact sub_add_cancel _ _

set_option backward.isDefEq.respectTransparency false in
private theorem exists_app_eq_of_equal_branches [IsProper p] (h : IsSemistableCurveOverField p)
    {ι : Type v} (x : ι → X) (hx : ∀ z ∉ p.smoothLocus, ∃ e, x e = z)
    (q : Bool → ι → (Spec (.of k) ⟶ Y)) (hq : ∀ b e, q b e ≫ ν ≫ p = 𝟙 _)
    (hbranch : ∀ e y, ν y = x e ↔ ∃ b, q b e default = y)
    (U : X.Opens) (g : Γ(Y, ν ⁻¹ᵁ U))
    (he : ∀ e (h₀ : ⊤ ≤ q false e ⁻¹ᵁ ν ⁻¹ᵁ U) (h₁ : ⊤ ≤ q true e ⁻¹ᵁ ν ⁻¹ᵁ U),
      (q false e).appLE _ ⊤ h₀ g = (q true e).appLE _ ⊤ h₁ g) :
    ∃ s : Γ(X, U), (ν).app U s = g := by
  have := h.1
  apply exists_app_eq_of_local_preimages ν (injective_app_fromSmoothLocusNormalization p h) g
  intro z hz
  by_cases hs : z ∈ p.smoothLocus
  · have := isIso_app_fromSmoothLocusNormalization p (inf_le_right : U ⊓ p.smoothLocus ≤ _)
    refine ⟨U ⊓ p.smoothLocus, inf_le_left, ⟨hz, hs⟩, ?_⟩
    exact (ConcreteCategory.bijective_of_isIso ((ν).app _)).surjective _
  · obtain ⟨e, rfl⟩ := hx z hs
    obtain ⟨V, hVU⟩ := exists_semistableNodeNeighborhood p h hs U hz
    let gV := (Y).presheaf.map (homOfLE ((ν).preimage_mono hVU)).op g
    have hV (b : Bool) : ⊤ ≤ q b e ⁻¹ᵁ ν ⁻¹ᵁ V.U := by
      apply top_le_preimage_of_apply_mem
      change ν (q b e default) ∈ V.U
      rw [(hbranch e _).mpr ⟨b, rfl⟩]
      exact V.mem
    have hU (b : Bool) : ⊤ ≤ q b e ⁻¹ᵁ ν ⁻¹ᵁ U :=
      (hV b).trans ((q b e).preimage_mono ((ν).preimage_mono hVU))
    have hval (b : Bool) : (q b e).appLE _ ⊤ (hV b) gV = (q b e).appLE _ ⊤ (hU b) g :=
      congrArg (fun φ : Γ(Y, ν ⁻¹ᵁ U) ⟶ Γ(Spec (.of k), ⊤) ↦ φ g)
        ((q b e).map_appLE (hV b) (homOfLE ((ν).preimage_mono hVU)).op)
    refine ⟨V.U, hVU, V.mem, exists_app_eq_on_nodeChart V (fun b ↦ q b e)
      (fun b ↦ hq b e) (fun y ↦ (hbranch e y).mp) gV hV ?_⟩
    rw [hval, hval]
    exact he e _ _

end Descend

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A proper semistable curve over an algebraically closed field is the pinching of its
normalization along the pairs of branches over its nodes. -/
theorem semistableNormalization : SemistableNormalizationStatement.{u} := by
  classical
  intro k _ _ X p hp h
  have := h.1
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let Y := smoothLocusNormalization p
  let ν : Y ⟶ X := fromSmoothLocusNormalization p
  let c : Y ⟶ Spec (.of k) := ν ≫ p
  have : IsFinite ν := isFinite_fromSmoothLocusNormalization p h
  have : LocallyOfFiniteType c := inferInstanceAs (LocallyOfFiniteType (ν ≫ p))
  have : IsProper c := inferInstanceAs (IsProper (ν ≫ p))
  have : SmoothOfRelativeDimension 1 c := smoothOfRelativeDimension_smoothLocusNormalization p h
  have : IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian c
      __ := QuasiCompact.compactSpace_of_compactSpace c }
  have : DiscreteTopology (_root_.ConnectedComponents Y) :=
    _root_.ConnectedComponents.discreteTopology_iff.mpr
      Langlands.AlgebraicGeometry.isOpen_connectedComponent_of_noetherianSpace
  have : Finite (_root_.ConnectedComponents Y) := finite_of_compact_of_discrete
  let : Fintype (_root_.ConnectedComponents Y) := Fintype.ofFinite _
  let I := Fin (Fintype.card (_root_.ConnectedComponents Y))
  let ec : I ≃ _root_.ConnectedComponents Y := (Fintype.equivFin _).symm
  let rep (i : I) : Y := (_root_.ConnectedComponents.surjective_coe (ec i)).choose
  have hrep (i : I) : _root_.ConnectedComponents.mk (rep i) = ec i :=
    (_root_.ConnectedComponents.surjective_coe (ec i)).choose_spec
  let W (i : I) : Y.Opens := Langlands.AlgebraicGeometry.connectedComponentOpen Y (rep i)
  have hcomp (i : I) (y : Y) : y ∈ W i ↔ ec.symm (_root_.ConnectedComponents.mk y) = i := by
    change y ∈ connectedComponent (rep i) ↔ _
    rw [← _root_.ConnectedComponents.coe_eq_coe', hrep, Equiv.symm_apply_eq]
  have hcover (y : Y) : ∃ i, y ∈ W i := ⟨_, (hcomp _ y).mpr rfl⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j) := by
    intro i j hij
    rw [disjoint_iff_inf_le]
    rintro y ⟨hi, hj⟩
    exact (hij (((hcomp i y).mp hi).symm.trans ((hcomp j y).mp hj))).elim
  have hι (i : I) : IsClosedImmersion (W i).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [(W i).range_ι]
    exact isClosed_connectedComponent
  let Z := {x : X // x ∉ p.smoothLocus}
  let : Fintype Z := (h.finite_nodes p).fintype
  let J := Fin (Fintype.card Z)
  let en : J ≃ Z := (Fintype.equivFin _).symm
  let x (e : J) : X := en e
  have hx (e : J) : x e ∉ p.smoothLocus := (en e).2
  have hclosed (e : J) : IsClosed {x e} :=
    ((h.isOrdinaryDoublePoint_iff_notMem_smoothLocus p).mpr (hx e)).isClosed
  have hex (e : J) : ∃ y : Bool → Y, Function.Injective y ∧
      ∀ z, ν z = x e ↔ z ∈ Set.range y := by
    obtain ⟨V, -⟩ := exists_semistableNodeNeighborhood p h (hx e) ⊤ (by trivial)
    exact V.exists_nodeBranchPoints
  choose y hyinj hy using hex
  have hmap (b : Bool) (e : J) : ν (y e b) = x e := (hy e _).mpr (Set.mem_range_self b)
  let q (b : Bool) (e : J) : Spec (.of k) ⟶ Y :=
    pointOfClosedPoint c (y e b) (isClosed_of_fromSmoothLocusNormalization p (by
      change IsClosed ({ν (y e b)} : Set X)
      rw [hmap]
      exact hclosed e))
  have hq (b : Bool) (e : J) : q b e ≫ c = 𝟙 _ := pointOfClosedPoint_comp c _ _
  have hqy (b : Bool) (e : J) (z : Spec (.of k)) : q b e z = y e b :=
    pointOfClosedPoint_apply c _ _ z
  let branch (b : Bool) (e : J) : I := ec.symm (_root_.ConnectedComponents.mk (y e b))
  have hqr (b : Bool) (e : J) : Set.range (q b e) ⊆ Set.range (W (branch b e)).ι := by
    rintro _ ⟨z, rfl⟩
    rw [hqy, (W (branch b e)).range_ι]
    exact (hcomp _ _).mpr rfl
  let point (b : Bool) (e : J) : Spec (.of k) ⟶ (W (branch b e)).toScheme :=
    IsOpenImmersion.lift (W (branch b e)).ι (q b e) (hqr b e)
  have hpq (b : Bool) (e : J) : point b e ≫ (W (branch b e)).ι = q b e :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨{
    numComponents := Fintype.card (_root_.ConnectedComponents Y)
    C := fun i ↦ (W i).toScheme
    c := fun i ↦ (W i).ι ≫ c
    isSmoothProperCurve := ?_
    ν := fun i ↦ (W i).ι ≫ ν
    ν_comp := fun i ↦ Category.assoc _ _ _
    isFinite := ?_
    numNodes := Fintype.card Z
    branch := branch
    point := point
    point_comp := fun b e ↦ by rw [← Category.assoc, hpq b e, hq b e]
    glue := ?_
    injective_point := ?_
    injective_app := ?_
    exists_app_eq := ?_ }⟩
  · intro i
    have := hι i
    have : ConnectedSpace (W i).toScheme :=
      Langlands.AlgebraicGeometry.connectedSpace_connectedComponentOpen Y (rep i)
    exact ⟨inferInstanceAs (SmoothOfRelativeDimension (0 + 1) ((W i).ι ≫ c)),
      inferInstance, Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_isAlgClosed _⟩
  · intro i
    have := hι i
    infer_instance
  · intro e
    simp only [← Category.assoc, hpq]
    let r (b : Bool) : {s : Spec (.of k) ⟶ X // s ≫ p = 𝟙 _} :=
      ⟨q b e ≫ ν, (Category.assoc _ _ _).trans (hq b e)⟩
    have hr : r false = r true := (pointEquivClosedPoint p).injective (Subtype.ext (by
      change (q false e ≫ ν) _ = (q true e ≫ ν) _
      simp only [Scheme.Hom.comp_apply, hqy, hmap]))
    exact congrArg Subtype.val hr
  · rintro ⟨b, e⟩ ⟨b', e'⟩ he
    have hym : y e b = y e' b' := by
      have H := congrArg (fun z : Σ i : I, (W i).toScheme ↦ (W z.1).ι z.2) he
      change (point b e ≫ (W (branch b e)).ι) default =
        (point b' e' ≫ (W (branch b' e')).ι) default at H
      simpa only [hpq, hqy] using H
    have he' : e = e' := en.injective (Subtype.ext (by
      simpa only [hmap] using congrArg (fun z : Y ↦ ν z) hym))
    subst e'
    exact Prod.ext (hyinj e hym) rfl
  · intro U s t he
    apply injective_app_fromSmoothLocusNormalization p h U
    apply (bijective_app_of_disjoint_cover W hcover hdisj (ν ⁻¹ᵁ U)).injective
    exact funext fun i ↦ congrFun he i
  · intro U g hg
    obtain ⟨gY, hgY⟩ :=
      (bijective_app_of_disjoint_cover W hcover hdisj (ν ⁻¹ᵁ U)).surjective g
    have hz (z : X) (hz : z ∉ p.smoothLocus) : ∃ e, x e = z :=
      ⟨en.symm ⟨z, hz⟩, congrArg Subtype.val (en.apply_symm_apply ⟨z, hz⟩)⟩
    have hyq (e : J) (z : Y) : ν z = x e ↔ ∃ b, q b e default = z := by
      simpa only [hqy, Set.mem_range] using hy e z
    have hθ (b : Bool) (e : J) (he : ⊤ ≤ q b e ⁻¹ᵁ ν ⁻¹ᵁ U) :
        ⊤ ≤ point b e ⁻¹ᵁ ((W (branch b e)).ι ≫ ν) ⁻¹ᵁ U := by
      change ⊤ ≤ (point b e ≫ (W (branch b e)).ι) ⁻¹ᵁ (ν ⁻¹ᵁ U)
      rwa [hpq]
    have heval (b : Bool) (e : J) (he : ⊤ ≤ q b e ⁻¹ᵁ ν ⁻¹ᵁ U) :
        (q b e).appLE _ ⊤ he gY =
          (point b e).appLE _ ⊤ (hθ b e he) (g (branch b e)) := by
      have hEq := appLE_eq_of_hom_eq (hpq b e).symm he (hθ b e he)
      rw [Scheme.Hom.comp_appLE] at hEq
      have hgi : (W (branch b e)).ι.app (ν ⁻¹ᵁ U) gY = g (branch b e) := congrFun hgY _
      rw [← hgi]
      exact congrArg (fun φ : Γ(Y, ν ⁻¹ᵁ U) ⟶ Γ(Spec (.of k), ⊤) ↦ φ gY) hEq
    obtain ⟨s, hs⟩ := exists_app_eq_of_equal_branches h x hz q hq hyq U gY (by
      intro e h₀ h₁
      rw [heval, heval]
      exact hg e _ _)
    refine ⟨s, fun i ↦ ?_⟩
    rw [Scheme.Hom.comp_app, CommRingCat.comp_apply, hs]
    exact congrFun hgY i

end Langlands.AbelianScheme
