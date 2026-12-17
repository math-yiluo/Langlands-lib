import Langlands.Ngo.Hitchin.WeightedTwistStatement
import Langlands.AlgebraicGeometry.ProjectiveBundle.TensorLineCancellation

/-! # Homogeneous coordinates on a scalar twist by descent in line frames -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.SchemeModule Langlands.SchemeModule.RigidifiedModule

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

local notation "pb" => Scheme.Modules.pullback

variable {Y : Scheme.{u}} {Z W V : Over Y} {D : LineBundle Y}

namespace LineFrame

private lemma evaluateUnit {X U : Scheme.{u}} (a : U ⟶ X) {p : X ⟶ Y} {q : U ⟶ Y}
    (h : a ≫ p = q) : evaluateFrame a h (pullbackUnitIso p) = pullbackUnitIso q := by
  subst q
  ext1
  simp only [evaluateFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.inv_comp_eq, compIso_hom, compHom_rfl, pullbackUnitComposition U X Y a p]

/-- Trivializing a tensor power commutes with change of test scheme. -/
lemma power_restrict (e : LineFrame D Z) (f : W ⟶ Z) (n : ℕ) :
    (e.restrict f).power n = evaluateFrame f.left f.w (e.power n) := by
  induction n with
  | zero => exact (evaluateUnit f.left f.w).symm
  | succ n ih =>
    rw [power, power, evaluateFrame_tensorPullbackTrivialization, ih]
    rfl

private lemma tensorRatio {A B : Y.Modules}
    (a a' : (pb Z.hom).obj A ≅ structureModule Z.left)
    (b b' : (pb Z.hom).obj B ≅ structureModule Z.left) :
    structureAutScalar ((tensorPullbackTrivialization pullbackTensorComparisonIsIso Z.hom a b).symm ≪≫
      tensorPullbackTrivialization pullbackTensorComparisonIsIso Z.hom a' b') =
      structureAutScalar (a.symm ≪≫ a') * structureAutScalar (b.symm ≪≫ b') := by
  rw [← structureAutScalar_trans]
  congr 1
  have h : tensorPullbackTrivialization pullbackTensorComparisonIsIso Z.hom a' b' =
      tensorPullbackTrivialization pullbackTensorComparisonIsIso Z.hom a b ≪≫
        (a.symm ≪≫ a') ≪≫ (b.symm ≪≫ b') := by
    rw [← Iso.trans_assoc, ← tensorPullbackTrivialization_trans_left,
      ← tensorPullbackTrivialization_trans_right]
    simp
  rw [h]
  simp

/-- The transition of the tensor power is the corresponding power of the unit. -/
lemma power_ratio (e e' : LineFrame D Z) (n : ℕ) :
    structureAutScalar ((e.power n).symm ≪≫ e'.power n) = (e.ratio e') ^ n := by
  induction n with
  | zero => simp [power, structureAutScalar_refl]
  | succ n ih => rw [power, power, tensorRatio, ih, pow_succ']; rfl

/-- The morphism underlying contraction through the pullback tensor comparison. -/
lemma contract_hom (e : LineFrame D Z) (M : Y.Modules) (n : ℕ) :
    (e.contract M n).hom = pullbackTensorComparisonApp Z.hom M (tensorPow D.obj n) ≫
      tensorMap (𝟙 ((pb Z.hom).obj M)) (e.power n).hom ≫
        (tensorRightUnitor ((pb Z.hom).obj M)).hom := rfl

private lemma change_hom (e e' : LineFrame D Z) (M : Y.Modules) (n : ℕ) :
    (e'.contract M n).hom = (e.contract M n).hom ≫
      ((e.ratio e').val ^ n • 𝟙 ((pb Z.hom).obj M)) := by
  let θ := (e.power n).symm ≪≫ e'.power n
  have hθ : (e'.power n).hom = (e.power n).hom ≫ θ.hom := by simp [θ]
  have ht := Langlands.AlgebraicGeometry.Modules.SerreVanishing.tensorMap_id_unitEnd
    ((pb Z.hom).obj M) θ.hom
  have hc : unitEndCoefficient θ.hom ⊤ = (e.ratio e').val ^ n :=
    congrArg Units.val (power_ratio e e' n)
  rw [hc] at ht
  rw [contract_hom, contract_hom, Category.assoc, Category.assoc, ← ht,
    ← Category.assoc (tensorMap _ _), tensorMap_comp, Category.id_comp, ← hθ]

/-- Contraction transforms in exactly the same weight as the corresponding chart. -/
lemma contract_change (e e' : LineFrame D Z) (M : Y.Modules) (n : ℕ)
    (s : PulledSection (tensorObj M (tensorPow D.obj n)) Z) :
    (e'.contract M n).hom.app ⊤ s = (e.ratio e').val ^ n • (e.contract M n).hom.app ⊤ s := by
  rw [change_hom]
  have hr (r : Γ(Z.left, ⊤)) : restrictScalar ⊤ r = r := by
    change Z.left.presheaf.map (𝟙 (op (⊤ : Z.left.Opens))) r = r
    simp
  change restrictScalar ⊤ ((e.ratio e').val ^ n) • (e.contract M n).hom.app ⊤ s = _
  rw [hr]

private lemma contract_comp (e : LineFrame D Z) (M : Y.Modules) (n : ℕ) (f : W ⟶ Z) :
    compHom f.left Z.hom W.hom f.w (tensorObj M (tensorPow D.obj n)) ≫
        ((e.restrict f).contract M n).hom =
      (pb f.left).map (e.contract M n).hom ≫ compHom f.left Z.hom W.hom f.w M := by
  rw [contract_hom, contract_hom, power_restrict, reassoc_of% (compHom_tensor _ _ _ _ M _),
    Functor.map_comp, tensorContraction_pullback]
  simp only [Category.assoc, evaluateFrame, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, CategoryTheory.Functor.map_id]
  rw [← tensorRightUnitor_naturality, ← Category.assoc (tensorMap _ _), tensorMap_comp,
    ← Category.assoc (tensorMap _ _), tensorMap_comp]
  simp only [← compIso_hom, Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]
  erw [Category.comp_id]

/-- Restricting a contracted section is contraction in the restricted frame. -/
lemma contract_natural (e : LineFrame D Z) (M : Y.Modules) (n : ℕ) (f : W ⟶ Z)
    (s : PulledSection (tensorObj M (tensorPow D.obj n)) Z) :
    ((e.restrict f).contract M n).hom.app ⊤
        (PulledSection.map (tensorObj M (tensorPow D.obj n)) f s) =
      PulledSection.map M f ((e.contract M n).hom.app ⊤ s) := by
  let N := tensorObj M (tensorPow D.obj n)
  have h := congrArg (fun k => k.app ⊤ (sectionPullbackLE f.left ((pb Z.hom).obj N)
    (V := ⊤) (U := ⊤) le_top s)) (contract_comp e M n f)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    pullback_map_app_sectionPullbackLE] at h
  exact h

end LineFrame

namespace WeightedTwist

variable (M : Y.Modules)

/-- Transport a section on an open to a test scheme mapping into the open. -/
private def along (f : W ⟶ Z) {U : Z.left.Opens} (h : ⊤ ≤ f.left ⁻¹ᵁ U)
    (s : Γ((pb Z.hom).obj M, U)) : PulledSection M W :=
  (compHom f.left Z.hom W.hom f.w M).app ⊤ (sectionPullbackLE f.left _ h s)

private lemma map_along (g : V ⟶ W) (f : W ⟶ Z) {U : Z.left.Opens}
    (h : ⊤ ≤ f.left ⁻¹ᵁ U) (h' : ⊤ ≤ (g ≫ f).left ⁻¹ᵁ U) (s : Γ((pb Z.hom).obj M, U)) :
    PulledSection.map M g (along M f h s) = along M (g ≫ f) h' s := by
  let N := (pb Z.hom).obj M
  have ha := compHom_assoc g.left f.left Z.hom (g.left ≫ f.left) W.hom V.hom
    rfl f.w (Over.w (g ≫ f)) g.w M
  rw [compHom_rfl] at ha
  have ht := congrArg (fun k => k.app ⊤ (sectionPullbackLE g.left ((pb f.left).obj N)
    (V := ⊤) (U := ⊤) le_top (sectionPullbackLE f.left N h s))) ha.symm
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    pullback_map_app_sectionPullbackLE] at ht
  exact ht.trans (congrArg ((compHom (g ≫ f).left Z.hom V.hom (g ≫ f).w M).app ⊤)
    (pullbackComp_hom_sectionPullbackLE g.left f.left N h (U := ⊤) le_top h' s))

private lemma map_comp (g : V ⟶ W) (f : W ⟶ Z) (s : PulledSection M Z) :
    PulledSection.map M g (PulledSection.map M f s) = PulledSection.map M (g ≫ f) s :=
  map_along M g f (U := ⊤) le_top le_top s

private lemma map_id (s : PulledSection M Z) : PulledSection.map M (𝟙 Z) s = s := by
  change (compHom (𝟙 Z.left) Z.hom Z.hom (Category.id_comp _) M).app ⊤
    (sectionPullbackLE (𝟙 Z.left) _ (U := ⊤) (V := ⊤) le_top s) = s
  rw [compHom_id_left, eqToHom_refl, Category.comp_id, sectionPullbackLE_self]
  exact sectionPullback_id _ _ _

private abbrev testOpen (Z : Over Y) (U : Z.left.Opens) : Over Y := Over.mk (U.ι ≫ Z.hom)

private def incl (Z : Over Y) (U : Z.left.Opens) : testOpen Z U ⟶ Z := Over.homMk U.ι rfl

private def incLE {U U' : Z.left.Opens} (h : U' ≤ U) : testOpen Z U' ⟶ testOpen Z U :=
  Over.homMk (Z.left.homOfLE h) (Z.left.homOfLE_ι_assoc h _)

private lemma incLE_incl {U U' : Z.left.Opens} (h : U' ≤ U) :
    incLE h ≫ incl Z U = incl Z U' := by
  ext1
  exact Z.left.homOfLE_ι h

private def openEquiv (Z : Over Y) (U : Z.left.Opens) :
    Γ((pb Z.hom).obj M, U) ≃ PulledSection M (testOpen Z U) :=
  Equiv.ofBijective (along M (incl Z U) (U := U) U.ι_preimage_self.ge) (by
    have hb := sectionPullbackLE_bijective_of_isOpenImmersion U.ι ((pb Z.hom).obj M)
      U.opensRange_ι.ge U.ι_preimage_self.ge U.ι_preimage_self
    have hi := ConcreteCategory.bijective_of_isIso
      ((compIso U.ι Z.hom (U.ι ≫ Z.hom) rfl M).hom.app ⊤)
    rw [compIso_hom] at hi
    exact hi.comp hb)

private lemma openEquiv_incl (U : Z.left.Opens) (s : PulledSection M Z) :
    openEquiv M Z U (((pb Z.hom).obj M).presheaf.map (homOfLE le_top).op s) =
      PulledSection.map M (incl Z U) s := by
  change along M (incl Z U) (U := U) U.ι_preimage_self.ge _ = _
  rw [along, sectionPullbackLE_restrict]
  rfl

private lemma along_congr {f f' : W ⟶ Z} (hf : f = f') {U : Z.left.Opens}
    (h : ⊤ ≤ f.left ⁻¹ᵁ U) (h' : ⊤ ≤ f'.left ⁻¹ᵁ U) (s : Γ((pb Z.hom).obj M, U)) :
    along M f h s = along M f' h' s := by subst f'; rfl

private lemma openEquiv_res {U U' : Z.left.Opens} (h : U' ≤ U) (s : Γ((pb Z.hom).obj M, U)) :
    openEquiv M Z U' (((pb Z.hom).obj M).presheaf.map (homOfLE h).op s) =
      PulledSection.map M (incLE h) (openEquiv M Z U s) := by
  have h' : ⊤ ≤ (incLE h ≫ incl Z U).left ⁻¹ᵁ U := by
    rw [incLE_incl]
    exact U'.ι_preimage_self.ge.trans (fun _ hx => h hx)
  change along M (incl Z U') _ _ = PulledSection.map M (incLE h) (along M (incl Z U) _ _)
  have h'' : ⊤ ≤ (incl Z U').left ⁻¹ᵁ U := U'.ι_preimage_self.ge.trans (fun _ hx => h hx)
  rw [map_along _ _ _ _ h', along_congr M (incLE_incl h) h' h'']
  unfold along
  rw [sectionPullbackLE_restrict]

private lemma section_ext (U : Y → Z.left.Opens) (hU : ⊤ ≤ iSup U)
    (s t : PulledSection M Z)
    (h : ∀ y, PulledSection.map M (incl Z (U y)) s = PulledSection.map M (incl Z (U y)) t) :
    s = t := by
  let N := (pb Z.hom).obj M
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩ U ⊤
    (fun _ => homOfLE le_top) hU s t fun y => ?_
  apply (openEquiv M Z (U y)).injective
  exact (openEquiv_incl M _ s).trans ((h y).trans (openEquiv_incl M _ t).symm)

private def overOpen (f : W ⟶ Z) (U : Z.left.Opens) :
    testOpen W (f.left ⁻¹ᵁ U) ⟶ testOpen Z U :=
  Over.homMk (f.left ∣_ U) (by
    change _ ≫ U.ι ≫ Z.hom = (f.left ⁻¹ᵁ U).ι ≫ W.hom
    rw [morphismRestrict_ι_assoc, Over.w])

private lemma overOpen_incl (f : W ⟶ Z) (U : Z.left.Opens) :
    overOpen f U ≫ incl Z U = incl W (f.left ⁻¹ᵁ U) ≫ f := by
  ext1
  exact morphismRestrict_ι f.left U

/-- A section on every framed test over `Z`, compatible under restriction to
any new frame, comes from a unique global section on `Z`. -/
private lemma descend (D : LineBundle Y) (Z : Over Y)
    (s : ∀ {W : Over Y}, (W ⟶ Z) → LineFrame D W → PulledSection M W)
    (hs : ∀ {W V : Over Y} (f : W ⟶ Z) (g : V ⟶ W) (e : LineFrame D W) (t : LineFrame D V),
      PulledSection.map M g (s f e) = s (g ≫ f) t) :
    ∃! a : PulledSection M Z, ∀ {W : Over Y} (f : W ⟶ Z) (e : LineFrame D W),
      PulledSection.map M f a = s f e := by
  let U (y : Y) := Z.hom ⁻¹ᵁ D.trivializingOpen y
  have hu (z : Z.left) : z ∈ U (Z.hom z) := D.mem_trivializingOpen _
  have hU : ⊤ ≤ iSup U := fun z _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨_, hu z⟩
  let e (y : Y) : LineFrame D (testOpen Z (U y)) := (localFrame D y).restrict
    (Over.homMk (Z.hom ∣_ D.trivializingOpen y) (morphismRestrict_ι Z.hom _))
  let N := (pb Z.hom).obj M
  let b (y : Y) : Γ(N, U y) := (openEquiv M Z (U y)).symm (s (incl Z (U y)) (e y))
  have hb (y : Y) : openEquiv M Z (U y) (b y) = s (incl Z (U y)) (e y) :=
    Equiv.apply_symm_apply _ _
  have hc : TopCat.Presheaf.IsCompatible N.presheaf U b := by
    intro i j
    change N.presheaf.map (homOfLE inf_le_left).op (b i) =
      N.presheaf.map (homOfLE inf_le_right).op (b j)
    apply (openEquiv M Z (U i ⊓ U j)).injective
    let t : LineFrame D (testOpen Z (U i ⊓ U j)) := (e i).restrict (incLE inf_le_left)
    rw [openEquiv_res, openEquiv_res, hb, hb, hs _ _ _ t, hs _ _ _ t, incLE_incl, incLE_incl]
  obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩ U ⊤
    (fun _ => homOfLE le_top) hU b hc
  have ha' (i : Y) : PulledSection.map M (incl Z (U i)) a = s (incl Z (U i)) (e i) :=
    (openEquiv_incl M (U i) a).symm.trans ((congrArg (openEquiv M Z (U i)) (ha i)).trans (hb i))
  refine ⟨a, ?_, fun a' ha'' => section_ext M U hU a' a fun i =>
    (ha'' (incl Z (U i)) (e i)).trans (ha' i).symm⟩
  intro W f d
  apply section_ext M (fun y => f.left ⁻¹ᵁ U y)
    (fun w _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨_, hu (f.left w)⟩)
  intro i
  let t := d.restrict (incl W (f.left ⁻¹ᵁ U i))
  rw [map_comp, ← overOpen_incl, ← map_comp, ha', hs _ _ _ t, hs _ _ _ t, overOpen_incl]

variable {C : Over Y} {δ : Dilation C} {I : Type u} {E : I → Y.Modules} {w : I → ℕ}
    (L : WeightedLinearization δ E w)

private abbrev summand (D : LineBundle Y) (E : I → Y.Modules) (w : I → ℕ) (i : I) :=
  tensorObj (E i) (tensorPow D.obj (w i))

private def contraction (e : LineFrame D Z) (M : Y.Modules) (n : ℕ) :
    PulledSection (tensorObj M (tensorPow D.obj n)) Z ≃ PulledSection M Z :=
  Equiv.ofBijective ((e.contract M n).hom.app ⊤) (ConcreteCategory.bijective_of_isIso _)

/-- Undo the contraction in the given frame to obtain a section of the twisted summand. -/
private def expand (x : TwistedPoint δ D Z) (i : I) (f : W ⟶ Z) (e : LineFrame D W) :
    PulledSection (summand D E w i) W :=
  (contraction e (E i) (w i)).symm (L.equiv W (x.coord f e) i)

private lemma contract_expand (x : TwistedPoint δ D Z) (i : I) (f : W ⟶ Z) (e : LineFrame D W) :
    (e.contract (E i) (w i)).hom.app ⊤ (expand L x i f e) = L.equiv W (x.coord f e) i :=
  (contraction e (E i) (w i)).apply_symm_apply _

private lemma expand_compatible (x : TwistedPoint δ D Z) (i : I) (f : W ⟶ Z) (g : V ⟶ W)
    (e : LineFrame D W) (t : LineFrame D V) :
    PulledSection.map (summand D E w i) g (expand L x i f e) = expand L x i (g ≫ f) t := by
  apply (ConcreteCategory.bijective_of_isIso ((t.contract (E i) (w i)).hom.app ⊤)).injective
  rw [contract_expand, LineFrame.contract_change (e.restrict g) t, LineFrame.contract_natural,
    contract_expand, ← L.natural, x.naturality, x.changeFrame _ (e.restrict g) t, L.homogeneous]

/-- Descend each coordinate using the line frames after every change of test. -/
private def sections (x : TwistedPoint δ D Z) (i : I) : PulledSection (summand D E w i) Z :=
  (descend _ D Z (expand L x i) (expand_compatible L x i)).exists.choose

private lemma sections_spec (x : TwistedPoint δ D Z) (i : I) (f : W ⟶ Z) (e : LineFrame D W) :
    PulledSection.map (summand D E w i) f (sections L x i) = expand L x i f e :=
  (descend _ D Z (expand L x i) (expand_compatible L x i)).exists.choose_spec f e

private lemma sections_unique (x : TwistedPoint δ D Z) (i : I)
    (s : PulledSection (summand D E w i) Z)
    (h : ∀ {W : Over Y} (f : W ⟶ Z) (e : LineFrame D W),
      PulledSection.map (summand D E w i) f s = expand L x i f e) : sections L x i = s :=
  (descend _ D Z (expand L x i) (expand_compatible L x i)).unique (sections_spec L x i) h

/-- Conversely, contract a family of sections in each frame to form a twisted point. -/
private def point (s : ∀ i, PulledSection (summand D E w i) Z) : TwistedPoint δ D Z where
  coord {W} f e := (L.equiv W).symm fun i =>
    (e.contract (E i) (w i)).hom.app ⊤ (PulledSection.map (summand D E w i) f (s i))
  naturality f e g := by
    apply (L.equiv _).injective
    funext i
    rw [L.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← LineFrame.contract_natural, map_comp]
  changeFrame f e e' := by
    apply (L.equiv _).injective
    funext i
    rw [L.homogeneous, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      LineFrame.contract_change e e']

private lemma point_coord (s : ∀ i, PulledSection (summand D E w i) Z) (f : W ⟶ Z)
    (e : LineFrame D W) (i : I) :
    L.equiv W ((point L s).coord f e) i =
      (e.contract (E i) (w i)).hom.app ⊤ (PulledSection.map (summand D E w i) f (s i)) := by
  simp only [point, Equiv.apply_symm_apply]

private def equiv (D : LineBundle Y) (Z : Over Y) :
    TwistedPoint δ D Z ≃ ∀ i, PulledSection (summand D E w i) Z where
  toFun := sections L
  invFun := point L
  left_inv x := by
    apply TwistedPoint.ext
    funext W f e
    apply (L.equiv W).injective
    funext i
    rw [point_coord, sections_spec L x i f e, contract_expand]
  right_inv s := by
    funext i
    apply sections_unique
    intro W f e
    apply (ConcreteCategory.bijective_of_isIso ((e.contract (E i) (w i)).hom.app ⊤)).injective
    rw [contract_expand, point_coord]

/-- The linear presentation on any scheme representing the scalar twist. -/
def presentation (T : LineTwist δ D) :
    LinearStructure T.bundle (fun i => tensorObj (E i) (tensorPow D.obj (w i))) where
  equiv Z := (T.points Z).trans (equiv L D Z)
  natural {Z W} f x i := by
    change sections L (T.points W (f ≫ x)) i = PulledSection.map (summand D E w i) f
      (sections L (T.points Z x) i)
    rw [T.points_natural]
    apply sections_unique
    intro V g e
    rw [map_comp, sections_spec L _ i (g ≫ f) e]
    rfl

/-- In every frame, contraction recovers the original homogeneous coordinates. -/
theorem compatible (T : LineTwist δ D) : L.Compatible T (presentation L T) := by
  intro Z e x i
  change (e.contract (E i) (w i)).hom.app ⊤ (sections L (T.points Z x) i) = _
  rw [← map_id (summand D E w i) (sections L (T.points Z x) i),
    sections_spec L _ i (𝟙 Z) e, contract_expand]
  rfl

end WeightedTwist

/-- The homogeneous coordinates of a twist are sections of the summands
weighted by the corresponding tensor powers of the twisting line. -/
theorem weightedTwist : WeightedTwistStatement.{u} := by
  intro Y C δ I E w L D T
  exact ⟨WeightedTwist.presentation L T, WeightedTwist.compatible L T⟩

end Langlands.Ngo.Hitchin
