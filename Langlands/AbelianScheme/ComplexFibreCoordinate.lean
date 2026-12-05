import Langlands.AbelianScheme.ComplexAppellHumbertStatement
import Langlands.AlgebraicGeometry.Modules.PullbackAffineSections
import Langlands.AlgebraicGeometry.Modules.PullbackFrameEvaluation
import Langlands.AlgebraicGeometry.Modules.StructureUnitScalars

/-! # Fibre values and exponential coordinates at complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
  Langlands.SchemeModule.RigidifiedModule

local notation "pb" => Scheme.Modules.pullback

section Generic

variable {X Y : Scheme.{u}}

/-- The canonical comparison `f^* 𝒪_Y ≅ 𝒪_X` sends the pullback of a function to its
image under the ring map of `f`. -/
lemma pullbackUnitIso_hom_app_sectionPullback (f : X ⟶ Y) (U : Y.Opens) (a : Γ(Y, U)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U) (sectionPullback f (structureModule Y) U a) =
      f.app U a := by
  have h := congrArg (fun φ => φ.app U a) (pullbackUnitAdjunction X Y f)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- The restricted form of `pullbackUnitIso_hom_app_sectionPullback`. -/
lemma pullbackUnitIso_hom_app_sectionPullbackLE (f : X ⟶ Y) {V : X.Opens} {U : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (a : Γ(Y, U)) :
    (pullbackUnitIso f).hom.app V (sectionPullbackLE f (structureModule Y) h a) =
      f.appLE U V h a := by
  rw [sectionPullbackLE]
  erw [PresheafOfModules.naturality_apply (pullbackUnitIso f).hom.val (homOfLE h).op]
  erw [pullbackUnitIso_hom_app_sectionPullback]
  rfl

/-- A frame of a module sheaf on an open subscheme, together with a section over the open
that the frame sends to one. -/
structure ModuleChart (M : X.Modules) where
  /-- The open subscheme. -/
  U : X.Opens
  /-- The frame of the pullback to the open subscheme. -/
  frame : (pb U.ι).obj M ≅ structureModule U
  /-- The generating section. -/
  gen : Γ(M, U)
  frame_gen : frame.hom.app (U.ι ⁻¹ᵁ U) (sectionPullback U.ι M U gen) =
    (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))

/-- Every point of a scheme lies in the open subscheme of a chart of a line bundle. -/
lemma exists_moduleChart (L : LineBundle X) (x : X) : ∃ C : ModuleChart L.obj, x ∈ C.U := by
  obtain ⟨U, hx, ⟨R⟩⟩ := L.property x
  let F : (pb U.ι).obj L.obj ≅ structureModule U :=
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.obj).symm ≪≫ R
  obtain ⟨g, hg⟩ := (sectionPullback_bijective_of_isOpenImmersion U.ι L.obj U
    (Scheme.Opens.opensRange_ι U).ge).2 (F.inv.app (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U)))
  refine ⟨⟨U, F, g, ?_⟩, hx⟩
  rw [hg]
  exact congrArg (fun φ => φ.app (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))) F.inv_hom_id

namespace ModuleChart

variable {M : X.Modules} (C : ModuleChart M)

/-- On an open inside the chart, every section is a function times the restricted
generator; the function corresponds to the frame value of the section. -/
lemma exists_eq_smul_gen {W : X.Opens} (hW : W ≤ C.U) (s : Γ(M, W)) :
    ∃ a : Γ(X, W), s = a • M.presheaf.map (homOfLE hW).op C.gen ∧
      C.U.ι.app W a = C.frame.hom.app (C.U.ι ⁻¹ᵁ W) (sectionPullback C.U.ι M W s) := by
  have := C.U.ι.isIso_app W (hW.trans (Scheme.Opens.opensRange_ι C.U).ge)
  let f : Γ(C.U.toScheme, C.U.ι ⁻¹ᵁ W) :=
    C.frame.hom.app (C.U.ι ⁻¹ᵁ W) (sectionPullback C.U.ι M W s)
  let a : Γ(X, W) := inv (C.U.ι.app W) f
  have ha : C.U.ι.app W a = f := by
    change (inv (C.U.ι.app W) ≫ C.U.ι.app W) f = f
    rw [IsIso.inv_hom_id]
    rfl
  refine ⟨a, ?_, ha⟩
  apply (sectionPullback_bijective_of_isOpenImmersion C.U.ι M W
    (hW.trans (Scheme.Opens.opensRange_ι C.U).ge)).1
  apply (ConcreteCategory.bijective_of_isIso (C.frame.hom.app (C.U.ι ⁻¹ᵁ W))).1
  change f = _
  rw [LinearMap.map_smulₛₗ, sectionPullback_restrict]
  erw [Scheme.Modules.Hom.app_smul]
  erw [PresheafOfModules.naturality_apply C.frame.hom.val]
  erw [C.frame_gen]
  have h1 : (ConcreteCategory.hom ((structureModule C.U).val.map
      ((TopologicalSpace.Opens.map C.U.ι.base).map (homOfLE hW)).op))
        (1 : Γ(C.U.toScheme, C.U.ι ⁻¹ᵁ C.U)) = (1 : Γ(C.U.toScheme, C.U.ι ⁻¹ᵁ W)) :=
    map_one (C.U.toScheme.ringCatSheaf.obj.map
      ((TopologicalSpace.Opens.map C.U.ι.base).map (homOfLE hW)).op).hom
  erw [h1]
  change f = C.U.ι.app W a * 1
  rw [mul_one, ha]

end ModuleChart

end Generic

section Fibre

variable {X : Scheme.{0}}

/-- Every open containing the image of the point of `Spec ℂ` pulls back to everything. -/
lemma top_le_preimage_of_mem (q : ComplexBase ⟶ X) {V : X.Opens}
    (h : q (IsLocalRing.closedPoint ℂ) ∈ V) : ⊤ ≤ q ⁻¹ᵁ V := by
  intro x _
  have : Subsingleton ComplexBase := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
  exact h

/-- The complex value, in a frame of the fibre at a complex point, of a section defined
near the point; it is zero when the section is not defined at the point. -/
def fibreValue {M : X.Modules} (q : ComplexBase ⟶ X)
    (Φ : (pb q).obj M ≅ structureModule ComplexBase) {V : X.Opens} (s : Γ(M, V)) : ℂ := by
  classical
  exact if h : ⊤ ≤ q ⁻¹ᵁ V then
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (show Γ(ComplexBase, ⊤) from Φ.hom.app ⊤ (sectionPullbackLE q M h s))
  else 0

variable {M : X.Modules}

lemma fibreValue_of_le (q : ComplexBase ⟶ X)
    (Φ : (pb q).obj M ≅ structureModule ComplexBase) {V : X.Opens} (s : Γ(M, V))
    (h : ⊤ ≤ q ⁻¹ᵁ V) :
    fibreValue q Φ s = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (show Γ(ComplexBase, ⊤) from Φ.hom.app ⊤ (sectionPullbackLE q M h s)) := by
  rw [fibreValue, dite_eq_left h]

/-- Changing the frame by an automorphism multiplies fibre values by its scalar. -/
lemma fibreValue_trans (q : ComplexBase ⟶ X)
    (Φ : (pb q).obj M ≅ structureModule ComplexBase)
    (θ : structureModule ComplexBase ≅ structureModule ComplexBase) {V : X.Opens}
    (s : Γ(M, V)) :
    fibreValue q (Φ ≪≫ θ) s = fibreValue q Φ s *
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (structureAutScalar θ : Γ(ComplexBase, ⊤)) := by
  by_cases h : ⊤ ≤ q ⁻¹ᵁ V
  · rw [fibreValue_of_le q _ s h, fibreValue_of_le q _ s h, Iso.trans_hom,
      Scheme.Modules.Hom.comp_app]
    erw [ConcreteCategory.comp_apply, structureAutScalar_hom_app]
    rw [show (homOfLE (le_top : (⊤ : ComplexBase.Opens) ≤ ⊤)).op = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    exact map_mul _ _ _
  · rw [fibreValue, dite_eq_right h, fibreValue, dite_eq_right h, zero_mul]

/-- Restricting the section does not change its fibre value. -/
lemma fibreValue_restrict (q : ComplexBase ⟶ X)
    (Φ : (pb q).obj M ≅ structureModule ComplexBase) {V W : X.Opens} (i : W ≤ V)
    (s : Γ(M, V)) (h : ⊤ ≤ q ⁻¹ᵁ W) :
    fibreValue q Φ (M.presheaf.map (homOfLE i).op s) = fibreValue q Φ s := by
  rw [fibreValue_of_le q _ _ h, fibreValue_of_le q _ _ (h.trans fun _ hx => i hx),
    sectionPullbackLE_restrict]

/-- The fibre value of a section in the frame obtained by evaluating a chart. -/
lemma fibreValue_evaluateFrame (C : ModuleChart M) (q' : ComplexBase ⟶ C.U)
    {q : ComplexBase ⟶ X} (hq : q' ≫ C.U.ι = q) {V : X.Opens} (s : Γ(M, V))
    (h : ⊤ ≤ q' ⁻¹ᵁ (C.U.ι ⁻¹ᵁ V)) :
    fibreValue q (evaluateFrame q' hq C.frame) s =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (q'.appLE (C.U.ι ⁻¹ᵁ V) ⊤ h
        (C.frame.hom.app (C.U.ι ⁻¹ᵁ V) (sectionPullback C.U.ι M V s))) := by
  subst hq
  rw [fibreValue_of_le _ _ s h]
  congr 1
  dsimp only
  have hc : compIso q' C.U.ι (q' ≫ C.U.ι) rfl M = (Scheme.Modules.pullbackComp q' C.U.ι).app M :=
    Iso.ext ((compIso_hom _ _ _ _ _).trans (compHom_rfl _ _ _))
  simp only [evaluateFrame, hc, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  erw [pullbackComp_inv_sectionPullbackLE q' C.U.ι M (le_refl _) h h s]
  rw [sectionPullbackLE_self]
  rw [pullback_map_app_sectionPullbackLE q' C.frame.hom h (sectionPullback C.U.ι M V s)]
  exact pullbackUnitIso_hom_app_sectionPullbackLE q' h _

end Fibre

section Coordinates

variable {A : AbelianScheme ComplexBase}

/-- The value of a local function at a complex point is its image under the ring map
of the point. -/
lemma complexLocalValue_eq_appLE (p : ComplexPoints A) (U : A.X.left.Opens)
    (a : Γ(A.X.left, U)) (h : ⊤ ≤ p.toMul.left ⁻¹ᵁ U) :
    complexLocalValue A p U a =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (p.toMul.left.appLE U ⊤ h a) := by
  have hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U := h (Set.mem_univ _)
  rw [complexLocalValue, dite_eq_left hp]
  change (stalkClosedPointIso (CommRingCat.of ℂ)).hom
      (p.toMul.left.stalkMap _ (A.X.left.presheaf.germ U _ hp a)) = _
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.germ_stalkMap, ConcreteCategory.comp_apply,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE h) _ (Set.mem_univ _)]
  exact ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom (CommRingCat.of ℂ))
    (p.toMul.left.appLE U ⊤ h a)

/-- `complexLocalValue_eq_appLE` for any morphism equal to the point. -/
lemma complexLocalValue_eq_appLE_of_eq (p : ComplexPoints A) {q : ComplexBase ⟶ A.X.left}
    (hp : p.toMul.left = q) (U : A.X.left.Opens) (a : Γ(A.X.left, U)) (h : ⊤ ≤ q ⁻¹ᵁ U) :
    complexLocalValue A p U a = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (q.appLE U ⊤ h a) := by
  subst hp
  exact complexLocalValue_eq_appLE p U a h

variable (u : ComplexExponential A) {L : LineBundle A.X.left} (c : ExponentialCoordinate u L)

/-- A chart computes coordinates: the coordinate of a section at an exponential preimage
of a point of the chart is its fibre value in the evaluated chart frame times the
coordinate of the generator. -/
theorem coord_eq_fibreValue_mul_coord_gen (C : ModuleChart L.obj) (w : Fin u.dimension → ℂ)
    (q' : ComplexBase ⟶ C.U) (hq : q' ≫ C.U.ι = (u.exp w).toMul.left) {V : A.X.left.Opens}
    (s : Γ(L.obj, V)) (hwV : u.expPoint w ∈ V) :
    c.coord V s w = fibreValue (u.exp w).toMul.left (evaluateFrame q' hq C.frame) s *
      c.coord C.U C.gen w := by
  have hwU : u.expPoint w ∈ C.U := by
    change (u.exp w).toMul.left (IsLocalRing.closedPoint ℂ) ∈ C.U
    rw [← hq]
    exact (q' (IsLocalRing.closedPoint ℂ)).2
  let W : A.X.left.Opens := V ⊓ C.U
  have hwW : u.expPoint w ∈ W := ⟨hwV, hwU⟩
  let s' := L.obj.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op s
  obtain ⟨a, hs', ha⟩ := C.exists_eq_smul_gen (inf_le_right : W ≤ C.U) s'
  have htop : ⊤ ≤ (u.exp w).toMul.left ⁻¹ᵁ W := top_le_preimage_of_mem _ hwW
  have htop' : ⊤ ≤ q' ⁻¹ᵁ (C.U.ι ⁻¹ᵁ W) := by
    intro x hx
    have := htop hx
    rw [← hq] at this
    exact this
  rw [← c.restrict V W inf_le_left s w hwW]
  change c.coord W s' w = _
  rw [hs', c.smul W a _ w hwW, c.restrict C.U W inf_le_right C.gen w hwW,
    ← fibreValue_restrict _ _ (inf_le_left : W ≤ V) s htop]
  congr 1
  rw [fibreValue_evaluateFrame C q' hq s' htop', ← ha,
    complexLocalValue_eq_appLE_of_eq _ hq.symm W a htop', Scheme.Hom.comp_appLE]
  rfl

variable {c} {F : ComplexIntegralAlternatingForm u.periodLattice} {α : u.periodLattice → ℂ}

lemma appellHumbertFactor_ne_zero (hc : c.IsAppellHumbert F α) (l : u.periodLattice)
    (z : Fin u.dimension → ℂ) : appellHumbertFactor F.realForm α l z ≠ 0 := by
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  intro h0
  have := hc.1 l
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- At every complex point some local section has nonzero coordinate at every
exponential preimage of the point. -/
lemma exists_coordSection (hc : c.IsAppellHumbert F α) (P : ComplexPoints A) :
    ∃ (V : A.X.left.Opens) (s : Γ(L.obj, V)),
      P.toMul.left (IsLocalRing.closedPoint ℂ) ∈ V ∧
        ∀ w, u.exp w = P → c.coord V s w ≠ 0 := by
  let _ : TopologicalSpace (ComplexPoints A) := complexPointTopology A
  obtain ⟨w₀, hw₀⟩ := u.quotient.surjective P
  obtain ⟨V, s, hV, hs⟩ := c.nondegenerate w₀
  refine ⟨V, s, hw₀ ▸ hV, fun w hw => ?_⟩
  have hl : w - w₀ ∈ u.periodLattice := by
    change u.exp (w - w₀) = 0
    rw [map_sub, hw, hw₀, sub_self]
  have hw' : w = w₀ + ((⟨w - w₀, hl⟩ : u.periodLattice) : Fin u.dimension → ℂ) := by
    simp
  rw [hw', hc.2 V s _ w₀ hV]
  exact mul_ne_zero (appellHumbertFactor_ne_zero u hc _ _) hs

/-- The chosen open of `exists_coordSection`. -/
def coordOpen (hc : c.IsAppellHumbert F α) (P : ComplexPoints A) : A.X.left.Opens :=
  (exists_coordSection u hc P).choose

/-- The chosen section of `exists_coordSection`. -/
def coordSection (hc : c.IsAppellHumbert F α) (P : ComplexPoints A) :
    Γ(L.obj, coordOpen u hc P) :=
  (exists_coordSection u hc P).choose_spec.choose

lemma mem_coordOpen (hc : c.IsAppellHumbert F α) (P : ComplexPoints A) :
    P.toMul.left (IsLocalRing.closedPoint ℂ) ∈ coordOpen u hc P :=
  (exists_coordSection u hc P).choose_spec.choose_spec.1

lemma coord_coordSection_ne_zero (hc : c.IsAppellHumbert F α) (w : Fin u.dimension → ℂ) :
    c.coord (coordOpen u hc (u.exp w)) (coordSection u hc (u.exp w)) w ≠ 0 :=
  (exists_coordSection u hc (u.exp w)).choose_spec.choose_spec.2 w rfl

/-- The coordinate at `w` of the vector of a frame `Φ` of the fibre of `L` at a complex
point: the coordinate of a section divided by its value in the frame. It is meaningful
when the point is `exp w`. -/
def frameCoord (hc : c.IsAppellHumbert F α) (w : Fin u.dimension → ℂ)
    (q : ComplexBase ⟶ A.X.left) (Φ : (pb q).obj L.obj ≅ structureModule ComplexBase) : ℂ :=
  c.coord (coordOpen u hc (u.exp w)) (coordSection u hc (u.exp w)) w /
    fibreValue q Φ (coordSection u hc (u.exp w))

/-- Frame coordinates follow the factor of automorphy. -/
theorem frameCoord_add_period (hc : c.IsAppellHumbert F α) (w : Fin u.dimension → ℂ)
    (l : u.periodLattice) (q : ComplexBase ⟶ A.X.left)
    (Φ : (pb q).obj L.obj ≅ structureModule ComplexBase) :
    frameCoord u hc (w + l) q Φ = appellHumbertFactor F.realForm α l w * frameCoord u hc w q Φ := by
  have he : u.exp (w + l) = u.exp w := by
    rw [map_add, show u.exp (l : Fin u.dimension → ℂ) = 0 from l.2, add_zero]
  unfold frameCoord
  rw [he, hc.2 _ _ l w (mem_coordOpen u hc (u.exp w)), mul_div_assoc]

/-- Changing the frame by an automorphism divides frame coordinates by its scalar. -/
theorem frameCoord_trans (hc : c.IsAppellHumbert F α) (w : Fin u.dimension → ℂ)
    (q : ComplexBase ⟶ A.X.left) (Φ : (pb q).obj L.obj ≅ structureModule ComplexBase)
    (θ : structureModule ComplexBase ≅ structureModule ComplexBase) :
    frameCoord u hc w q (Φ ≪≫ θ) = frameCoord u hc w q Φ /
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (structureAutScalar θ : Γ(ComplexBase, ⊤)) := by
  unfold frameCoord
  rw [fibreValue_trans, div_div]

/-- In the frame evaluated from a chart, frame coordinates are the coordinates of the
generator, which do not vanish. -/
theorem frameCoord_evaluateFrame (hc : c.IsAppellHumbert F α) (C : ModuleChart L.obj)
    (w : Fin u.dimension → ℂ) {q : ComplexBase ⟶ A.X.left} (q' : ComplexBase ⟶ C.U)
    (hq : q' ≫ C.U.ι = q) (hw : (u.exp w).toMul.left = q) :
    frameCoord u hc w q (evaluateFrame q' hq C.frame) = c.coord C.U C.gen w ∧
      c.coord C.U C.gen w ≠ 0 := by
  subst hw
  have h := coord_eq_fibreValue_mul_coord_gen u c C w q' hq (coordSection u hc (u.exp w))
    (mem_coordOpen u hc (u.exp w))
  have h0 := coord_coordSection_ne_zero u hc w
  rw [h] at h0
  refine ⟨?_, right_ne_zero_of_mul h0⟩
  unfold frameCoord
  rw [h, mul_div_cancel_left₀ _ (left_ne_zero_of_mul h0)]

/-- Every fibre of a line bundle at a complex point has a frame. -/
lemma nonempty_fibreFrame (q : ComplexBase ⟶ A.X.left) :
    Nonempty ((pb q).obj L.obj ≅ structureModule ComplexBase) := by
  obtain ⟨C, hC⟩ := exists_moduleChart L (q (IsLocalRing.closedPoint ℂ))
  have hr : Set.range q ⊆ Set.range C.U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have : Subsingleton ComplexBase := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact hC
  exact ⟨evaluateFrame (IsOpenImmersion.lift C.U.ι q hr) (IsOpenImmersion.lift_fac _ _ _) C.frame⟩

/-- Frame coordinates at the exponential preimages of the point do not vanish. -/
theorem frameCoord_ne_zero (hc : c.IsAppellHumbert F α) (w : Fin u.dimension → ℂ)
    {q : ComplexBase ⟶ A.X.left} (hw : (u.exp w).toMul.left = q)
    (Φ : (pb q).obj L.obj ≅ structureModule ComplexBase) : frameCoord u hc w q Φ ≠ 0 := by
  obtain ⟨C, hC⟩ := exists_moduleChart L (q (IsLocalRing.closedPoint ℂ))
  have hr : Set.range q ⊆ Set.range C.U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have : Subsingleton ComplexBase := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact hC
  let q' := IsOpenImmersion.lift C.U.ι q hr
  have hq : q' ≫ C.U.ι = q := IsOpenImmersion.lift_fac _ _ _
  let Ψ := evaluateFrame q' hq C.frame
  have hΦ : Φ = Ψ ≪≫ (Ψ.symm ≪≫ Φ) := by
    ext1
    simp
  rw [hΦ, frameCoord_trans]
  obtain ⟨h1, h2⟩ := frameCoord_evaluateFrame u hc C w q' hq hw
  rw [h1]
  refine div_ne_zero h2 ?_
  exact (Units.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.toMonoidHom
    (structureAutScalar (Ψ.symm ≪≫ Φ))).ne_zero

end Coordinates

end Langlands.AbelianScheme
