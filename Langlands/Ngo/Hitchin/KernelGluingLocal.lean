import Langlands.Ngo.Hitchin.KernelGluingFrame
import Langlands.Ngo.Hitchin.PicardDiscAffine
import Langlands.GroupScheme.Loop.IntegralityProof
import Langlands.GroupScheme.TorsorSectionPatchBaseChange

/-! # Local reductions of objects of the stack kernel on a disc -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

attribute [local instance] TwistBaseChange.action

section Generic
variable {S T : Scheme.{u}} (b : T ⟶ S)

/-- Base change of an action by translation through `φ` is translation through the
base change of `φ`. -/
theorem smul_pullback {G K : GroupScheme S} [ModObj G.X K.X] (φ : G.X ⟶ K.X)
    (hφ : ∀ {W : Over S} (g : W ⟶ G.X) (y : W ⟶ K.X), g • y = (g ≫ φ) * y)
    {W : Over T} (g : W ⟶ ((GroupScheme.baseChange b).obj G).X)
    (y : W ⟶ ((GroupScheme.baseChange b).obj K).X) :
    letI := TwistBaseChange.action b G K.X
    (g • (show W ⟶ (Over.pullback b).obj K.X from y) : W ⟶ (Over.pullback b).obj K.X) =
      (show W ⟶ ((GroupScheme.baseChange b).obj K).X from
        g ≫ (Over.pullback b).map φ) * y := by
  let _ := TwistBaseChange.action b G K.X
  apply (TwistBaseChange.point b K.X W).injective
  rw [TwistBaseChange.point_smul, hφ]
  change _ = baseChangePointsEquiv b K W ((show W ⟶ ((GroupScheme.baseChange b).obj K).X from
      g ≫ (Over.pullback b).map φ) * y)
  rw [map_mul]
  change _ = TwistBaseChange.point b K.X W (g ≫ (Over.pullback b).map φ) *
    baseChangePointsEquiv b K W y
  rw [TwistBaseChange.point_map]
  rfl

@[reassoc] lemma one_left_fst {W : Over T} (K : GroupScheme S) :
    (1 : W ⟶ ((GroupScheme.baseChange b).obj K).X).left ≫ pullback.fst K.X.hom b =
      W.hom ≫ b ≫ (1 : 𝟙_ (Over S) ⟶ K.X).left := by
  change (baseChangePointsEquiv b K W 1).left = _
  rw [map_one, Hom.one_def, Hom.one_def, Over.comp_left, Over.comp_left, Over.toUnit_left,
    Over.toUnit_left]
  change (W.hom ≫ b) ≫ _ = W.hom ≫ b ≫ 𝟙 S ≫ _
  rw [Category.id_comp, Category.assoc]

/-- Invertibility after pullback only depends on the morphism pulled back along. -/
lemma isIso_pullback_of_eq {b' : T ⟶ S} (h : b = b') {M N : Over S} (f : M ⟶ N)
    (hf : IsIso ((Over.pullback b).map f)) : IsIso ((Over.pullback b').map f) := by
  subst h
  exact hf

/-- A section of a base-changed group scheme is the unit once its first projection is. -/
lemma eq_one_of_fst {W : Over T} (K : GroupScheme S) (s : W ⟶ ((GroupScheme.baseChange b).obj K).X)
    (h : s.left ≫ pullback.fst K.X.hom b = W.hom ≫ b ≫ (1 : 𝟙_ (Over S) ⟶ K.X).left) : s = 1 := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [h, one_left_fst]
  · exact (Over.w s).trans (Over.w (1 : W ⟶ ((GroupScheme.baseChange b).obj K).X)).symm

@[reassoc] lemma inv_hom_hom {G G' : GroupScheme S} (e : G ≅ G') :
    e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 G'.X :=
  ((Grp.forget (Over S)).mapIso e).inv_hom_id

@[reassoc] lemma hom_inv_hom {G G' : GroupScheme S} (e : G ≅ G') :
    e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 G.X :=
  ((Grp.forget (Over S)).mapIso e).hom_inv_id

/-- A morphism of torsors after a change of group is a morphism of the original torsors. -/
def homOfChangeGroup {G G' : GroupScheme S} {P P' : FppfTorsor G} (c : G ≅ G')
    (e : FppfTorsor.Hom (P.changeGroup c) (P'.changeGroup c)) : FppfTorsor.Hom P P' :=
  ((P.changeGroupCancel c).symm ≫ (e.changeGroup c.symm : (P.changeGroup c).changeGroup c.symm ⟶
    (P'.changeGroup c).changeGroup c.symm) ≫ P'.changeGroupCancel c : P ⟶ P')

lemma homOfChangeGroup_hom {G G' : GroupScheme S} {P P' : FppfTorsor G} (c : G ≅ G')
    (e : FppfTorsor.Hom (P.changeGroup c) (P'.changeGroup c)) :
    (homOfChangeGroup c e).iso.hom = e.iso.hom := by
  change 𝟙 _ ≫ e.iso.hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Two equivariant maps from a torsor to a commutative group, acted on by translation
through `φ`, agree once they agree on one section over a test that detects sections
of the group. -/
theorem equivariant_ext {G K : GroupScheme S} [ModObj G.X K.X]
    (φ : G.X ⟶ K.X) (hφ : ∀ {W : Over S} (g : W ⟶ G.X) (y : W ⟶ K.X), g • y = (g ≫ φ) * y)
    (P : FppfTorsor G) (a₁ a₂ : P.EquivariantMap K.X) {U : Over S} (σ : U ⟶ P.X)
    (hσ : σ ≫ a₁.hom = σ ≫ a₂.hom)
    (hU : ∀ c₁ c₂ : 𝟙_ (Over S) ⟶ K.X, toUnit U ≫ c₁ = toUnit U ≫ c₂ → c₁ = c₂) :
    a₁ = a₂ := by
  let c : P.X ⟶ K.X := (a₁.hom)⁻¹ * a₂.hom
  have : EffectiveEpi (toUnit P.X).left := by
    change EffectiveEpi P.X.hom
    infer_instance
  obtain ⟨c₀, hc₀⟩ := CocycleTorsor.exists_desc (toUnit P.X) c (by
    intro W p₁ p₂ _
    obtain ⟨g, hg, -⟩ := P.simplyTransitive p₁ p₂
    simp only [c, MonObj.comp_mul, GrpObj.comp_inv]
    rw [← hg, a₁.equivariant, a₂.equivariant, hφ, hφ, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left])
  have h1 : c₀ = 1 := hU _ _ (by
    rw [MonObj.comp_one]
    have e := congrArg (σ ≫ ·) hc₀
    simp only [← Category.assoc, comp_toUnit] at e
    rw [e]
    simp only [c, MonObj.comp_mul, GrpObj.comp_inv, hσ, inv_mul_cancel])
  apply EquivariantMap.ext
  have e : c = 1 := by rw [← hc₀, h1, MonObj.comp_one]
  exact inv_mul_eq_one.mp e

end Generic

section Disc
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)}

/-- The projection from the family of curves over `Spec A` to the curve over the field. -/
abbrev famMap (X : Over (Spec (.of k))) (t : Spec (.of Ω) ⟶ Spec (.of k)) (A : CommAlgCat.{u} Ω) :
    (family (Over.mk (projection X (Over.mk t))) (discTest A)).left ⟶ (family X (Over.mk t)).left :=
  (family (Over.mk (projection X (Over.mk t))) (discTest A)).hom

variable (d : FormalDisc X t) (A : CommAlgCat.{u} Ω)

/-- The comparison of the two descriptions of a group on the disc is natural. -/
@[reassoc] theorem groupComparison_naturality {G G' : GroupScheme (family X (Over.mk t)).left}
    (a : G ⟶ G') :
    (GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
        ((GroupScheme.baseChange d.map).map a) ≫ (d.groupComparison A G').hom =
      (d.groupComparison A G).hom ≫
        (GroupScheme.baseChange (d.familyMap A)).map
          ((GroupScheme.baseChange (famMap X t A)).map a) := by
  simp only [FormalDisc.groupComparison, Iso.trans_hom, Iso.symm_hom]
  rw [Descent.pullbackComparison_naturality_assoc, Category.assoc, cancel_epi, Iso.eq_inv_comp,
    ← Descent.pullbackComparison_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

variable {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)

/-- Pairs on the disc with coefficients in `A`: a torsor under the restriction of `J`
with an equivariant map to the restriction of `H`. -/
abbrev DiscPairs :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  QuotientObject.Fiber ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
    ((Over.pullback (famMap X t A)).obj H.X) (Over.mk (d.familyMap A))

/-- Restriction of an object of the stack kernel over `Spec A` to the disc. -/
abbrev restrictDisc
    (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) :
    DiscPairs d A j :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  (QuotientObject.pullbackFunctor _ _ (d.familyMap A)).obj F

/-- On the disc the translation action is translation through the restriction of `j`. -/
theorem disc_smul {W : Over (discSpec (k := CommRingCat.of Ω) A).left}
    (g : W ⟶ ((GroupScheme.baseChange (d.familyMap A)).obj
      ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp)).X)
    (y : W ⟶ ((GroupScheme.baseChange (d.familyMap A)).obj
      ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp)).X) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    letI := TwistBaseChange.action (famMap X t A) J.toGrp H.X
    letI := TwistBaseChange.action (d.familyMap A)
      ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp) ((Over.pullback (famMap X t A)).obj H.X)
    (g • (show W ⟶ (Over.pullback (d.familyMap A)).obj ((Over.pullback (famMap X t A)).obj H.X)
      from y) : W ⟶ (Over.pullback (d.familyMap A)).obj ((Over.pullback (famMap X t A)).obj H.X)) =
      (show W ⟶ ((GroupScheme.baseChange (d.familyMap A)).obj
          ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp)).X from
        g ≫ (Over.pullback (d.familyMap A)).map
          ((Over.pullback (famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom)) * y := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  let := TwistBaseChange.action (famMap X t A) J.toGrp H.X
  let _ : ModObj ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp).X
      ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X :=
    TwistBaseChange.action (famMap X t A) J.toGrp H.X
  exact smul_pullback (d.familyMap A) (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
    (K := (GroupScheme.baseChange (famMap X t A)).obj H.toGrp)
    ((Over.pullback (famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom)
    (fun g y => smul_pullback (famMap X t A) (G := J.toGrp) (K := H.toGrp)
      (CommGroupScheme.groupHom j).hom.hom
      (fun g y => kernelAction_apply (Over.mk (projection X (Over.mk t))) j g y) g y) g y

/-- Invertibility of `j` on the punctured disc. -/
abbrev PuncturedIso : Prop :=
  IsIso ((Over.pullback ((puncture (k := CommRingCat.of Ω) A).left ≫
    (discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map)).map (CommGroupScheme.groupHom j).hom.hom)

theorem isIso_orbit_puncture (hP : PuncturedIso d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    IsIso ((Over.pullback ((puncture (k := CommRingCat.of Ω) A).left ≫
      (Over.mk (d.familyMap A)).hom)).map
      (orbit (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
        (Z := (Over.pullback (famMap X t A)).obj H.X)
        (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X))) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  rw [orbit_one (Over.mk (projection X (Over.mk t))) j (famMap X t A)]
  have e : ((puncture (k := CommRingCat.of Ω) A).left ≫ (Over.mk (d.familyMap A)).hom) ≫
      famMap X t A = (puncture (k := CommRingCat.of Ω) A).left ≫
        (discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map := by
    change ((puncture (k := CommRingCat.of Ω) A).left ≫ d.familyMap A) ≫ _ = _
    rw [Category.assoc, famMap, FormalDisc.familyMap_snd]
  replace hP := isIso_pullback_of_eq _ e.symm _ hP
  exact (NatIso.isIso_map_iff (Over.pullbackComp _ (famMap X t A)) _).mp hP

variable [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]

/-- The canonical frame of a pair on the disc: the section over the punctured disc that
the map of the pair sends to the unit. -/
def canonicalFrame (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    (puncturedSpec (k := CommRingCat.of Ω) A).left ⟶ R.P.X.left :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  (exists_canonical (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
    (Z := (Over.pullback (famMap X t A)).obj H.X)
    (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X) R
    (puncture (k := CommRingCat.of Ω) A).left (isIso_orbit_puncture d A j hP)).choose

theorem canonicalFrame_spec (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    IsCanonical (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
      (Z := (Over.pullback (famMap X t A)).obj H.X)
      (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X) R
      (puncture (k := CommRingCat.of Ω) A).left (canonicalFrame d A j hP R) :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  (exists_canonical (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
    (Z := (Over.pullback (famMap X t A)).obj H.X)
    (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X) R
    (puncture (k := CommRingCat.of Ω) A).left (isIso_orbit_puncture d A j hP)).choose_spec

/-- The canonical frame as a section over the punctured disc. -/
def frameHom (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    Over.mk (puncture (k := CommRingCat.of Ω) A).left ⟶ R.P.X :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  Over.homMk (canonicalFrame d A j hP R) (canonicalFrame_spec d A j hP R).1

/-- The map of a pair sends its canonical frame to the unit. -/
theorem frameHom_a (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    frameHom d A j hP R ≫ R.a.hom = (1 : Over.mk (puncture (k := CommRingCat.of Ω) A).left ⟶
      ((GroupScheme.baseChange (d.familyMap A)).obj
        ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp)).X) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  apply eq_one_of_fst (d.familyMap A) ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp)
  rw [Over.comp_left, Category.assoc]
  exact (canonicalFrame_spec d A j hP R).2

/-- The framed torsor on the disc of a pair with its canonical frame. -/
def discFramed (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    Framed (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  { P := R.P.changeGroup (d.groupComparison A J.toGrp).symm
    frame := frameHom d A j hP R }

omit [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom] in
/-- Transport of the change of group along the comparisons of the groups on the disc. -/
theorem comparison_map :
    (d.groupComparison A J.toGrp).hom.hom.hom ≫ (Over.pullback (d.familyMap A)).map
        ((Over.pullback (famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom) ≫
        (d.groupComparison A H.toGrp).inv.hom.hom =
      ((GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
        ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j))).hom.hom := by
  have e : (d.groupComparison A J.toGrp).hom ≫ (GroupScheme.baseChange (d.familyMap A)).map
        ((GroupScheme.baseChange (famMap X t A)).map (CommGroupScheme.groupHom j)) ≫
        (d.groupComparison A H.toGrp).inv =
      (GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
        ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j)) := by
    rw [← Category.assoc, Iso.comp_inv_eq, groupComparison_naturality]
  exact congrArg (fun f => f.hom.hom) e

variable [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]

/-- The map of a pair on the disc, as a map to the trivial torsor of the local group
of `H` along the local map. -/
def localAlong (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    Along ((GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
      ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j)))
      (R.P.changeGroup (d.groupComparison A J.toGrp).symm)
      (FppfTorsor.trivial (discGroup (k := CommRingCat.of Ω)
        ((GroupScheme.baseChange d.map).obj H.toGrp) A)) :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  { hom := R.a.hom ≫ (d.groupComparison A H.toGrp).inv.hom.hom
    equivariant := by
      intro W g p
      rw [FppfTorsor.changeGroup_smul, Iso.symm_inv, ← Category.assoc, R.a.equivariant]
      refine (congrArg (· ≫ (d.groupComparison A H.toGrp).inv.hom.hom)
        (disc_smul d A j _ _)).trans ?_
      rw [MonObj.mul_comp]
      simp only [Category.assoc]
      rw [comparison_map d A j]
      rfl }

omit [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom] in
theorem discFramed_frame (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    (discFramed d A j hP R).frame = frameHom d A j hP R := rfl

omit [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom] in
theorem localAlong_hom (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    (localAlong d A j R).hom = R.a.hom ≫ (d.groupComparison A H.toGrp).inv.hom.hom := rfl

/-- The map of a pair sends the canonical frame to the unit. -/
theorem frame_localAlong (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    (discFramed d A j hP R).frame ≫ (localAlong d A j R).hom =
      (ofLoop (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj H.toGrp)
        (A := A) 1).frame := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  rw [discFramed_frame, localAlong_hom, ← Category.assoc, frameHom_a, MonObj.one_comp]
  change _ = (loopEquiv (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj H.toGrp) A).symm 1
  rw [map_one]

/-- The local reduction of a pair lies in the kernel of the map to the local Picard
group of `H`. -/
theorem extendClass_discFramed [IsAffineHom ((GroupScheme.baseChange d.map).obj J.toGrp).X.hom]
    [IsAffineHom ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
    (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    extendClass (k := CommRingCat.of Ω) twistedTorsorStatement
      ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j)) A
      (Quotient.mk _ (discFramed d A j hP R)) =
      (Quotient.mk _ (ofLoop (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj H.toGrp)
        (A := A) 1) : Grassmannian (k := CommRingCat.of Ω)
          ((GroupScheme.baseChange d.map).obj H.toGrp) A) :=
  extendClass_eq _ _ ⟨localAlong d A j R, frame_localAlong d A j hP R⟩

omit [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]
  [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom] in
/-- Sections over the disc of the restriction of `H` are determined on the punctured
disc. -/
theorem unit_ext [IsAffineHom ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
    (c₁ c₂ : 𝟙_ (Over (discSpec (k := CommRingCat.of Ω) A).left) ⟶
      ((GroupScheme.baseChange (d.familyMap A)).obj
        ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp)).X)
    (h : toUnit (Over.mk (puncture (k := CommRingCat.of Ω) A).left) ≫ c₁ =
      toUnit (Over.mk (puncture (k := CommRingCat.of Ω) A).left) ≫ c₂) : c₁ = c₂ := by
  let G := (GroupScheme.baseChange d.map).obj H.toGrp
  let e := d.groupComparison A H.toGrp
  let D := (discSpec (k := CommRingCat.of Ω) A).left
  have key : toUnit (Over.mk (𝟙 D)) ≫ c₁ ≫ e.inv.hom.hom =
      toUnit (Over.mk (𝟙 D)) ≫ c₂ ≫ e.inv.hom.hom := by
    apply (positiveEquiv (k := CommRingCat.of Ω) G A).injective
    apply (integrality (k := CommRingCat.of Ω) G A).1
    rw [← restrict_positive (k := CommRingCat.of Ω), ← restrict_positive (k := CommRingCat.of Ω)]
    congr 1
    rw [← Category.assoc, ← Category.assoc, comp_toUnit, h, ← Category.assoc, ← Category.assoc,
      comp_toUnit]
  let u : 𝟙_ (Over D) ⟶ Over.mk (𝟙 D) := Over.homMk (𝟙 D) (Category.id_comp _)
  have h1 := congrArg (u ≫ · ≫ e.hom.hom.hom) key
  simpa only [Category.assoc, inv_hom_hom, Category.comp_id, ← Category.assoc u, comp_toUnit,
    toUnit_unit, Category.id_comp] using h1

omit [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]
  [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom] in
/-- Equivariant maps from the torsor of a pair on the disc to the restriction of `H` agree
once they agree on one section over the punctured disc. -/
theorem discMap_ext [IsAffineHom ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
    (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    ∀ (a₁ a₂ : R.P.EquivariantMap
      ((Over.pullback (Over.mk (d.familyMap A)).hom).obj ((Over.pullback (famMap X t A)).obj H.X)))
      (σ : Over.mk (puncture (k := CommRingCat.of Ω) A).left ⟶ R.P.X),
      σ ≫ a₁.hom = σ ≫ a₂.hom → a₁ = a₂ := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  intro a₁ a₂ σ hσ
  refine @equivariant_ext _
    ((GroupScheme.baseChange (Over.mk (d.familyMap A)).hom).obj
      ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp))
    ((GroupScheme.baseChange (Over.mk (d.familyMap A)).hom).obj
      ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp))
    (TwistBaseChange.action (Over.mk (d.familyMap A)).hom
      ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp) ((Over.pullback (famMap X t A)).obj H.X))
    ((Over.pullback (d.familyMap A)).map
      ((Over.pullback (famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom))
    ?_ R.P a₁ a₂ _ σ hσ (unit_ext d A)
  intro W g y
  exact disc_smul d A j g y

omit [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom] in
/-- Pairs on the disc whose framed torsors are related are isomorphic. -/
theorem nonempty_iso_of_rel [IsAffineHom ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
    (hP : PuncturedIso d A j) (R R' : DiscPairs d A j)
    (h : (discFramed d A j hP R).Rel (discFramed d A j hP R')) :
    Nonempty (R ≅ R') := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  obtain ⟨e, he⟩ := h
  rw [discFramed_frame, discFramed_frame] at he
  let E : FppfTorsor.Hom R.P R'.P := homOfChangeGroup (d.groupComparison A J.toGrp).symm e
  let a₁ : R.P.EquivariantMap _ :=
    ⟨E.iso.hom ≫ R'.a.hom, fun g x => by rw [← Category.assoc, E.equivariant, R'.a.equivariant, Category.assoc]⟩
  have hc : a₁ = R.a := discMap_ext d A j R a₁ R.a (frameHom d A j hP R) (by
    change frameHom d A j hP R ≫ E.iso.hom ≫ R'.a.hom = _
    rw [homOfChangeGroup_hom, ← Category.assoc, he, frameHom_a, frameHom_a])
  exact ⟨(Groupoid.isoEquivHom R R').symm ⟨E, congrArg EquivariantMap.hom hc⟩⟩

omit [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]
  [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom] in
theorem comparison_map' :
    (d.groupComparison A J.toGrp).inv.hom.hom ≫
        ((GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
          ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j))).hom.hom ≫
        (d.groupComparison A H.toGrp).hom.hom.hom =
      (Over.pullback (d.familyMap A)).map
        ((Over.pullback (famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom) := by
  have e : (d.groupComparison A J.toGrp).inv ≫
        (GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
          ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j)) ≫
        (d.groupComparison A H.toGrp).hom =
      (GroupScheme.baseChange (d.familyMap A)).map
        ((GroupScheme.baseChange (famMap X t A)).map (CommGroupScheme.groupHom j)) := by
    rw [groupComparison_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun f => f.hom.hom) e

omit [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom] in
/-- The pair on the disc of a torsor under the local group of `J` with a map, along the
local map, to the trivial torsor under the local group of `H`. -/
def pairOfAlong
    (P : FppfTorsor (discGroup (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A))
    (b : Along ((GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
      ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j))) P
      (FppfTorsor.trivial (discGroup (k := CommRingCat.of Ω)
        ((GroupScheme.baseChange d.map).obj H.toGrp) A))) :
    DiscPairs d A j :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  { P := P.changeGroup (d.groupComparison A J.toGrp)
    a := { hom := b.hom ≫ (d.groupComparison A H.toGrp).hom.hom.hom
           equivariant := by
             intro W g p
             rw [changeGroup_smul, ← Category.assoc, b.equivariant]
             refine Eq.trans ?_ (disc_smul d A j g _).symm
             change ((g ≫ (d.groupComparison A J.toGrp).inv.hom.hom ≫ _) * (p ≫ b.hom)) ≫ _ = _
             rw [MonObj.mul_comp]
             simp only [Category.assoc]
             rw [comparison_map' d A j] } }

omit [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom] in
theorem pairOfAlong_a_hom
    (P : FppfTorsor (discGroup (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A))
    (b : Along ((GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
      ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j))) P
      (FppfTorsor.trivial (discGroup (k := CommRingCat.of Ω)
        ((GroupScheme.baseChange d.map).obj H.toGrp) A))) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    (pairOfAlong d A j P b).a.hom = b.hom ≫ (d.groupComparison A H.toGrp).hom.hom.hom := rfl

omit [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom] in
/-- A section over the punctured disc that the map of a pair sends to the unit is the
canonical frame. -/
theorem frameHom_eq (hP : PuncturedIso d A j) (R : DiscPairs d A j) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    ∀ (s : Over.mk (puncture (k := CommRingCat.of Ω) A).left ⟶ R.P.X),
      s ≫ R.a.hom = (1 : Over.mk (puncture (k := CommRingCat.of Ω) A).left ⟶
        ((GroupScheme.baseChange (d.familyMap A)).obj
          ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp)).X) →
      frameHom d A j hP R = s := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  intro s hs
  apply Over.OverMorphism.ext
  refine canonical_unique (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
    (Z := (Over.pullback (famMap X t A)).obj H.X)
    (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X) R
    (puncture (k := CommRingCat.of Ω) A).left (isIso_orbit_puncture d A j hP)
    (canonicalFrame_spec d A j hP R) ⟨Over.w s, ?_⟩
  have h2 := congrArg (fun s => s.left ≫ pullback.fst _ (d.familyMap A)) hs
  simp only [Over.comp_left, Category.assoc] at h2
  exact h2.trans (one_left_fst (d.familyMap A) ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp))

/-- Every framed torsor on the disc in the kernel of the local map comes from a pair. -/
theorem exists_pair_of_extendClass
    [IsAffineHom ((GroupScheme.baseChange d.map).obj J.toGrp).X.hom]
    [IsAffineHom ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
    (hP : PuncturedIso d A j)
    (y : Framed (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A)
    (hy : extendClass (k := CommRingCat.of Ω) twistedTorsorStatement
      ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j)) A (Quotient.mk _ y) =
      (Quotient.mk _ (ofLoop (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj H.toGrp)
        (A := A) 1) : Grassmannian (k := CommRingCat.of Ω)
          ((GroupScheme.baseChange d.map).obj H.toGrp) A)) :
    ∃ R : DiscPairs d A j, (discFramed d A j hP R).Rel y := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  obtain ⟨y', hy'⟩ := Framed.extends_exists (k := CommRingCat.of Ω) twistedTorsorStatement
    ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j)) y
  rw [extendClass_eq _ _ hy'] at hy
  obtain ⟨e, he⟩ := Quotient.exact hy
  obtain ⟨i, hi⟩ := hy'
  let b : Along ((GroupScheme.baseChange (discSpec (k := CommRingCat.of Ω) A).hom).map
      ((GroupScheme.baseChange d.map).map (CommGroupScheme.groupHom j))) y.P
      (FppfTorsor.trivial (discGroup (k := CommRingCat.of Ω)
        ((GroupScheme.baseChange d.map).obj H.toGrp) A)) :=
    ⟨i.hom ≫ e.iso.hom, by
      intro W g p
      rw [← Category.assoc, i.equivariant, e.equivariant, Category.assoc]⟩
  refine ⟨pairOfAlong d A j y.P b, y.P.changeGroupCancel (d.groupComparison A J.toGrp), ?_⟩
  rw [discFramed_frame]
  change frameHom d A j hP (pairOfAlong d A j y.P b) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply frameHom_eq d A j hP
  rw [pairOfAlong_a_hom]
  change y.frame ≫ i.hom ≫ e.iso.hom ≫ (d.groupComparison A H.toGrp).hom.hom.hom = 1
  rw [← Category.assoc, hi, ← Category.assoc, he]
  change (loopEquiv (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj H.toGrp) A).symm 1
    ≫ _ = _
  rw [map_one, MonObj.one_comp]

omit [Flat ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom]
  [LocallyOfFinitePresentation ((GroupScheme.baseChange d.map).obj H.toGrp).X.hom] in
/-- The restriction of an object of the stack kernel, with its canonical frame, is a
local reduction of it. -/
theorem isDiscReduction_restrict (hP : PuncturedIso d A j)
    (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) :
    IsDiscReduction j F d (Quotient.mk _ (discFramed d A j hP (restrictDisc d A j F))) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  refine ⟨discFramed d A j hP (restrictDisc d A j F), ⟨𝟙 _, ?_⟩, rfl, ?_⟩
  · intro W g p
    rw [changeGroup_smul, Iso.symm_inv, Category.comp_id, Category.comp_id]
  · have h2 : canonicalFrame d A j hP (restrictDisc d A j F) ≫
        (restrictDisc d A j F).a.hom.left ≫ pullback.fst _ (d.familyMap A) =
        (puncture (k := CommRingCat.of Ω) A).left ≫ d.familyMap A ≫
          (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X).left :=
      (canonicalFrame_spec d A j hP (restrictDisc d A j F)).2
    rw [show (restrictDisc d A j F).a.hom.left ≫ pullback.fst _ (d.familyMap A) =
      pullback.fst _ _ ≫ F.a.hom.left from EquivariantMap.pullback_fst F.a (d.familyMap A)] at h2
    change canonicalFrame d A j hP (restrictDisc d A j F) ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, ← Category.assoc, ← Category.assoc, Category.assoc _ _ (F.a.hom.left),
      h2]
    simp only [Category.assoc]
    rw [one_left_fst, Hom.one_def, toUnit_unit, Category.id_comp]
    change _ ≫ d.familyMap A ≫ 𝟙 _ ≫ famMap X t A ≫ _ = _
    rw [Category.id_comp, FormalDisc.familyMap_snd_assoc]

end Disc

end Langlands.Ngo.Hitchin.KernelGluing
