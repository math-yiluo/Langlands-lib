import Langlands.Ngo.Hitchin.MarkingPoints

/-! # The map from the group at the mark to the kernel of forgetting -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace Langlands.Ngo.Hitchin.Framing

private theorem mul_frame {S : Scheme.{u}} (H : GroupScheme S)
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] {W : Over S}
    (x y : W ⟶ H.X) (D : ContractedProduct (trivial H) (trivial H)) :
    ∃ a : (trivial H ⟶ D.Q), (x * y) ≫ a.iso.hom = lift x y ≫ D.q := by
  let s : Over.mk (𝟙 S) ⟶ D.Q.X :=
    lift (1 : Over.mk (𝟙 S) ⟶ H.X) (1 : Over.mk (𝟙 S) ⟶ H.X) ≫ D.q
  refine ⟨D.Q.ofSection s, ?_⟩
  rw [FppfTorsor.comp_ofSection, mul_smul]
  have he : toUnit W ≫ s = lift (1 : W ⟶ H.X) (1 : W ⟶ H.X) ≫ D.q := by
    unfold s
    rw [← Category.assoc, comp_lift, MonObj.comp_one]
  rw [he]
  have hy := D.smul_right y (1 : W ⟶ H.X) (1 : W ⟶ H.X)
  have hx := D.smul_left x (1 : W ⟶ H.X) y
  have hy' : y • (lift (1 : W ⟶ H.X) (1 : W ⟶ H.X) ≫ D.q) = lift (1 : W ⟶ H.X) y ≫ D.q :=
    hy.symm.trans (congrArg (fun a : W ⟶ H.X => lift (1 : W ⟶ H.X) a ≫ D.q) (mul_one y))
  have hx' : x • (lift (1 : W ⟶ H.X) y ≫ D.q) = lift x y ≫ D.q :=
    hx.symm.trans (congrArg (fun a : W ⟶ H.X => lift a y ≫ D.q) (mul_one x))
  exact (congrArg (fun z : W ⟶ D.Q.X => x • z) hy').trans hx'

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J₀ : CommGroupScheme C.left} [Smooth J₀.X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p))
  (E : RigidifiedRepresentation X J₀ p x)

attribute [local instance] testSmooth
local notation "M" => markedGroup X J₀ p x
local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "J" => CommGroupScheme.toGrp (centralizer X J₀ p)

theorem point_mul {T : Over (Spec (.of Ω))} (g h : T ⟶ (M).X) :
    E.point (framedUnit X J₀ p x (g * h)) =
      E.point (framedUnit X J₀ p x g) * E.point (framedUnit X J₀ p x h) := by
  let F := framedUnit X J₀ p x g
  let L := framedUnit X J₀ p x h
  obtain ⟨D,_⟩ := E.product T F L
  refine Eq.trans ?_ (E.point_product F L D)
  apply (E.point_eq_iff _ _).mpr
  obtain ⟨a,ha⟩ := mul_frame (testCentralizer X J₀ p T).toGrp
    (frameEquiv X J₀ p x T g) (frameEquiv X J₀ p x T h) D
  refine Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨⟨a, ?_⟩⟩
  change frameEquiv X J₀ p x T (g * h) ≫ a.iso.hom = _
  rw [map_mul]
  exact ha

def Marks {f : E.group.toGrp ⟶ P.group.toGrp} (q : (M).toGrp ⟶ kernel f) : Prop :=
  ∀ (T : Over (Spec (.of Ω))) (g : T ⟶ (M).X),
    g ≫ q.hom.hom ≫ (kernelι f).hom.hom = E.point (framedUnit X J₀ p x g)

private theorem factor {B : Scheme.{u}} {L R S : GroupScheme B} (f : R ⟶ S)
    (m : L.X ⟶ R.X) [IsMonHom m] (hmf : m ≫ f.hom.hom = 1) :
    ∃ q : L ⟶ kernel f, q.hom.hom ≫ (kernelι f).hom.hom = m := by
  let a : L.X ⟶ (kernel f).X := (kernelPointsEquiv f L.X).symm ⟨m, hmf⟩
  have ha : a ≫ (kernelι f).hom.hom = m :=
    congrArg Subtype.val ((kernelPointsEquiv f L.X).apply_symm_apply ⟨m, hmf⟩)
  have : IsMonHom a := by
    apply Semidirect.isMonHom_of_mul_comp
    intro T g h
    apply (cancel_mono (kernelι f).hom.hom).mp
    rw [MonObj.mul_comp _ _ (kernelι f).hom.hom, Category.assoc, Category.assoc,
      Category.assoc, ha, MonObj.mul_comp]
  exact ⟨Grp.homMk a, ha⟩

private def frameMap : (M).X ⟶ E.group.X := E.point (framedUnit X J₀ p x (𝟙 (M).X))

private theorem frameMap_comp (T : Over (Spec (.of Ω))) (g : T ⟶ (M).X) :
    g ≫ frameMap E = E.point (framedUnit X J₀ p x g) := by
  refine (E.point_natural g (framedUnit X J₀ p x (𝟙 (M).X))).symm.trans ((E.point_eq_iff _ _).mpr ?_)
  simpa only [Category.comp_id] using framedUnit_restrict X J₀ p x g (𝟙 (M).X)

private theorem frameMap_monoid : IsMonHom (frameMap E) := by
  apply Semidirect.isMonHom_of_mul_comp
  intro T a b
  rw [frameMap_comp, frameMap_comp, frameMap_comp, point_mul E]

omit [Smooth J₀.X.hom] in
private theorem same_torsor {T : Over (Spec (.of Ω))} {f : E.group.toGrp ⟶ P.group.toGrp}
    (hf : Forgets P E f) (F L : rigidifiedFiber X J₀ p x T) (h : F.torsor = L.torsor) :
    E.point F ≫ f.hom.hom = E.point L ≫ f.hom.hom := by
  obtain ⟨G,⟨i⟩,ha⟩ := Forgets.compatible P E hf T F
  exact ha.trans (hf T L G (i.hom ≫ eqToHom h)).symm

private theorem frameMap_const {T : Over (Spec (.of Ω))} {f : E.group.toGrp ⟶ P.group.toGrp}
    (hf : Forgets P E f) (a b : T ⟶ (M).X) :
    (a ≫ frameMap E) ≫ f.hom.hom = (b ≫ frameMap E) ≫ f.hom.hom := by
  rw [frameMap_comp, frameMap_comp]
  exact same_torsor P E hf _ _ rfl

private theorem frameMap_forget {f : E.group.toGrp ⟶ P.group.toGrp} (hf : Forgets P E f) :
    frameMap E ≫ f.hom.hom = 1 := by
  have := frameMap_monoid E
  have h := frameMap_const P E hf (𝟙 (M).X) 1
  rwa [Category.id_comp, MonObj.one_comp, MonObj.one_comp] at h

theorem marking_hom {f : E.group.toGrp ⟶ P.group.toGrp} (hf : Forgets P E f) :
    ∃ q : (M).toGrp ⟶ kernel f, Marks P E q := by
  have := frameMap_monoid E
  obtain ⟨q,hq⟩ := factor (L := (M).toGrp) f (frameMap E) (frameMap_forget P E hf)
  exact ⟨q, fun T g => (congrArg (g ≫ ·) hq).trans (frameMap_comp E T g)⟩

private theorem lift_frame {T : Over (Spec (.of Ω))} (G : Bun Y J T)
    (s : Over.mk (𝟙 (family Y T).left) ⟶ G.X) :
    Nonempty (trivial (testCentralizer X J₀ p T).toGrp ⟶ (onFramedTest X J₀ p T).obj G) := by
  let e := (curveIso X p T).hom
  let A := (onFramedTest X J₀ p T).obj G
  let Z := Over.mk (𝟙 ((parameterTests X p).obj T).left)
  let r : Z ⟶ A.X := (G.pullbackPointsEquiv e.left Z).symm
    ((Over.homMk e.left (by simp [Z]) : (Over.map e.left).obj Z ⟶ Over.mk (𝟙 (family Y T).left)) ≫ s)
  exact ⟨FppfTorsor.ofSection (G := (testCentralizer X J₀ p T).toGrp) A r⟩

private theorem get_frame {T : Over (Spec (.of Ω))} (L : rigidifiedFiber X J₀ p x T)
    (a : trivial (testCentralizer X J₀ p T).toGrp ⟶ L.torsor) :
    ∃ g : T ⟶ (M).X, E.point (framedUnit X J₀ p x g) = E.point L := by
  let g := (frameEquiv X J₀ p x T).symm (L.frame ≫ a.iso.inv)
  refine ⟨g,(E.point_eq_iff _ _).mpr ?_⟩
  refine Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨⟨a,?_⟩⟩
  change frameEquiv X J₀ p x T g ≫ a.iso.hom = L.frame
  exact (congrArg (· ≫ a.iso.hom) ((frameEquiv X J₀ p x T).apply_symm_apply
    (L.frame ≫ a.iso.inv))).trans (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

theorem Marks.locallySurjective {f : E.group.toGrp ⟶ P.group.toGrp} (hf : Forgets P E f)
    {q : (M).toGrp ⟶ kernel f} (hq : Marks P E q) :
    CategoryTheory.Presheaf.IsLocallySurjective (Scheme.fppfTopology.over _)
      ((schemeYoneda _).map q.hom.hom) := by
  constructor
  intro T y
  let z : T ⟶ (kernel f).X := y.down
  obtain ⟨F,hF⟩ := E.point_surjective T (z ≫ (kernelι f).hom.hom)
  obtain ⟨G,⟨i⟩,hG⟩ := Forgets.compatible P E hf T F
  have h : P.point G = 1 := by
    rw [← hG,hF]
    exact (kernelPointsEquiv f T z).property
  have := centralizer_smooth X J₀ p
  refine P.cover_of_trivial G h _ ?_
  intro S b s
  obtain ⟨c⟩ := lift_frame (X := X) (J₀ := J₀) (p := p) ((Bun.restrict Y J b).obj G) s
  let L := (rigidifiedRestrict X J₀ p x b).obj F
  let a : trivial (testCentralizer X J₀ p S).toGrp ⟶ L.torsor :=
    c ≫ (restrictIso X J₀ p b G).inv ≫ (reindex J₀.toGrp ((parameterTests X p).map b)).map i.hom
  obtain ⟨g,hg⟩ := get_frame E L a
  refine ⟨ULift.up g, ULift.ext ?_⟩
  change g ≫ q.hom.hom = b ≫ z
  apply (cancel_mono (kernelι f).hom.hom).mp
  rw [Category.assoc, hq, hg, Category.assoc, ← hF]
  exact E.point_natural b F

end Langlands.Ngo.Hitchin.Framing
