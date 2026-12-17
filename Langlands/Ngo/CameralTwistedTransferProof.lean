import Langlands.Ngo.CameralTwistedTransfer
import Langlands.Ngo.CameralRegularEvaluationProof
import Langlands.Ngo.CameralLocalLifts
import Langlands.Ngo.ToralTransferProof
import Langlands.GroupScheme.SemidirectProduct
import Langlands.GroupScheme.SubgroupFunctor.EtaleComparison

/-! # Transfer by restriction of cameral families -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v w z t

namespace Langlands.Ngo
namespace Cameral
namespace TwistedTransfer

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {τ : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} (l : IsFramedTransfer h A B δ τ ν)
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  (e : Evaluation A M) (e' : Evaluation B N)

/-- The equality of families is precisely the evaluation rule on every
further test, allowing any presentation of the pulled-back parameter. -/
private theorem family_iff {T : Over S} (c : T ⟶ B.base.bundle)
    (y : Over.mk c.left ⟶ ((baseChange ν.left).obj M).X) (z : Over.mk c.left ⟶ N.X) :
    e'.inFrames τ c z = transferFamilies l c (e.inFrames δ (c ≫ ν)
      (baseChangePointsEquiv ν.left M _ y)) ↔
    ∀ {U : Over S} (g : U ⟶ T) {d : U ⟶ B.base.bundle} (hg : g ≫ c = d) (p : Frame B τ d),
      e'.eval p.outer (overParameter g hg ≫ z) = e.eval (p.transfer l rfl).outer
        (baseChangePointsEquiv ν.left M _ (overParameter g hg ≫ y)) := by
  constructor
  · intro he U g d hg p
    subst d
    rw [baseChangePointsEquiv_naturality]
    exact congrArg (fun v : families B τ c => v.val U g p) he
  · intro he
    apply Subtype.ext
    funext U g p
    have eq := he g rfl p
    rw [baseChangePointsEquiv_naturality] at eq
    exact eq

/-- Regard a scheme over the endoscopic quotient as a test of its base. -/
private def test {V : Over S} (P : Over V.left) : Over.mk (P.hom ≫ V.hom) ⟶ V :=
  Over.homMk P.hom rfl

/-- A morphism realizes transfer on all points if it does so at the
universal section. -/
private theorem universal_iff (m : ((baseChange ν.left).obj M).X ⟶ N.X) :
    let P := ((baseChange ν.left).obj M).X
    let c := test (V := B.base.bundle) P
    e'.inFrames τ c m = transferFamilies l c (e.inFrames δ (c ≫ ν)
      (baseChangePointsEquiv ν.left M P (𝟙 P))) ↔
    ∀ {T : Over S} (d : T ⟶ B.base.bundle) (p : Frame B τ d)
      (y : Over.mk d.left ⟶ ((baseChange ν.left).obj M).X),
      e'.eval p.outer (y ≫ m) = e.eval (p.transfer l rfl).outer
        (baseChangePointsEquiv ν.left M _ y) := by
  intro P c
  refine (family_iff l e e' c (𝟙 P) m).trans ?_
  constructor
  · intro hat T d p y
    let g : T ⟶ Over.mk (P.hom ≫ B.base.bundle.hom) := Over.homMk y.left (by
      exact (Category.assoc y.left P.hom B.base.bundle.hom).symm.trans
        ((congrArg (· ≫ B.base.bundle.hom) (Over.w y)).trans (Over.w d)))
    have hg : g ≫ c = d := Over.OverMorphism.ext (Over.w y)
    have eq := hat g hg p
    erw [Category.comp_id] at eq
    exact eq
  · intro hat U g d hg p
    erw [Category.comp_id]
    exact hat d p (overParameter g hg)

private theorem exists_unique
    (he : (e.IsFixed ∧ e'.IsFixed) ∨ (e.IsRoot ∧ e'.IsRoot)) :
    ∃! m : (baseChange ν.left).obj M ⟶ N, MatchesTransfer l e e' m := by
  let P := ((baseChange ν.left).obj M).X
  let c := test (V := B.base.bundle) P
  let y := baseChangePointsEquiv ν.left M P (𝟙 P)
  have hinj {T : Over S} (d : T ⟶ B.base.bundle) : Function.Injective (e'.inFrames τ d) :=
    he.elim (fun eF => (eF.2 τ d).1) (fun eR => (eR.2 τ d).1)
  have hex : ∃ m : P ⟶ N.X, e'.inFrames τ c m =
      transferFamilies l c (e.inFrames δ (c ≫ ν) y) := by
    rcases he with hF | hR
    · exact (hF.2 τ c).2 _
    · change transferFamilies l c (e.inFrames δ (c ≫ ν) y) ∈ (e'.inFrames τ c).range
      rw [(hR.2 τ c).2]
      apply transferFamilies_mem
      rw [← (hR.1 δ (c ≫ ν)).2]
      exact ⟨y, rfl⟩
  obtain ⟨m, hm⟩ := hex
  have hat {T : Over S} (d : T ⟶ B.base.bundle) := (universal_iff l e e' m).mp hm d
  have hs {T : Over S} (d : T ⟶ B.base.bundle) (x : Over.mk d.left ⟶ P) :
      e'.inFrames τ d (x ≫ m) = transferFamilies l d (e.inFrames δ (d ≫ ν)
        (baseChangePointsEquiv ν.left M _ x)) := by
    apply (family_iff l e e' d x _).mpr
    intro U g d' hg p
    rw [← Category.assoc]
    exact hat d' p _
  have : IsMonHom m := by
    apply Semidirect.isMonHom_of_mul_comp
    intro Z x x'
    let d := test (V := B.base.bundle) Z
    apply hinj d
    refine (hs d (x * x')).trans ?_
    rw [map_mul (e'.inFrames τ d), hs d x, hs d x', map_mul, map_mul, map_mul]
  refine ⟨Grp.homMk m, hat, ?_⟩
  intro n hn
  exact Grp.hom_ext _ _ (hinj c (((universal_iff l e e' n.hom.hom).mpr hn).trans hm.symm))

section Regular

variable [Module.Free ℤ X] [Module.Finite ℤ X] [G.IsReduced]

/-- The ambient discriminant is a multiple of the endoscopic discriminant. -/
private theorem regular_split (k : Type u) [Field k] (h : IsRootSubdatum G H) :
    (transferBase k h).left ⁻¹ᵁ toralRegular k G ≤ toralRegular k H := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := finite_weylGroup G
  obtain ⟨F, hF⟩ := (complementaryRoots.{v,w,u,z,u} I J X Y G H h).2.1
  obtain ⟨i, _, _, _, hf⟩ := toralTransferFinite k X Y I J G H h
  obtain ⟨r, _, he⟩ := hf F hF
  change PrimeSpectrum.basicOpen (Subalgebra.inclusion i (rootDiscriminant k G)) ≤
    PrimeSpectrum.basicOpen (rootDiscriminant k H)
  rw [he, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul]
  exact le_trans inf_le_left inf_le_left

include l in
private theorem regular_of_frame {T : Over S} (c : T ⟶ B.base.bundle)
    (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤) (s : Q.F.obj (op T)) :
    c.left ⁻¹ᵁ B.regular = ⊤ := by
  obtain ⟨x, rfl⟩ := (B.base.chart (τ.map.app _ s)).surjective c
  rw [l.1, A.regular_chart, Over.comp_left, Category.assoc] at hc
  have hf : ((Over.pullback f).map (transferBase k h)).left ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ (transferBase k h).left := Limits.pullback.lift_fst _ _ _
  rw [hf, ← Category.assoc, Scheme.Hom.comp_preimage] at hc
  rw [B.regular_chart, ← top_le_iff, ← hc]
  exact fun _ ht => regular_split k h ht

end Regular

/-- Yoneda over a new base, with sections written on the original base. -/
private theorem isIso_of_points {V W : Scheme.{u}} {L R : GroupScheme V} (m : L ⟶ R)
    (c : W ⟶ V) (hm : ∀ Z : Over W,
      Function.Bijective (fun y : (Over.map c).obj Z ⟶ L.X => y ≫ m.hom.hom)) :
    IsIso ((baseChange c).map m) := by
  suffices h : IsIso ((baseChange c).map m).hom.hom by
    let i : (baseChange c).obj L ≅ (baseChange c).obj R :=
      Grp.mkIso' (asIso ((baseChange c).map m).hom.hom)
    change IsIso i.hom
    infer_instance
  apply isIso_of_yoneda_map_bijective
  intro Z
  apply ((baseChangePointsEquiv c R Z).bijective.of_comp_iff' _).mp
  have eq : (fun y : Z ⟶ ((baseChange c).obj L).X =>
      baseChangePointsEquiv c R Z (y ≫ ((baseChange c).map m).hom.hom)) =
      (fun y => baseChangePointsEquiv c L Z y ≫ m.hom.hom) :=
    funext (baseChangePointsEquiv_comp c m Z)
  rw [Function.comp_def, eq]
  exact (hm Z).comp (baseChangePointsEquiv c L Z).bijective

variable {l e e'} {m : (baseChange ν.left).obj M ⟶ N}

/-- On a test with a common frame and a lift, evaluation identifies the
map on sections with the identity on the same split torus. -/
private theorem bijective (hm : MatchesTransfer l e e' m) (he : e.Regular) (he' : e'.Regular)
    {T : Over S} (c : T ⟶ B.base.bundle) (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤)
    (hc' : c.left ⁻¹ᵁ B.regular = ⊤) (p : Frame B τ c) :
    Function.Bijective (fun y : Over.mk c.left ⟶ ((baseChange ν.left).obj M).X =>
      y ≫ m.hom.hom) := by
  apply ((he'.1 T c hc' p.outer).of_comp_iff' _).mp
  have eq : (fun y : Over.mk c.left ⟶ ((baseChange ν.left).obj M).X =>
      e'.eval p.outer (y ≫ m.hom.hom)) = (fun y => e.eval (p.transfer l rfl).outer
        (baseChangePointsEquiv ν.left M (Over.mk c.left) y)) := funext (hm c p)
  rw [Function.comp_def, eq]
  exact (he.1 T (c ≫ ν) hc (p.transfer l rfl).outer).comp
    (baseChangePointsEquiv ν.left M (Over.mk c.left)).bijective

private theorem isIso_of_frame (hm : MatchesTransfer l e e' m) (he : e.Regular)
    (he' : e'.Regular) {T : Over S} (c : T ⟶ B.base.bundle)
    (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤) (hc' : c.left ⁻¹ᵁ B.regular = ⊤)
    (p : Frame B τ c) : IsIso ((baseChange c.left).map m) := by
  apply isIso_of_points
  intro Z
  let g : (Over.map T.hom).obj Z ⟶ T := Over.homMk Z.hom rfl
  apply bijective hm he he' (g ≫ c) _ (B.regular_comp hc' g) (p.restrict g rfl)
  rw [Category.assoc]
  exact A.regular_comp hc g

variable [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  [G.IsReduced] [H.IsReduced]

open ToralTwist TorusIsomorphismLocus

/-- After choosing a common torsor frame, refine by an étale cover
carrying lifts of the endoscopic parameter. -/
private theorem isIso_of_section (h₀ : H.Base) (hk : GoodCharacteristic k h₀)
    (hm : MatchesTransfer l e e' m) (he : e.Regular) (he' : e'.Regular)
    {V : Scheme.{u}} {r : V ⟶ S} (c : Over.mk r ⟶ B.base.bundle)
    (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤) (s : Q.F.obj (op (Over.mk r))) :
    IsIso ((baseChange c.left).map m) := by
  have hc' := regular_of_frame l c hc s
  obtain ⟨𝒰, h𝒰⟩ := locally_frame_lift h₀ hk c hc'
  apply isIso_of_baseChange_etaleCover 𝒰
  intro i
  apply (isIso_comp_baseChange_iff c.left (𝒰.f i) m).mp
  let Z := Over.mk (𝒰.f i)
  let g : (Over.map r).obj Z ⟶ Over.mk r := Over.homMk (𝒰.f i) rfl
  let s' := Q.F.map g.op s
  obtain ⟨_, x⟩ := (h𝒰 i).some
  let q := Frame.ofLift (τ.map.app _ s') x
  let p : Frame B τ (g ≫ c) := ⟨s', q.x, q.covers⟩
  apply isIso_of_frame hm he he' (g ≫ c) _ (B.regular_comp hc' g) p
  rw [Category.assoc]
  exact A.regular_comp hc g

/-- Trivialize the common torsor on an étale cover of the test. -/
private theorem isIso_regular (h₀ : H.Base) (hk : GoodCharacteristic k h₀)
    (hm : MatchesTransfer l e e' m) (he : e.Regular) (he' : e'.Regular)
    {V : Scheme.{u}} (c : V ⟶ B.base.bundle.left) (hc : (c ≫ ν.left) ⁻¹ᵁ A.regular = ⊤) :
    IsIso ((baseChange c).map m) := by
  let r := c ≫ B.base.bundle.hom
  let d : Over.mk r ⟶ B.base.bundle := Over.homMk c rfl
  obtain ⟨𝒰, h𝒰⟩ := (Q.pullback r).locally_nonempty
  apply isIso_of_baseChange_etaleCover 𝒰
  intro i
  apply (isIso_comp_baseChange_iff c (𝒰.f i) m).mp
  let g : Over.mk (𝒰.f i ≫ r) ⟶ Over.mk r := Over.homMk (𝒰.f i) rfl
  apply isIso_of_section h₀ hk hm he he' (g ≫ d) _ (h𝒰 i).some
  rw [Category.assoc]
  exact A.regular_comp (c := d ≫ ν) hc g

end TwistedTransfer
end Cameral

/-- Transfer in both cameral models is determined by restriction on all
framed lifts and is invertible over the ambient regular semisimple open. -/
theorem cameralTwistedTransfer : CameralTwistedTransferStatement.{u,v,w,z,t} := by
  intro k _ I _ J _ X Y _ _ _ _ _ _ G H _ _ h g₀ h₀ hg hh S f D E C _ _ _ ρ σ Q a b θ φ
    A B δ τ ν l M N e e' he
  obtain ⟨m, hm, hu⟩ := Cameral.TwistedTransfer.exists_unique l e e' he
  have hG := cameralRegularEvaluation k G g₀ hg f ρ a A M e
    (he.imp And.left And.left)
  have hH := cameralRegularEvaluation k H h₀ hh f σ b B N e'
    (he.imp And.right And.right)
  exact ⟨m, hm, hu, fun c hc => Cameral.TwistedTransfer.isIso_regular h₀ hh hm hG hH c hc⟩

end Langlands.Ngo
