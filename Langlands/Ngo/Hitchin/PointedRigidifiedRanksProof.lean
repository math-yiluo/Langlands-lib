import Langlands.Ngo.Hitchin.PointedRigidifiedRanks
import Langlands.Ngo.Hitchin.PointedCameralRankProof
import Langlands.Ngo.Hitchin.PicardDiscProductProof
import Langlands.Ngo.Hitchin.FixedTorusTangentProof
import Langlands.Ngo.Hitchin.RigidifiedFamilyRanksProof
import Langlands.Ngo.Hitchin.RigidifiedCurveChangeProof
import Langlands.Ngo.Hitchin.PointedCentralizerComparisonProof
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.Hitchin.ComponentRigidification

/-! # Projecting the regular mark and comparing the rigidified family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
universe u v w d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- The image of a regular mark under a comparison of parameters is
regular on all field fibres of the restricted original family. -/
theorem projectRegularMark {B₀ B : Scheme.{u}} {X₀ A₀ : Over B₀} {X A : Over B}
    {C₀ : Over X₀.left} {C : Over X.left} {a₀ : Parameter X₀ C₀ A₀}
    {a : Parameter X C A} {p : C.left ⟶ C₀.left} {q : X.left ⟶ X₀.left}
    {s : A.left ⟶ A₀.left} {u : (family X A).left ⟶ (family X₀ A₀).left}
    (h : ComparesParameters a₀ a p s u) (hp : p ≫ C₀.hom = C.hom ≫ q)
    (x : A ⟶ X) {Q : Scheme.{u}} (i : Q ⟶ A.left) (rs₀ : C₀.left.Opens)
    (hx : Set.range (mark X x) ⊆ (regularOpen X (p ⁻¹ᵁ rs₀) a : Set _)) :
    let S := Over.mk ((i ≫ s) ≫ A₀.hom)
    let P : S ⟶ A₀ := Over.homMk (i ≫ s) rfl
    ∃ y : S ⟶ X₀, y.left = i ≫ x.left ≫ q ∧
      ∀ (Ω : Type u) [Field Ω] (z : Spec (.of Ω) ⟶ Q),
        mark X₀ (restrictedMark P y z) (IsLocalRing.closedPoint Ω) ∈
          regularOpen X₀ rs₀ (testParameter X₀ a₀ (Over.mk (z ≫ P.left))) := by
  intro S P
  let m := i ≫ mark X x ≫ u
  have hm : m ≫ projection X₀ A₀ = i ≫ s := by
    simp only [m, Category.assoc, h.cartesian.w, mark_projection_assoc]
  have he : m ≫ (family X₀ A₀).hom = i ≫ x.left ≫ q := by
    have hu : u ≫ (family X₀ A₀).hom = (family X A).hom ≫ q := by
      rw [← Over.w a₀, ← Category.assoc, ← h.parameter_eq, Category.assoc,
        hp, ← Category.assoc, Over.w]
    have hx' : mark X x ≫ (family X A).hom = x.left := pullback.lift_snd _ _ _
    unfold m
    rw [Category.assoc, Category.assoc, hu, ← Category.assoc (mark X x), hx']
  have hw : (i ≫ x.left ≫ q) ≫ X₀.hom = S.hom := by
    change _ = (i ≫ s) ≫ A₀.hom
    rw [← he, Category.assoc, show (family X₀ A₀).hom ≫ X₀.hom =
      projection X₀ A₀ ≫ A₀.hom from (pullback.condition).symm, ← Category.assoc, hm]
  let y : S ⟶ X₀ := Over.homMk _ hw
  refine ⟨y, rfl, ?_⟩
  intro Ω _ z
  let T := Over.mk (z ≫ P.left)
  let f := testProjection A₀ T
  have hz : mark X₀ (restrictedMark P y z) ≫ ((Over.pullback X₀.hom).map f).left = z ≫ m := by
    apply (IsPullback.of_hasPullback A₀.hom X₀.hom).hom_ext
    · change _ ≫ projection X₀ A₀ = _ ≫ projection X₀ A₀
      rw [Category.assoc, (family_isPullback X₀ f).w, Category.assoc z, hm]
      exact mark_projection_assoc X₀ (restrictedMark P y z) f.left
    · change _ ≫ (family X₀ A₀).hom = _ ≫ (family X₀ A₀).hom
      rw [Category.assoc, Over.w, Category.assoc z, he]
      exact pullback.lift_snd _ _ _
  have hv : mark X₀ (restrictedMark P y z) ≫ (testParameter X₀ a₀ T).left =
      z ≫ i ≫ mark X x ≫ a.left ≫ p := by
    change _ ≫ ((Over.pullback X₀.hom).map f).left ≫ a₀.left = _
    rw [← Category.assoc, hz]
    simp only [m, Category.assoc, h.parameter_eq]
  change (mark X₀ (restrictedMark P y z) ≫ (testParameter X₀ a₀ T).left)
    (IsLocalRing.closedPoint Ω) ∈ rs₀
  rw [hv]
  exact hx ⟨i (z (IsLocalRing.closedPoint Ω)), rfl⟩

theorem pointedRigidifiedRanks : PointedRigidifiedRanksStatement.{u,v,w,d} := by
  intro prem proper k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hk Θ _ _ τ α B δ E W
    P _ _ _ s hs Jc σ h D e he hr J₀
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro π rs F σ₀ hπ hsm haf S e₀ B' Y _ f q hY a U Δ S' a' rs' π' σ' l hl
    x hπ' r R' L hmono V hV Q g
  let := latticeAction (cameralRepresentation α)
  intro haQ hinv p J Z y' S₀ i c
  let j := (Over.mapPullbackAdj f).counit.app S
  have hc : ComparesParameters a a' p j.left (changedFamilyMap hY j) := by
    dsimp only [a']
    rw [evaluation_changeRepresentation]
    exact changedParameter_compares hY j a
  obtain ⟨u₀, ⟨-, hu₀, -⟩, -⟩ := pointedCentralizerComparison _ _ X Y S S'
    (E.twistedBase D) _ _ a a' p _ _ hc rs rs' l hl π' x
  have hp : p ≫ (E.twistedBase D).hom = ((Over.pullback q).obj (E.twistedBase D)).hom ≫ q :=
    pullback.condition
  obtain ⟨y, hy, hreg⟩ := projectRegularMark hu₀ hp y' Q.ι rs
    (MarkedSplitCameralProof.pointed_value Y rs' a' π' x).2
  refine ⟨y, hy, hreg, ?_⟩
  intro I' _ b hv e' RQ G
  let iQ := testProjection Z (Over.mk Q.ι)
  obtain ⟨R₁, hR₁⟩ := rigidifiedParameterChange Y J (pointedParameter Y rs' a' π' x) y' RQ
    (Over.mk Q.ι)
  have hmark : y.left = (iQ ≫ y').left ≫ q := hy.trans (Category.assoc Q.ι y'.left q).symm
  obtain ⟨E', hE'⟩ := rigidifiedCurveChange hu₀ hp J₀ Q.ι (iQ ≫ y') y hmark R₁
  have hgroup : E'.group = G := hE'.trans hR₁
  refine ⟨⟨E', hgroup⟩, ?_⟩
  rw [← hgroup]
  intro d hd
  refine rigidifiedFamilyRanks X J₀ c i y E' d e' hd Δ hinv ?_
  intro Ω _ _ z
  let pair := L (R'.label (Q.ι (z (IsLocalRing.closedPoint Ω))))
  have : Finite (SemidirectProduct R.weylGroup Θ (weylAction α)) :=
    Finite.of_equiv (R.weylGroup × Θ) SemidirectProduct.equivProd.symm
  let : Fintype pair.2 := Fintype.ofFinite _
  have hvan : VanishingInvariants N pair := (haQ.1 _).mp (z (IsLocalRing.closedPoint Ω)).property
  have hf := (coinvariantFiniteness.{_,u,u} _ N (cameralRepresentation α) pair.2).1.mpr hvan
  have ht := fixedTorusTangent Ω b ((cameralRepresentation α).comp pair.2.subtype)
  have hfin := ht.1 hf
  have hur := ht.2.mpr (hv Ω z)
  have hh := pointedCameralRank.{u,v,w,d} picardDiscProduct prem proper k X β hk B E W P s hs
    (Jc := Jc) h D e he hr e₀ hY l hl x hmono V hV haQ hinv Ω z
  have hres := (hh.2 b).2 hfin hur
  refine ⟨hres.2.1, ?_, (hres.2.2.2.1 (restrictedMark i y z) (hreg Ω z)).1⟩
  let t := (z ≫ g) ≫ U.hom
  let z₀ : Over.mk t ⟶ U := Over.homMk (z ≫ g) rfl
  have hz : z₀.left = (z ≫ Q.ι) ≫ forgetToRegular Y rs' a' π' (fixedMark Y x S') ≫ l := by
    rw [Category.assoc]
    rfl
  obtain ⟨⟨A₁⟩, ht₁⟩ := pointedComponentBaseChange π rs a a' hc σ₀ hπ F l hl x hmono
    (z ≫ Q.ι) z₀ hz
  exact (sectionBound_of_component β hk E W s hs (Jc := Jc) e he h D (L := pair) A₁ ht₁
    (restrictedMark i y z) (hreg Ω z) b hfin hur).1

end Langlands.Ngo.Hitchin
