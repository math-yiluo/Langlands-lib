import Langlands.Ngo.Hitchin.PointedCameralRank
import Langlands.Ngo.Hitchin.PointedComponentBaseChangeProof
import Langlands.Ngo.Hitchin.ParameterBaseChangeProof
import Langlands.Ngo.Hitchin.FixedTorusCoinvariantsProof
import Langlands.Ngo.Hitchin.CoinvariantFinitenessProof
import Langlands.Ngo.Hitchin.TameComponentDiscsProof
import Langlands.Ngo.Hitchin.MarkedComponentPicardRankProof
import Langlands.Ngo.Hitchin.RegularFramingRankProof

/-! # Pointed ranks from the geometric monodromy label -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
universe u v w d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

theorem pointedCameralRank : PointedCameralRankStatement.{u,v,w,d} := by
  intro product prem proper k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hk Θ _ _ τ α B δ E W
    P _ _ _ s hs Jc σ h D e he hr J₀
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro π rs F σ₀ hπ hsm haf S e₀ B' Y _ f q hY a U Δ S' a' rs' π' σ' l hl
    x hπ' r R' L hmono V hV Q g
  let := latticeAction (cameralRepresentation α)
  intro haQ hinv Ω _ _ z p t Xz Jz pair m
  refine ⟨(hV Ω (z ≫ g)).mp (z (IsLocalRing.closedPoint Ω)).property, ?_⟩
  intro I' _ _ b T
  have hvanish : VanishingInvariants N pair :=
    (haQ.1 _).mp (z (IsLocalRing.closedPoint Ω)).property
  have hfinite := (coinvariantFiniteness.{_,u,u} _ N (cameralRepresentation α) pair.2).1.mpr hvanish
  refine ⟨(fixedTorusCoinvariants Ω b _ hfinite).2, ?_⟩
  intro hf hur
  let i := (Over.mapPullbackAdj f).counit.app S
  have hc : ComparesParameters a a' (pullback.fst (E.twistedBase D).hom q) i.left
      (changedFamilyMap hY i) := by
    dsimp only [a']
    rw [evaluation_changeRepresentation]
    exact changedParameter_compares hY i a
  let z₀ : Over.mk t ⟶ U := Over.homMk (z ≫ g) rfl
  have hz : z₀.left = (z ≫ Q.ι) ≫ forgetToRegular Y rs' a' π' (fixedMark Y x S') ≫ l := by
    rw [Category.assoc]
    rfl
  have label : ∃ (y : Spec (.of Ω) ⟶ (E.twistedSpace D).left) (r₀ : Spec (.of Ω) ⟶ P.left),
      Nonempty (SplitComponent X π F σ₀ hπ p y r₀ pair) ∧ Set.range (y ≫ π.left) ⊆ rs := by
    obtain ⟨ha, ht⟩ := pointedComponentBaseChange π rs a a' hc σ₀ hπ F l hl x
      hmono (z ≫ Q.ι) z₀ hz
    exact ⟨_, _, ha, ht⟩
  obtain ⟨y₀, r₀, ⟨A⟩, ht⟩ := label
  have hreg := FramedFibre.regularOpen_special_nonempty rs a (z ≫ g)
  obtain ⟨Fr⟩ := AdaptedFrames.nonempty_of_curve X t rs p D hreg
  let ev := Fr.evaluation s E D e h he cameralDilation twistedTorusChart hs W
  have hev : ev.RespectsDeck α F σ₀ hπ :=
    Fr.evaluation_respectsDeck s E D e h he cameralDilation twistedTorusChart hs W
  have comp := tameComponentDiscs.{u,v,w,d} k X β hk B E W P s hs e he h D Ω t p hr hreg Fr
  have rank := @markedComponentPicardRank.{u,v,w,d} prem proper k _ X _ _ _ I _ M N _ _ _ _ _ _
    R _ β hk Θ _ _ τ α B δ E W P _ _ s hs Jc σ h D hsm haf S a
    Q.toScheme g hinv Ω _ _ z ev hev y₀ r₀ pair A
  obtain ⟨hcurve, G, hafG, hsmG, E', hE⟩ := comp.2 y₀ r₀ pair A ht
  let C := PowerCoordinates.canonical G I'
  let C' := PowerCoordinates.canonical (PowerCoordinates.power G I') pair.2
  let j := A.fixedMap α E' C b C' hev
  have facts := hE I' b
  have hn := facts.2.2.2.2.2.2.1
  have hd := facts.2.2.2.2.2.2.2.1
  have hr := rank E' C b C' hcurve hn hf hur hd (product k X Ω t j)
  obtain ⟨hδ, hm, hrank, hiff, ⟨_, _, hmodels⟩, hsum⟩ := hr
  have hm' : globalDefect Xz j hδ = m := hm
  refine ⟨⟨_, j, hd, (globalDefect_eq_iff hδ m).mp hm'⟩, hm' ▸ hrank, hiff, ?_, hm' ▸ hsum⟩
  obtain ⟨L₀, _, _⟩ := hrank
  obtain ⟨_, _, _, _⟩ := toralTwistCover k R β hk X.hom τ α B
  have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
  have : Surjective π.left := twistedMap_surjective E.cover_equivariant D
  let H₀ := cameralLineChart s e he E h cameralDilation twistedTorusChart hs W D
  intro y hy
  have fac := regularFramingRank k Ω X H₀ p y hy
  refine ⟨fac.1, ?_⟩
  intro R'' n
  have hproj := ((hmodels L₀).2.choose_spec.2 y hy R'').1
  exact (hiff n).trans ((fac.2 L₀ R'' hproj).2 n)

end Langlands.Ngo.Hitchin
