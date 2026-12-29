import Langlands.Endoscopy.Classification.ProperSingleTrace
import Langlands.Endoscopy.Classification.ResidualGLTests

/-! # Determinant twists on the changing ordered factor -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u v w i g r o a l

namespace GeneralLinear

/-- Transport a block label across equality of the matrix sizes. -/
def atSize (L : ℕ → LocalGroup.{g}) {m n : ℕ} (e : m = n)
    (d : LocalGroup.Irr.{g,r} (L m)) : LocalGroup.Irr.{g,r} (L n) := by
  subst m
  exact d

/-- Transport the test in the same direction as the label. -/
def testAtSize (L : ℕ → LocalGroup.{g}) {m n : ℕ} (e : m = n) :
    SchwartzBruhat (L m).X ≃ₗ[ℂ] SchwartzBruhat (L n).X := by
  subst m
  exact LinearEquiv.refl ℂ _

theorem theta_twist (L : ℕ → LocalGroup.{g}) {m n : ℕ} (e : m = n)
    (d : LocalGroup.Irr.{g,r} (L m)) (c : LocalGroup.Irr.{g,r} (L n)) (χ : (L n).X →* ℂˣ)
    (hs : IsLocallyConstant fun z => (χ z : ℂ))
    (he : Nonempty (((L n).model (atSize L e d)).representation.Equiv
      (twist χ ((L n).model c).representation))) (f : SchwartzBruhat (L m).X) :
    (L m).theta d f = (L n).theta c (Character.weightedTest χ hs (testAtSize L e f)) := by
  subst m
  obtain ⟨E⟩ := he
  have ht := isAdmissible_of_equiv E d.property
  have h := Character.distribution_eq_of_equiv (L n).haar d.property ht E
  exact (LinearMap.congr_fun h f).trans
    (Character.distribution_twist_weightedTest (L n).haar _ c.property χ hs ht f)

end GeneralLinear

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x y : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {s : A (B.P x).I} {t : A (B.P y).I} {b : B.C.Block}

namespace GeneralLinear
variable (L : B.GeneralLinear) (b : B.C.Block)

abbrev BlockChart := GLTestChart.{u,v,w,g,l} B.C {b} (L.group (B.C.dim b)).X

/-- Equivalence of the chosen GL models for twists by conjugate self-dual
characters. The group and matrix coordinates are fixed at the original block. -/
def BlockTwists (G : BlockChart.{u,v,w,i,g,r,o,l} L b) : Prop :=
  ∀ η, ∀ hη : B.C.character η, (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
    Nonempty (((L.group (B.C.dim b)).model
      (atSize L.group (B.twist_dim η hη b) (L.rep (B.C.twist η b)))).representation.Equiv
        (twist (G.detTwist η) ((L.group (B.C.dim b)).model (L.rep b)).representation))

end GeneralLinear
namespace Transfers.FactorPair
open PacketTable.Transfers.Operators PacketTable.GeneralLinear
variable (A : D.FactorPair s t b)

def eta : B.C.U →* ℂˣ := match A with
  | .pos .. => (D.choice x s).pos.factor.eta
  | .neg .. => (D.choice x s).neg.factor.eta

theorem character : B.C.character A.eta := by
  cases A with
  | pos => exact (D.choice x s).pos.factor.isCharacter
  | neg => exact (D.choice x s).neg.factor.isCharacter

theorem selfDual : ∀ z, A.eta (B.C.conjugate z) = (A.eta z)⁻¹ := by
  cases A with
  | pos => exact (D.choice x s).pos.factor.selfDual
  | neg => exact (D.choice x s).neg.factor.selfDual

variable (T : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation)

theorem single : T.Single (B.C.twist A.eta b) := by
  refine ⟨A.one,?_⟩
  cases A with
  | pos _ _ _ h _ => exact h _
  | neg _ _ _ h _ => exact h _

variable {p : B.Presentation x} {C : SliceChart.{u,v,w,i,g,r,o,a} R p}
    (H : C.Single b) (G : BlockChart.{u,v,w,i,g,r,o,l} R.linear b)

/-- Move to block coordinates, multiply by the determinant character,
then return to the ambient GL product. -/
def weight : SchwartzBruhat T.glSpace →ₗ[ℂ] SchwartzBruhat C.glSpace :=
  let χ := G.detTwist A.eta
  let u : SchwartzBruhat (R.linear.group (B.C.dim b)).X →ₗ[ℂ]
      SchwartzBruhat (R.linear.group (B.C.dim b)).X :=
    { toFun := Character.weightedTest χ (G.smooth _ A.character)
      map_add' := by intro f g; ext z; exact mul_add _ _ _
      map_smul' := by intro c f; ext z; exact mul_left_comm _ _ _ }
  H.tests.symm.toLinearMap.comp (u.comp
    (((A.single T).tests.trans (testAtSize R.linear.group (B.twist_dim _ A.character b))).toLinearMap))

theorem theta_weight (hc : H.Normalized) (ht : (A.single T).Normalized)
    (hg : R.linear.BlockTwists b G) : T.theta = C.theta.comp (A.weight T H G) := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, (A.single T).theta ht, H.theta hc]
  let e := B.twist_dim _ A.character b
  let f' := testAtSize R.linear.group e ((A.single T).tests f)
  let w := Character.weightedTest (G.detTwist A.eta) (G.smooth _ A.character) f'
  have eq : H.tests (A.weight T H G f) = w := H.tests.apply_symm_apply w
  rw [eq]
  exact theta_twist R.linear.group e (R.linear.rep (B.C.twist A.eta b)) (R.linear.rep b)
    (G.detTwist A.eta) (G.smooth _ A.character) (hg _ A.character A.selfDual) _

end Transfers.FactorPair

namespace Transfers.Operators
variable {p : B.Presentation x} {C : SliceChart.{u,v,w,i,g,r,o,a} R p}
    {A : D.FactorPair s (project p.keep s) b}
    {T : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation}
    {Y : D.OrderedCuts x s} {Z : D.OrderedCuts p.residual (project p.keep s)}
    {H : C.Single b} {G : GeneralLinear.BlockChart.{u,v,w,i,g,r,o,l} R.linear b}

/-- Only a representation comparison at the block and the two Haar normalizations
are needed for the GL character step in ordered descent. -/
theorem PairOrbits.descent_of_twists (M : PairOrbits C A T Y Z (A.weight T H G))
    (hd : Y.Descent) (hy : Y.Realizes) (hz : Z.Realizes)
    (hc : H.Normalized) (ht : (A.single T).Normalized) (hg : R.linear.BlockTwists b G)
    (hs : p.Together s A.side) (lower : ∀ z : Key K, z.G.Smaller x.G → R.Compatible z)
    (top : (B.P x).family.centralRelations.mkQ s = 0 → A.key.G.degree = x.G.degree →
      ∃ N, R.Realizes A.presentation N) : FactorDescent.{u,v,w,i,g,r,o,a} R x s :=
  M.descent hd hy hz (A.theta_weight T H G hc ht hg) hs lower top

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
