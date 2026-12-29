import Langlands.Endoscopy.Classification.ProperPairCharts
import Langlands.Endoscopy.Classification.ResidualLeviOrbits

/-! # The two GL tests in ordered descent -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x y : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {s : A (B.P x).I} {t : A (B.P y).I} {b : B.C.Block}

namespace Side
variable {M : Multiset B.C.Block} (L : B.Side y M)

def along {z : Key K} (e : L.key = z) (ρ : Distribution (B.group L.key).X) :
    Distribution (B.group z).X := e ▸ ρ

theorem along_apply {z : Key K} (e : L.key = z) (ρ : Distribution (B.group L.key).X)
    (h : B.S.ConnectedTest (B.P z).group) :
    L.along e ρ h.val = ρ (L.atKey rfl (L.fromKey e h)).val := by
  subst z
  rw [L.atKey_fromKey]
  rfl

end Side
namespace Transfers
namespace Operators.SliceChart
variable {p : B.Presentation x} (C : SliceChart.{u,v,w,i,g,r,o,a} R p)

abbrev glSpace := (p.proper C.hp).GLProduct R.linear

def theta : Distribution C.glSpace :=
  letI := C.nonarch
  letI := C.countable
  letI := C.gl
  C.chart.inducingCharacter

/-- First evaluate the constant term against the residual distribution. -/
def glTest (ρ : Distribution (B.group p.residual).X) (f : B.S.Test (B.P x).group) :
    SchwartzBruhat C.glSpace :=
  letI := C.nonarch
  letI := C.countable
  letI := C.gl
  Distribution.partialApplySnd ρ (C.chart.coords.constant f)

theorem theta_glTest (ρ : Distribution (B.group p.residual).X) (f : B.S.Test (B.P x).group) :
    C.theta (C.glTest ρ f) = ρ (C.descend f) := by
  let := C.nonarch
  let := C.countable
  let := C.gl
  exact Distribution.tensor_fubini C.theta ρ (C.chart.coords.constant f)

theorem theta_connected {M : Multiset B.C.Block} (L : B.Side y M) (e : L.key = p.residual)
    (ρ : Distribution (B.group L.key).X) (h : B.S.ConnectedTest (B.P x).group) :
    C.theta (C.glTest (L.along e ρ) h.val) = ρ (L.atKey rfl (L.fromKey e (C.slice h))).val :=
  (C.theta_glTest _ _).trans (L.along_apply e ρ (C.slice h))

theorem supported {δ : ZMod 2} (hs : p.Together s δ) {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) s f) :
    B.S.Support (B.P p.residual) (project p.keep s) (C.descend f) := by
  let := C.nonarch
  let := C.countable
  let := C.gl
  exact C.chart.supported (s := project p.keep s) (hs.support_pad C.hp hf)

end Operators.SliceChart
namespace FactorPair
open PacketTable.Transfers.Operators OrderedCuts
variable (A : D.FactorPair s t b)

/-- Evaluate an orbital distribution of the ordered residual factors on
one fixed test and one variable test, then take the GL test on the latter side. -/
def glTest : (T : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation) → (D.E x s).Tests →
    Distribution ((B.group (D.choice y t).pos.key).X × (B.group (D.choice y t).neg.key).X) →
    SchwartzBruhat T.glSpace := match A with
  | .pos _ _ e _ k => fun T h ρ =>
    let u := Side.carry.{u,v,w,i,g,r,o} (D.choice x s).neg (D.choice y t).neg k h.2
    let ν := ρ.comp (SchwartzBruhat.tensorBilinear.flip ((D.choice y t).neg.atKey rfl u).val)
    T.glTest ((D.choice y t).pos.along e ν) (left h)
  | .neg _ _ e _ k => fun T h ρ =>
    let u := Side.carry.{u,v,w,i,g,r,o} (D.choice x s).pos (D.choice y t).pos k h.1
    let ν := ρ.comp (SchwartzBruhat.tensorBilinear ((D.choice y t).pos.atKey rfl u).val)
    T.glTest ((D.choice y t).neg.along e ν) (right h)

theorem theta_glTest (T : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation) (h : (D.E x s).Tests)
    (ρ : Distribution ((B.group (D.choice y t).pos.key).X × (B.group (D.choice y t).neg.key).X)) :
    T.theta (A.glTest T h ρ) = ρ (pair (A.send T h)) := by
  cases A with
  | pos q _ e _ k =>
    let u := Side.carry.{u,v,w,i,g,r,o} (D.choice x s).neg (D.choice y t).neg k h.2
    let ν := ρ.comp (SchwartzBruhat.tensorBilinear.flip ((D.choice y t).neg.atKey rfl u).val)
    exact T.theta_connected _ e ν ((D.choice x s).pos.atKey rfl h.1)
  | neg q _ e _ k =>
    let u := Side.carry.{u,v,w,i,g,r,o} (D.choice x s).pos (D.choice y t).pos k h.1
    let ν := ρ.comp (SchwartzBruhat.tensorBilinear ((D.choice y t).pos.atKey rfl u).val)
    exact T.theta_connected _ e ν ((D.choice x s).neg.atKey rfl h.2)

end FactorPair
namespace Operators
open OrderedCuts CoTempered.OrderedResidual
variable {p : B.Presentation x}
    (C : SliceChart.{u,v,w,i,g,r,o,a} R p) (A : D.FactorPair s (project p.keep s) b)
    (T : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation)
    (Y : D.OrderedCuts x s) (Z : D.OrderedCuts p.residual (project p.keep s))
    (twist : SchwartzBruhat T.glSpace →ₗ[ℂ] SchwartzBruhat C.glSpace)

/-- Product formulas on the GL rows required at a lower regular parameter.
The index set of these rows can depend on that parameter. -/
structure PairOrbits where
  cut : Y.P
  weyl : Y.rows.Weyl cut
  I : Z.groupOrbits.Regular → Type g
  gl : ∀ δ, I δ → Distribution C.glSpace
  detects : ∀ δ, Detected (gl δ) C.theta
  regular : ∀ δ, I δ → (Y.leviOrbits cut weyl).Regular
  ambient : ∀ δ j f, B.S.Support (B.P x) s f →
    (Y.ambient.cut cut).leviGroup.orbital ((Y.leviOrbits cut weyl).source (regular δ j))
      ((Y.ambient.cut cut).constant f) = gl δ j (C.glTest (source Z δ) f)
  factors : ∀ δ j h, (Y.leviOrbits cut weyl).target (regular δ j)
    (Y.constants (Y.rows.target cut weyl) h) =
      gl δ j (twist (A.glTest T h (Z.groupOrbits.target δ)))

namespace PairOrbits
variable {C A T Y Z twist} (M : PairOrbits C A T Y Z twist)

include M in
/-- The same finite linear combination of upper orbitals computes both
Levi rows. Detection therefore gives the comparison of inducing traces. -/
theorem compare (hd : Y.Descent) (δ : Z.groupOrbits.Regular)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f) {h : (D.E x s).Tests}
    (hm : Y.groupOrbits.Matches f (pair h)) :
    C.theta (C.glTest (source Z δ) f) = C.theta (twist (A.glTest T h (Z.groupOrbits.target δ))) := by
  rw [← sub_eq_zero,← map_sub]
  apply M.detects δ
  intro j
  obtain ⟨c,hc,kc⟩ := hd M.cut M.weyl (M.regular δ j)
  rw [map_sub,sub_eq_zero,← M.ambient δ j f hf,← M.factors δ j h,hc f hf,kc h]
  exact congrArg c.sum (funext fun γ => funext fun a => congrArg (a * ·) (hm γ))

include M in
theorem matching (hd : Y.Descent) (hy : Y.Realizes) (hz : Z.Realizes)
    (ht : T.theta = C.theta.comp twist) (hs : p.Together s A.side)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f) {h : (D.E x s).Tests}
    (hm : (D.E x s).Matches f h) :
    (D.E p.residual (project p.keep s)).Matches (C.descend f) (A.send T h) := by
  apply (hz _ (C.supported hs hf) _).mpr
  intro δ
  exact (C.theta_glTest (source Z δ) f).symm.trans
    ((M.compare hd δ hf ((hy _ hf _).mp hm)).trans (by
      have e := A.theta_glTest T h (Z.groupOrbits.target δ)
      rw [ht] at e
      exact e))

include M in
theorem descent (hd : Y.Descent) (hy : Y.Realizes) (hz : Z.Realizes)
    (ht : T.theta = C.theta.comp twist) (hs : p.Together s A.side)
    (lower : ∀ z : Key K, z.G.Smaller x.G → R.Compatible z)
    (top : (B.P x).family.centralRelations.mkQ s = 0 → A.key.G.degree = x.G.degree →
      ∃ N, R.Realizes A.presentation N) : FactorDescent.{u,v,w,i,g,r,o,a} R x s :=
  FactorDescent.of_pair C A T hs lower top fun _ hf _ hm => M.matching hd hy hz ht hs hf hm

end PairOrbits
end Operators
end Transfers
end Langlands.Endoscopy.Classification.PacketTable
