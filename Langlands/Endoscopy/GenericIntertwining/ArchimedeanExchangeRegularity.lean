import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExchangeOperators
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChartIdentities

/-! Projecting full intertwining families to a pair of unrestricted charts. -/
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.WeylReflection
open Langlands.RealReductive
open scoped _root_.Topology
universe u v z d
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G} {c : Component H G}
  {P Q : ParabolicPair S} {w : WeylLift P Q}
  (t : WeylReflection c w) (r : c.Realized S R)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (hq : c.ε ∈ (r.inclusion.ambient Q).parabolicSubgroup)
  (hw : P.splitPart.map (S.ad w.rep) = Q.splitPart)
  (π : HilbertRepresentation.{z,d} (r.fullLevi P hp))
  {V : Submodule ℂ π.Space} (hV : (r.leviCharts P hp).Constituent π V)
  (ν : P.ComplexDual) (hex : V.map (π.action (r.leviCharts P hp).ε).toLinearMap = Vᗮ)
  (hν : (r.selfOuter P hp).parameter ν = ν) {ξ : P.ComplexDual}
  (hξ : SplitAction ((r.leviCharts P hp).part π hV) ξ)
local notation "σ₀" => onZero (part (r.leviCharts P hp) π hV)
local notation "π'" => pullCoefficient t r hp hq hw π
local notation "hV'" => pull_constituent t r hp hq hw π hV
local notation "χ" => pullParameter t
local notation "J" => Realized.exchange r P hp π hV ν hex hν hξ
local notation "J'" => fun b => Realized.exchange r Q hq ((π') b) ((hV') b) ((χ) b ν)
  (pull_exchange t r hp hq hw π hV hex b) (pull_invariant t r hp hq hν b)
  (pull_split t r hp hq hw π hV hξ b)
local notation "Y(" b ")" => induced c Q (onZero (part (r.leviCharts Q hq) ((π') b) ((hV') b)))
  ((χ) b ν + (χ) b ξ) none

local notation "O(" b ")" => Representation.IntertwiningMap (Realized.fullAction r P hp π ν)
  (Realized.fullAction r Q hq ((π') b) ((χ) b ν))

section Projection
variable (b : Bool) {W : Submodule ℂ (H → V)} (hs : LeftStable W)
local notation "I" => Representation.IntertwiningMap (induction c P (σ₀) (ν + ξ) none) (action c W none hs)

set_option maxHeartbeats 640000 in
/-- Put a full intertwiner into the projected model on its source and target. -/
def exchangeProjection (hy : c.full W none = Y(b)) (N : O(b)) : I where
  toLinearMap := {
    toFun f := ⟨(((J') b) (N ((J).symm f))).val, hy.symm ▸ (((J') b) (N ((J).symm f))).property⟩
    map_add' f g := by rw [map_add, map_add, map_add]; rfl
    map_smul' a f := by rw [RingHom.id_apply, map_smul, map_smul, map_smul]; rfl }
  isIntertwining' x := by
    apply LinearMap.ext
    intro f
    have hf : (J).symm (c.induction P (σ₀) (ν + ξ) none x f) =
        r.fullAction P hp π ν x ((J).symm f) := by
      apply (J).injective
      rw [(J).apply_symm_apply, r.exchange_action, (J).apply_symm_apply]
    have hn := DFunLike.congr_fun (N.isIntertwining' x) ((J).symm f)
    have he : N ((J).symm (c.induction P (σ₀) (ν + ξ) none x f)) =
        r.fullAction Q hq ((π') b) ((χ) b ν) x (N ((J).symm f)) :=
      (congrArg N hf).trans hn
    apply Subtype.ext
    exact congrArg (fun F => (((J') b) F).val) he

local notation "E" => exchangeProjection t r hp hq hw π hV ν hex hν hξ b hs
local notation "L" => viaExchange t r hp hq hw π hV ν hex hν hξ b hs

set_option maxHeartbeats 640000 in
theorem project_viaExchange (hy : c.full W none = Y(b)) (T : I) : (E) hy ((L) hy T) = T := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change (((J') b) ((L) hy T ((J).symm f))).val = (T f).val
  rw [viaExchange_project, (J).apply_symm_apply]

set_option maxHeartbeats 640000 in
theorem viaExchange_projection (hy : c.full W none = Y(b)) (N : O(b)) : (L) hy ((E) hy N) = N := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply ((J') b).injective
  apply Subtype.ext
  change (((J') b) ((L) hy ((E) hy N) F)).val = (((J') b) (N F)).val
  rw [viaExchange_project]
  change (((J') b) (N ((J).symm ((J) F)))).val = _
  rw [(J).symm_apply_apply]

end Projection

abbrev projectEven (N : O(false)) :
    (c.induction P (σ₀) (ν + ξ) none).IntertwiningMap
      (c.induction Q (w.act (σ₀)) (w.parameter (ν + ξ)) none) :=
  t.exchangeProjection r hp hq hw π hV ν hex hν hξ false
    (fun y f => ParabolicPair.translate_mem_normalizedInductionSmooth y f.property)
    (t.target_space r hp hq hw π hV ν) N

abbrev projectOdd (N : O(true)) :
    (c.induction P (σ₀) (ν + ξ) none).IntertwiningMap
      (c.induction Q (w.act (t.source.act (σ₀))) (w.parameter (t.source.parameter (ν + ξ))) none) :=
  t.exchangeProjection r hp hq hw π hV ν hex hν hξ true
    (fun y f => ParabolicPair.translate_mem_normalizedInductionSmooth y f.property)
    (t.target_space_outer r hp hq hw π hV ν) N

theorem project_exchangeLift (T : w.Operator (σ₀) (ν + ξ)) :
    t.projectEven r hp hq hw π hV ν hex hν hξ (t.exchangeLift r hp hq hw π hV ν hex hν hξ T) =
      lift T (c.compatible_none none _) :=
  t.project_viaExchange r hp hq hw π hV ν hex hν hξ false _ _ _

theorem project_exchangeLiftOuter (T : w.Operator (t.source.act (σ₀)) (t.source.parameter (ν + ξ))) :
    t.projectOdd r hp hq hw π hV ν hex hν hξ (t.exchangeLiftOuter r hp hq hw π hV ν hex hν hξ T) =
      liftOuter t.source T (c.compatible_none none _) :=
  t.project_viaExchange r hp hq hw π hV ν hex hν hξ true _ _ _

variable (p : ℂ → P.ComplexDual) (hi : ∀ z, (r.selfOuter P hp).parameter (p z) = p z)
  {a : ℂ → ℂ} {U : Set ℂ}
local notation "s(" z ")" => p z + ξ
local notation "o(" z ")" => t.source.parameter (s(z))

set_option maxHeartbeats 900000 in
theorem regularity_exchangeLift
    {B N : ∀ z, w.Operator (σ₀) (s(z))}
    (hm : Tested (s(0)) (w.parameter (s(0))) B (fun f => MeromorphicOn f U))
    (hc : Tested (s(0)) (w.parameter (s(0))) N (fun f => ContinuousAt f 0))
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, B z f = a z • N z f) :
    ChartRegularity (c := c) (σ := (σ₀)) (τ := w.act (σ₀)) (D := none) (D' := none)
      (p := fun z => s(z)) (q := fun z => w.parameter (s(z)))
      (fun _ => flatAt_none) (fun _ => flatAt_none)
      (fun z => t.projectEven r hp hq hw π hV (p z) hex (hi z) hξ
        (t.exchangeLift r hp hq hw π hV (p z) hex (hi z) hξ (B z)))
      (fun z => t.projectEven r hp hq hw π hV (p z) hex (hi z) hξ
        (t.exchangeLift r hp hq hw π hV (p z) hex (hi z) hξ (N z))) a U := by
  simp only [project_exchangeLift]
  exact chartRegularity_lift _ _ _ _ hm hc he

set_option maxHeartbeats 900000 in
theorem regularity_exchangeLiftOuter
    {B N : ∀ z, w.Operator (t.source.act (σ₀)) (o(z))}
    (hm : Tested (o(0)) (w.parameter (o(0))) B (fun f => MeromorphicOn f U))
    (hc : Tested (o(0)) (w.parameter (o(0))) N (fun f => ContinuousAt f 0))
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, B z f = a z • N z f) :
    ChartRegularity (c := c) (σ := (σ₀)) (τ := w.act (t.source.act (σ₀))) (D := none) (D' := none)
      (p := fun z => s(z)) (q := fun z => w.parameter (o(z)))
      (fun _ => flatAt_none) (fun _ => flatAt_none)
      (fun z => t.projectOdd r hp hq hw π hV (p z) hex (hi z) hξ
        (t.exchangeLiftOuter r hp hq hw π hV (p z) hex (hi z) hξ (B z)))
      (fun z => t.projectOdd r hp hq hw π hV (p z) hex (hi z) hξ
        (t.exchangeLiftOuter r hp hq hw π hV (p z) hex (hi z) hξ (N z))) a U := by
  simp only [project_exchangeLiftOuter]
  exact chartRegularity_liftOuter _ _ t.source _ _ hm hc he

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.WeylReflection
