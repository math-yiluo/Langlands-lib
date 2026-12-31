import Langlands.Endoscopy.CoTempered.FlagAssembly
import Langlands.Endoscopy.CoTempered.FlagRawData
import Langlands.Endoscopy.CoTempered.FlagInitial
import Langlands.Endoscopy.CoTempered.FlagSourceData

/-! # The six unnormalized entries of the flag rectangle -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed FlagLiftProducts
attribute [local instance] domainMeasurable domainBorel

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k

/-- The initial scalar cannot vanish identically when it agrees locally
with the quotient of two generically nonzero functions. -/
theorem Mixed.ScalarRatio.initial_ne {f κ r : Λ → ℂ} {x : Λ} (c : ScalarRatio r)
    (hk : OffZeros (fun p => κ p ≠ 0)) (h : ∀ᶠ p in 𝓝 x, f p = κ p * (r p)⁻¹) :
    ∃ p, f p ≠ 0 := by
  obtain ⟨d,hd,⟨y,hy⟩,he⟩ := hk.and c.nonzero
  by_contra! hf
  apply hy
  refine hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) ?_ (Set.mem_univ y)
  filter_upwards [h] with p hp
  by_contra hn
  exact mul_ne_zero (he p hn).1 (inv_ne_zero (he p hn).2) (hp.symm.trans (hf p))

namespace Series.IntegralData.Calibrated
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} {A B : Series.{g,r,0} (Parameters b k) K} {I : A.IntegralData B}
  {m : ℝ≥0} {s : Parameters b k → ℂ} (H : I.Calibrated m s) {D : Parabolic G}

def start (c : ScalarRatio s) : InitialPair K.toSubgroup A.mixedRep where
  src := A.D.toLevi
  tgt := I.change.w.pullback
  volume := pairVolume A.compact _ _ H.covers m
  U := {p | A.χ p ∈ I.Ω}
  x := I.x
  chamber := I.chamber
  initial := ⟨I.raw s,H.raw_first c⟩

def follow (a : Lift D A.D) (hk : a.rep ∈ K)
    {π : Λ → Representation ℂ D.M A.A} (ha : ∀ p, A.mixedRep p = a.act (π p))
    (c : ScalarRatio s) : InitialPair K.toSubgroup π where
  src := a.pullback
  tgt := (FlagLiftProducts.join a I.change.w).pullback
  volume := pairVolume A.compact _ _ (coveredAlong a I.change.w H.covers) m
  U := {p | A.χ p ∈ I.Ω}
  x := I.x
  chamber := I.chamber
  initial := ⟨I.rawAlong s a (π := π) ha,H.raw_later a hk (π := π) ha c⟩

theorem startTest (c : ScalarRatio s) {J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p)}
    {R : Λ → LeviParabolic A.D.M → LeviParabolic A.D.M → ℂ} {κ : Λ → ℂ}
    (h : (H.start c).Fits J)
    (t : ∀ᶠ p in 𝓝 I.x, s p = κ p * (R p A.D.toLevi I.change.w.pullback)⁻¹) :
    H.FirstTest J R κ := by
  filter_upwards [I.chamber,t] with p hp ht
  exact ⟨h p hp,ht⟩

theorem followTest (a : Lift D A.D) (hk : a.rep ∈ K)
    {π : Λ → Representation ℂ D.M A.A} (ha : ∀ p, A.mixedRep p = a.act (π p))
    (c : ScalarRatio s) {J : ∀ p, SameLeviFamily D.M (π p)}
    {R : Λ → LeviParabolic D.M → LeviParabolic D.M → ℂ} {κ : Λ → ℂ}
    (h : (H.follow a hk (π := π) ha c).Fits J)
    (t : ∀ᶠ p in 𝓝 I.x, s p = κ p * (R p a.pullback (FlagLiftProducts.join a I.change.w).pullback)⁻¹) :
    H.LaterTest a (π := π) J R κ := by
  filter_upwards [I.chamber,t] with p hp ht
  exact ⟨h p hp,ht⟩

end Series.IntegralData.Calibrated
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

open FlagLiftProducts
local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "P₁" => (Y).P₁
local notation "P₀" => (Y).P₀
local notation "U₂" => (P₂).translate (Y).w₂
local notation "U₁" => (Y).wP₁
local notation "a₀" => (Y).reorder.change.w
local notation "b₀" => (Y).long.change.w
local notation "c₀" => (Y).bottom.change.w
local notation "s₀" => (Y).sorted.change.w
local notation "a₁" => (Y).reorder'.change.w
local notation "b₁" => (Y).long'.change.w
local notation "l₀" => FlagLiftProducts.join (a₀) (b₀)
local notation "l₁" => FlagLiftProducts.join (s₀) (a₁)
local notation "d₀" => FlagLiftProducts.join (l₀) (c₀)
local notation "d₁" => FlagLiftProducts.join (l₁) (b₁)
local notation "Λ" => Parameters X.b k
local notation "M₀" => (P₂).D.M
local notation "P" => (P₂).D.toLevi

/-- Scalar comparisons near the six initial parameters, with a common
correction on the two horizontal arrows. -/
structure ScalarTests (R : Λ → LeviParabolic M₀ → LeviParabolic M₀ → ℂ) (κ : Λ → ℂ) : Prop where
  a : ∀ᶠ p in 𝓝 (Y).reorder.x, H.reorder.ratio p = (1 : ℂ) * (R p P (a₀).pullback)⁻¹
  b : ∀ᶠ p in 𝓝 (Y).long.x, H.long.ratio p = (1 : ℂ) * (R p (a₀).pullback (l₀).pullback)⁻¹
  c : ∀ᶠ p in 𝓝 (Y).bottom.x, H.base.ratio p = κ p * (R p (l₀).pullback (d₀).pullback)⁻¹
  s : ∀ᶠ p in 𝓝 (Y).sorted.x, H.top.ratio p = κ p * (R p P (s₀).pullback)⁻¹
  a' : ∀ᶠ p in 𝓝 (Y).reorder'.x, H.reorder'.ratio p = (1 : ℂ) * (R p (s₀).pullback (l₁).pullback)⁻¹
  b' : ∀ᶠ p in 𝓝 (Y).long'.x, H.long'.ratio p = (1 : ℂ) * (R p (l₁).pullback (d₁).pullback)⁻¹

structure Nonvanishing : Prop where
  a : ∃ p, H.reorder.ratio p ≠ 0
  b : ∃ p, H.long.ratio p ≠ 0
  c : ∃ p, H.base.ratio p ≠ 0
  s : ∃ p, H.top.ratio p ≠ 0
  a' : ∃ p, H.reorder'.ratio p ≠ 0
  b' : ∃ p, H.long'.ratio p ≠ 0

attribute [local instance] pairMeasurable

variable {R : Parameters X.b k → LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℂ}
  {κ : Parameters X.b k → ℂ}

theorem nonvanishing (T : H.ScalarTests R κ)
    (r : ∀ U ∈ H.visited, ∀ W ∈ H.visited, ScalarRatio (fun p => R p U W))
    (hκ : OffZeros (fun p => κ p ≠ 0)) : H.Nonvanishing := by
  have h₁ : OffZeros (fun _ : Λ => (1 : ℂ) ≠ 0) :=
    ⟨1,analyticOnNhd_const,⟨0,one_ne_zero⟩,fun _ _ => one_ne_zero⟩
  have hP : P ∈ H.visited := .inl rfl
  have ha : (a₀).pullback ∈ H.visited := .inr (.inl rfl)
  have hl : (l₀).pullback ∈ H.visited := .inr (.inr (.inl rfl))
  have hs : (s₀).pullback ∈ H.visited := .inr (.inr (.inr (.inl rfl)))
  have hr : (l₁).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inl rfl))))
  have hd : (d₀).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inr rfl))))
  exact ⟨(r _ hP _ ha).initial_ne (κ := fun _ => 1) h₁ T.a,
    (r _ ha _ hl).initial_ne (κ := fun _ => 1) h₁ T.b,
    (r _ hl _ hd).initial_ne hκ T.c,(r _ hP _ hs).initial_ne hκ T.s,
    (r _ hs _ hr).initial_ne (κ := fun _ => 1) h₁ T.a',
    (r _ hr _ (show (d₁).pullback ∈ H.visited by rw [← H.joint_lift]; exact hd)).initial_ne
      (κ := fun _ => 1) h₁ T.b'⟩

/-- List the three arrows along the lower path and then the three along the
upper path, in traversal order. -/
def arrows (hk : D.g ∈ C.K) (n : H.Nonvanishing) : Fin 6 → InitialPair C.K.toSubgroup H.sourceRep := by
  have ha : (a₀).rep ∈ C.K := C.K.one_mem
  have hl : (l₀).rep ∈ C.K := C.K.mul_mem C.K.one_mem ha
  have hs : (s₀).rep ∈ C.K := H.top_rep.symm ▸ hk
  have hr : (l₁).rep ∈ C.K := C.K.mul_mem (H.right_rep.symm ▸ C.K.one_mem) hs
  exact ![H.sixMeasures.reorder.start (H.reorder.scalarRatio n.a),
    H.sixMeasures.long.follow (a₀) ha (π := H.sourceRep) H.firstAct (H.long.scalarRatio n.b),
    H.sixMeasures.bottom.follow (l₀) hl (π := H.sourceRep) H.leftAct (H.base.scalarRatio n.c),
    H.sixMeasures.sorted.start (H.top.scalarRatio n.s),
    H.sixMeasures.reorder'.follow (s₀) hs (π := H.sourceRep) H.acrossAct (H.reorder'.scalarRatio n.a'),
    H.sixMeasures.long'.follow (l₁) hr (π := H.sourceRep) H.rightAct (H.long'.scalarRatio n.b')]

variable (hk : D.g ∈ C.K) (n : H.Nonvanishing)

theorem arrows_mem (i : Fin 6) : (H.arrows hk n i).src ∈ H.visited ∧ (H.arrows hk n i).tgt ∈ H.visited := by
  have hP : P ∈ H.visited := .inl rfl
  have ha : (a₀).pullback ∈ H.visited := .inr (.inl rfl)
  have hl : (l₀).pullback ∈ H.visited := .inr (.inr (.inl rfl))
  have hs : (s₀).pullback ∈ H.visited := .inr (.inr (.inr (.inl rfl)))
  have hr : (l₁).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inl rfl))))
  have hd : (d₀).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inr rfl))))
  fin_cases i
  · exact ⟨hP,ha⟩
  · exact ⟨ha,hl⟩
  · exact ⟨hl,hd⟩
  · exact ⟨hP,hs⟩
  · exact ⟨hs,hr⟩
  · exact ⟨hr,show (d₁).pullback ∈ H.visited by rw [← H.joint_lift]; exact hd⟩

theorem initialTests {J : ∀ p, SameLeviFamily M₀ (H.sourceRep p)}
    (T : H.ScalarTests R κ) (h : ∀ i, (H.arrows hk n i).Fits J) : H.InitialTests J R κ := by
  have ha : (a₀).rep ∈ C.K := C.K.one_mem
  have hl : (l₀).rep ∈ C.K := C.K.mul_mem C.K.one_mem ha
  have hs : (s₀).rep ∈ C.K := H.top_rep.symm ▸ hk
  have hr : (l₁).rep ∈ C.K := C.K.mul_mem (H.right_rep.symm ▸ C.K.one_mem) hs
  exact ⟨H.sixMeasures.reorder.startTest (H.reorder.scalarRatio n.a) (h 0) T.a,
    H.sixMeasures.long.followTest (a₀) ha (π := H.sourceRep) H.firstAct (H.long.scalarRatio n.b) (h 1) T.b,
    H.sixMeasures.bottom.followTest (l₀) hl (π := H.sourceRep) H.leftAct (H.base.scalarRatio n.c) (h 2) T.c,
    H.sixMeasures.sorted.startTest (H.top.scalarRatio n.s) (h 3) T.s,
    H.sixMeasures.reorder'.followTest (s₀) hs (π := H.sourceRep) H.acrossAct (H.reorder'.scalarRatio n.a') (h 4) T.a',
    H.sixMeasures.long'.followTest (l₁) hr (π := H.sourceRep) H.rightAct (H.long'.scalarRatio n.b') (h 5) T.b'⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
