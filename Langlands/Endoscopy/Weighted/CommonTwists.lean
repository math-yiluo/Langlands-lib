import Langlands.Endoscopy.Weighted.IntegralMatching
import Langlands.Endoscopy.Weighted.DiagramCommonClasses
import Langlands.Endoscopy.Weighted.DiagramSurvivingFamily

/-! # The integral twist family from one smaller Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F
local notation "𝔤" => Additive (lieKernel D.G Ω)
local notation "i₀" => twistRationalMap F D.G

/-- Choose the same smaller Levi, shifted class and initial vector for
all integral twists, before passing to rational class representatives. -/
structure CommonTwists (B₀ : IntegralMatching C M j A r gamma u₀) where
  upper : DiagramPinned F Ω
  lower : DiagramPinned F Ω
  face : DiagramForwardEllipticFace I upper
  shift : DiagramForwardRestrictedShift S face lower
  V : Set lower.lie
  V' : Set n.lie
  qs : IsQuasiSplit upper.group
  identifies : shift.IdentifiesClasses B₀.parameter.q.1 B₀.parameter.q.2
  common : shift.CommonRepresentatives B₀.parameter.q.1 V V' B₀.parameter.q.2
  x : lower.lie
  mem : x ∈ V
  index : Type
  t : index → D.G.affinePoints 𝔸
  reps : TwistRepresentatives Γ ⊤ Q.point.twist.I t
  unit : ∀ i : DiagramSurvivors Q.point.twist t,
    B.conj (t i.val)⁻¹ Q.point.twist.base ∈ Q.point.twist.unit
  z : Fin (Nat.card (DiagramSurvivors Q.point.twist t)) ≃ DiagramSurvivors Q.point.twist t
  model : ∀ i : DiagramSurvivors Q.point.twist t, DiagramIntegralTwist Q.point.twist (t i.val)
  transport : ∀ i : DiagramSurvivors Q.point.twist t,
    let T := Q.point.twist
    let f := A.inclusion ≫ (model i).c.hom
    let k := Y.target ≫ (GroupScheme.baseChange (algebraBaseMap F Ω)).map T.i
    let O' := transportedClass Γ (lieOrbit T.N B₀.parameter.Z₀) (t i.val)
    let N := rationalConjugate i₀ T.N (t i.val)
    let l := leviLieTransport Ω f
    let X₀ := lieClassPoint Ω lower.group x
    let v := fun q => l (Lie.targetMapLinear shift.face.incl F (X₀ q))
    IsDiagramTorusTransport g n k f S.inner T.N (t i.val) ∧
    IsDiagramTorusTransport g lower k (shift.face.incl ≫ f) shift.small.inner T.N (t i.val) ∧
    Set.BijOn l V' O' ∧ Function.Injective v ∧ Set.range v ⊆ O' ∧
      (∀ w ∈ O', ∃ q, ∃ a ∈ N, a • v q = w) ∧
      (∀ q q', ∀ a ∈ N, a • v q = v q' → q = q')

namespace CommonTwists

set_option maxHeartbeats 800000 in
/-- Choose the integral correction after the common class is fixed. -/
theorem exists_of_matching (hc : DiagramCommonClassesStatement.{v})
    (B₀ : IntegralMatching C M j A r gamma u₀) (hw : WaldspurgerGroupBound F D.G)
    (hb : IsQuasiSplit b₀.group) (hp : p.RationalChamber) (hn : n.RationalChamber) (hs : S.Based) :
    Nonempty (CommonTwists B₀) := by
  obtain ⟨u, l, f, T, V, V', hq, hi, h, htw⟩ := hc B₀.parameter hw hb hp hn hs
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨Y₀, t, ht, hu⟩ := B₀.enumeration.1
  obtain ⟨z⟩ := (B₀.enumeration.2.2 t ht).2.2.1
  have ht' (i : DiagramSurvivors Q.point.twist t) := htw _ (ht.mem i.val) (hu _ i.property)
  let H₀ := fun i => Classical.choice (ht' i).1
  refine ⟨⟨u, l, f, T, V, V', hq, hi, h, x, hx, Y₀, t, ht, fun i => hu _ i.property, z, H₀, ?_⟩⟩
  intro i
  obtain ⟨ha, he, hb', hj⟩ := (ht' i).2 (H₀ i)
  exact ⟨ha, he, hb', hj x hx⟩

variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

/-- The rational classes of the small shifted vector. -/
abbrev Classes := lieClassIndices Ω D₀.lower.group D₀.x

/-- The transported image, using the integral correction at this twist. -/
abbrev vector (i : DiagramSurvivors Q.point.twist D₀.t) (q : D₀.Classes) : 𝔤 :=
  leviLieTransport Ω (A.inclusion ≫ (D₀.model i).c.hom)
    (Lie.targetMapLinear D₀.shift.face.incl F (lieClassPoint Ω D₀.lower.group D₀.x q))

set_option maxHeartbeats 800000 in
/-- The class labels now have constant second index. -/
def family : DiagramSurvivingFamily j B₀.levi B₀.parameter.E D₀.t D₀.z D₀.vector :=
  B₀.enumeration.commonFamily D₀.reps D₀.z D₀.vector fun i => (D₀.transport i).2.2.2

set_option maxHeartbeats 800000 in
/-- The same integral Jordan construction on these common indices. -/
def integral : IntegralTwistFamily R B₀.levi B₀.parameter.E B₀.parameter.Z₀ D₀.family.classes := by
  refine IntegralTwistFamily.of_reps (A := D₀.family.classes) B₀.realization
    B₀.parameter.domain B₀.parameter.neutral (fun i => D₀.t (D₀.z i).val)
    (fun i => D₀.vector (D₀.z i)) (fun i => D₀.reps.mem _) (fun i => D₀.unit (D₀.z i)) ?_
    (fun i => (D₀.transport (D₀.z i)).2.2.2.1) D₀.family.groups (fun i q => D₀.family.point ⟨i,q⟩)
  refine ⟨fun i => (D₀.transport (D₀.z i)).2.2.2.2.1, ?_, ?_⟩
  · intro i w hw
    obtain ⟨q, hq⟩ := (D₀.transport (D₀.z i)).2.2.2.2.2.1 w hw
    exact ⟨_, Set.mem_range_self q, hq⟩
  · rintro i _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ a ha he
    exact congrArg (D₀.vector (D₀.z i)) ((D₀.transport (D₀.z i)).2.2.2.2.2.2 q q' a ha he)

set_option maxHeartbeats 800000 in
/-- The common small Lie class indexes the inner sum for every surviving twist. -/
theorem average :
    let _ := D₀.family.finite
    let _ : Fintype D₀.Classes := Fintype.ofFinite _
    let k := Nat.card (DiagramSurvivors Q.point.twist D₀.t)
    let A₀ := D₀.family.classes
    (P.sums j).transferred = (k : ℂ)⁻¹ * ∑ i : Fin k, ∑ q : D₀.Classes,
      (P.sums j).factor (A₀.label ⟨i,q⟩) * (P.sums j).integral (A₀.label ⟨i,q⟩) := by
  intro hf hf' k A₀
  exact A₀.transferred_eq_average

end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
