import Langlands.Endoscopy.Weighted.DiagramClassTransport

/-! # A single Lie index set from any surviving frame twist -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramMatchingParameterProof DiagramMatchingRow HyperspecialMatching
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
attribute [local instance] diagramTopology affineG

universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Q : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {P : InducedRegular.{a,b,d,0,e,0} F} {H : Type m} [Group H] [TopologicalSpace H]
  {R : CompactOrigin P.R H} {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  {M : DiagramLeviModel C} {j : P.L.rows.regular}
  {I : DiagramJordan D (C.target (P.L.q j.val))} {L : Q.Logarithm I}
  {A : L.Parameter O δ} {V : A.Family} (U : V.Row M j)

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "T₀" => A.residual.twist
local notation "𝔤" => Additive (lieKernel D.G Ω)

/-- A survivor in any one system of double-class representatives supplies
nonemptiness for every system, even when the original base is nonintegral. -/
theorem survivor_of (i : V.Good) {Y : Type} {t : Y → D.G.affinePoints 𝔸}
    (ht : TwistRepresentatives Γ ⊤ (T₀).I t) : Nonempty (DiagramSurvivors (T₀) t) := by
  obtain ⟨k, g, hg, d, hd, he⟩ := ht.covers _ (V.reps.mem i.val)
  have hc : B.conj d⁻¹ (T₀).base = (T₀).base := isotropy_le (T₀) ((T₀).I.inv_mem hd)
  have hi := V.integral _ i.property
  rw [he, mul_inv_rev, B.conj_mul, hc] at hi
  exact ⟨⟨k, g, hg, hi⟩⟩

/-- With this weaker nonemptiness hypothesis the chart of the original
row yields the full enumeration for arbitrary choices of representatives. -/
theorem Row.enumeration [IsTopologicalGroup H] [T2Space H] (hb : WaldspurgerGroupBound F D.G)
    (pos : Nonempty (AmbientUnitPosition P R.i R.x)) (i : V.Good) :
    DiagramClassEnumeration j U.levi A.E L.Z₀ := by
  let _ := O.galois
  have hc : B.centralizer (B.left (A.E.exp L.Z₀) (T₀).base) ≤ (T₀).I := by
    rw [A.product]
    exact A.centralizer
  have hr : HasAllRoots (MulAction.stabilizer _ L.Z₀ ⊓ (T₀).N) := by
    rw [A.stabilizer]
    exact A.torus.2.2
  refine ⟨⟨V.Y, V.t, V.reps, V.integral⟩,
    fun k => (componentIndex P.A P.R _ P.M P.split ((P.sums j).connected k)
      (P.abelian j k) (P.contains j k) P.levi.ge).1, fun {Y} t ht => ?_⟩
  obtain ⟨hfin, -, -, hex, hall⟩ := hyperspecialMatching P j D.G D.redG D.M D.redM hb U.levi t
    A.E.exp A.E.domain L.Z₀ (left_smul O) (right_smul O) A.origin_fixed ht A.E.stable
    A.E.conjugate A.E.galois A.E.injective A.domain A.neutral A.stable hc hr U.chart.locus
    U.chart.connected R.i R.x pos U.chart.torsion U.chart.unipotent
  have hgood := survivor_of i ht
  obtain ⟨S, hS⟩ := hex
  refine ⟨hfin, hgood, ((hall S hS).2.2.2.2 hgood).1, ⟨S, hS⟩, fun S' hS' => ?_⟩
  obtain ⟨a, b, c, d, h⟩ := hall S' hS'
  exact ⟨a, b, c, d, (h hgood).2⟩

/-- Relative comparisons and a numbering based at one of the surviving twists. -/
structure Common (i : V.Good) where
  source : (T₀).Rebase (V.t i.val)
  unit : source.twist.base ∈ source.twist.unit
  model : ∀ k : V.Good, DiagramIntegralTwist source.twist (V.t k.val * (V.t i.val)⁻¹)
  z : Fin (Nat.card V.Good) ≃ V.Good
  enumeration : DiagramClassEnumeration j U.levi A.E L.Z₀

theorem Row.exists_common [IsTopologicalGroup H] [T2Space H] (hb : WaldspurgerGroupBound F D.G)
    (pos : Nonempty (AmbientUnitPosition P R.i R.x)) (i : V.Good) : Nonempty (Common U i) := by
  obtain ⟨s, hs, hm⟩ := V.comparisons hb i
  obtain ⟨z⟩ := (U.retained ⟨i⟩).1
  exact ⟨⟨s, hs, fun k => Classical.choice (hm k), z, U.enumeration hb pos i⟩⟩

namespace Common
variable {U} {i : V.Good} (D₀ : Common U i)

abbrev transporter (k : V.Good) := D₀.source.transport (z := V.t k.val) (D₀.model k)

def vector (k : V.Good) (q : V.S i.val) : 𝔤 := (D₀.transporter k).g • q.val

theorem reps (k : V.Good) :
    let W := transportedClass Γ (lieOrbit (T₀).N L.Z₀) (V.t k.val)
    let N := rationalConjugate ι₀ (T₀).N (V.t k.val)
    Function.Injective (D₀.vector k) ∧ Set.range (D₀.vector k) ⊆ W ∧
      (∀ v ∈ W, ∃ q, ∃ a ∈ N, a • D₀.vector k q = v) ∧
      (∀ q q', ∀ a ∈ N, a • D₀.vector k q = D₀.vector k q' → q = q') :=
  (D₀.transporter k).carry (fun σ g v => smul_distrib_smul σ g v)
    (fun _ h v => center_smul D.redG h v) (rational_map D.redG).2 V.lie i.val rfl

theorem target_range (hb : WaldspurgerGroupBound F D.G) (k : V.Good) :
    ((D₀.model k).H.affinePointsTarget (D₀.model k).j 𝔸).range =
      (T₀).N.map (MulAut.conj (V.t k.val)).toMonoidHom :=
  D₀.source.target_range D.redG D.redM hb (V.reps.mem _) (D₀.model k)

/-- The component counts on this common indexing of the surviving pairs. -/
def family : DiagramSurvivingFamily j U.levi A.E V.t D₀.z D₀.vector :=
  D₀.enumeration.commonFamily V.reps D₀.z D₀.vector D₀.reps

/-- The associated integral Jordan representatives. -/
def integral : IntegralTwistFamily R U.levi A.E L.Z₀ D₀.family.classes := by
  refine IntegralTwistFamily.of_reps (A := D₀.family.classes) U.chart A.domain A.neutral
    (fun k => V.t (D₀.z k).val) (fun k => D₀.vector (D₀.z k))
    (fun k => V.reps.mem _) (fun k => V.integral _ (D₀.z k).property) ?_
    (fun k => (D₀.reps (D₀.z k)).1) D₀.family.groups (fun k q => D₀.family.point ⟨k,q⟩)
  refine ⟨fun k => (D₀.reps (D₀.z k)).2.1, ?_, ?_⟩
  · intro k w hw
    obtain ⟨q, hq⟩ := (D₀.reps (D₀.z k)).2.2.1 w hw
    exact ⟨_, Set.mem_range_self q, hq⟩
  · rintro k _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ a ha he
    exact congrArg (D₀.vector (D₀.z k)) ((D₀.reps (D₀.z k)).2.2.2 q q' a ha he)

theorem average :
    let _ := D₀.family.finite
    let _ : Fintype (V.S i.val) := Fintype.ofFinite _
    let h := Nat.card V.Good
    let T := D₀.family.classes
    (P.sums j).transferred = (h : ℂ)⁻¹ * ∑ k : Fin h, ∑ q : V.S i.val,
      (P.sums j).factor (T.label ⟨k,q⟩) * (P.sums j).integral (T.label ⟨k,q⟩) := by
  intro hf hf' h T
  exact T.transferred_eq_average

end Common
end Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family
