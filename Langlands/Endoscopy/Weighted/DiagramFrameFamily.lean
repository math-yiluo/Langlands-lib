import Langlands.Endoscopy.Weighted.DiagramFrameParameter
import Langlands.Endoscopy.Weighted.DiagramMatchingClassesProof
import Langlands.Endoscopy.Weighted.MatchingFibresCount

/-! # The full rational family in a compact matching frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramMatchingParameterProof HyperspecialMatching
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
attribute [local instance] diagramTopology affineG

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "𝔤" => Additive (lieKernel D.G Ω)

namespace Parameter
variable (A : L.Parameter O δ)
local notation "T₀" => A.residual.twist

theorem origin_fixed : letI := O.galois
    ∀ σ : Γ, σ • (T₀).origin = (T₀).origin := by
  intro σ
  rw [A.residual.origin, ← B.one_left (B.left O.x O.δ), smul_left, smul_one]

theorem stable (σ : Γ) : ∃ n ∈ (T₀).N, σ • L.Z₀ = n • L.Z₀ :=
  ⟨1, (T₀).N.one_mem, by rw [one_smul, A.fixed]⟩

/-- Representatives for the double classes and for the transported
rational Lie classes. All surviving twists use an integral representative. -/
structure Family where
  Y : Type
  t : Y → D.G.affinePoints 𝔸
  reps : TwistRepresentatives Γ ⊤ (T₀).I t
  integral : ∀ i, twistSurvives Γ B ⊤ (T₀).base (T₀).unit (t i) →
    B.conj (t i)⁻¹ (T₀).base ∈ (T₀).unit
  S : Y → Set 𝔤
  lie : RepresentsTwistedLieClasses Γ ι₀ (T₀).N L.Z₀ t S

theorem exists_family : Nonempty A.Family := by
  obtain ⟨Y, t, ht, hi⟩ := exists_integral_twist_representatives Γ B ⊤ (T₀).I (T₀).base (T₀).unit
  have h : ∃ S, RepresentsTwistedLieClasses Γ ι₀ (T₀).N L.Z₀ t S :=
    exists_reps (fun y => rationalConjugate ι₀ (T₀).N (t y))
      (fun y => transportedClass Γ (lieOrbit (T₀).N L.Z₀) (t y))
  obtain ⟨S, hS⟩ := h
  exact ⟨⟨Y, t, ht, hi, S, hS⟩⟩

namespace Family
variable {A} (V : A.Family)

abbrev Pairs := {q : V.Y × 𝔤 // q.2 ∈ V.S q.1}

def survives (i : V.Y) := twistSurvives Γ B ⊤ (T₀).base (T₀).unit (V.t i)

def phi (q : V.Pairs) : X := descentPoint B A.E.exp (T₀).base (V.t q.val.1) q.val.2

def large (i : V.Y) := rationalConjugate ι₀ (T₀).I (V.t i)

def neutral (i : V.Y) := rationalConjugate ι₀ (T₀).N (V.t i)

def connected (p : V.Pairs) := B.centralizer (V.phi p) ⊓ V.neutral p.val.1

/-- The diagram equation on all twists and the family on representatives. -/
theorem descent :
    (∀ x, x ∈ O.diagramLocus gamma ↔ ∃ y ∈ twistLocus Γ ⊤ (T₀).I,
      ∃ z ∈ transportedClass Γ (lieOrbit (T₀).N L.Z₀) y,
        x = descentPoint B A.E.exp (T₀).base y z) ∧
    DescentFamily B (ι₀).range (fun q : V.Pairs => q.val.1) V.phi V.large V.neutral ∧
    (∀ q, V.connected q = MulAction.stabilizer (D.G.affinePoints 𝔸) q.val.2 ⊓ V.neutral q.val.1) ∧
    (∀ q, V.phi q ∈ O.diagramLocus gamma) ∧
    ∀ x ∈ O.diagramLocus gamma, ∃ q, B.IsConjugate (ι₀).range x (V.phi q) := by
  let _ := O.galois
  have hbase : ∀ σ : Γ, σ • (T₀).base = (T₀).base := by
    apply (fixed_iff_coset O _).mpr
    rw [← A.residual.origin]
    exact (T₀).rational
  have hc : B.centralizer (B.left (A.E.exp L.Z₀) (T₀).base) ≤ (T₀).I := by
    rw [A.product]
    exact A.centralizer
  have h := descentStableClassStatement_holds.{0,v,0,0,0,0} B ι₀ ⊤ (T₀).I (T₀).N
    (twistCenter (B.ad (T₀).base).toMonoidHom) (T₀).base V.t A.E.exp A.E.domain L.Z₀ V.S
    (rational_map D.redG).2 (left_smul O) (right_smul O) hbase
    (fun _ _ _ => Subgroup.mem_top _) le_sup_right le_top (normal (T₀)) (isotropy_le (T₀)) le_rfl
    (fun _ h z => center_smul D.redG h.1 z) V.reps (fun σ g z => smul_distrib_smul σ g z)
    A.E.stable A.E.conjugate A.E.galois A.E.injective A.domain A.stable (inf_le_left.trans hc)
    V.lie.1 V.lie.2.1 V.lie.2.2
  have htop : ((⊤ : Subgroup (D.G.affinePoints 𝔸)).comap ι₀).map ι₀ = (ι₀).range := by
    rw [Subgroup.comap_top, MonoidHom.range_eq_map]
  dsimp only at h
  rw [htop, A.product, ← A.locus] at h
  exact h

/-- The numerator of the full count is always positive and finite. -/
theorem index_ne_zero (i : V.Y) : (V.neutral i).relIndex (V.large i) ≠ 0 := by
  unfold large neutral rationalConjugate
  rw [Subgroup.relIndex_map_map_of_injective _ _ (rational_map D.redG).1]
  apply Subgroup.relIndex_comap_ne_zero
  rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective]
  exact relIndex_ne_zero D.redG (T₀)

/-- Whether a pair survives depends only on the rational class of its product. -/
theorem same_twist {p q : V.Pairs} (h : B.IsConjugate (ι₀).range (V.phi p) (V.phi q)) :
    q.val.1 = p.val.1 := (V.descent.2.1.conj p q h).1

theorem finite_surviving (hb : WaldspurgerGroupBound F D.G) : Finite {i // V.survives i} :=
  (hyperspecialTwistIndex F D.G D.redG D.M D.redM hb (T₀) V.t V.reps).1

theorem integral_index (hb : WaldspurgerGroupBound F D.G) (i : V.Y) (hi : V.survives i) :
    (V.neutral i).relIndex (V.large i) = Nat.card {k // V.survives k} := by
  unfold large neutral rationalConjugate
  rw [Subgroup.relIndex_map_map_of_injective _ _ (rational_map D.redG).1]
  exact (hyperspecialTwistIndex F D.G D.redG D.M D.redM hb (T₀) V.t V.reps).2.2 i hi

/-- The full fibre uses the component index at its own twist. On restriction
to surviving pairs the numerator is the number of surviving double classes. -/
theorem count (hb : WaldspurgerGroupBound F D.G) (p : V.Pairs) :
    let m := (V.connected p).relIndex (B.centralizer (V.phi p) ⊓ (ι₀).range)
    Nat.card {q // B.IsConjugate (ι₀).range (V.phi p) (V.phi q)} * m =
        (V.neutral p.val.1).relIndex (V.large p.val.1) ∧
    (V.survives p.val.1 → Nat.card {q : V.Pairs // V.survives q.val.1 ∧
      B.IsConjugate (ι₀).range (V.phi p) (V.phi q)} * m = Nat.card {i // V.survives i}) :=
  matchingFibreStatement_holds B (ι₀).range (fun q : V.Pairs => q.val.1) V.phi V.large V.neutral
    V.connected V.survives V.descent.2.1 (fun _ => rfl) (V.integral_index hb) p

theorem finite_fibre (hb : WaldspurgerGroupBound F D.G) (p : V.Pairs) :
    Finite {q // B.IsConjugate (ι₀).range (V.phi p) (V.phi q)} := by
  by_contra! h
  have hc := (V.count hb p).1
  rw [Nat.card_eq_zero_of_infinite, zero_mul] at hc
  exact V.index_ne_zero p.val.1 hc.symm

end Family
end Parameter
end Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm
