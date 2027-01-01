import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantRows
import Langlands.Endoscopy.EllipticSL2.MixedProductGrid

/-! # Sampling mixed transfer by adelic comparisons on single trace fibres -/

noncomputable section
open scoped CategoryTheory.MonObj MatrixGroups QuadraticAlgebra
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
open Cone
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}
  {T : TraceIndex p} {dg : AdelicVolume K (group K)}

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

local instance (E : Quadratics K) : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩

variable (M : OrbitalData T dg) (E : Quadratics K) {I : Type*} [Fintype I]
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [∀ w : S, Fact (¬ IsSquare (FiniteSheets.radicand w.val (p E).d))]
  [∀ i, Fact (¬ IsSquare (radicands r (p E).d i))]
  {N : Mixed.Choices (p E).d S} (O : Mixed.Quotients N)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r (p E).d i))]
  («μ» : I → Measure (SL(2, ℝ))) (dt : ∀ i, Measure (Torus (radicands r (p E).d i)))

/-- Test data with compatible factorizations at just one rational point. -/
structure Probe (v : Row (p E).d W) (l : Mixed.Source I S →₀ ℂ)
    (q : Mixed.Target r (p E).d S →₀ ℂ) where
  f : AdelicGroupPoints K (group K) → ℂ
  h : TorusFunctions p
  c : (places r O).away → ℂ
  compact : HasCompactSupport f
  nonzero : (places r O).outside c ≠ 0
  entries : ∀ x b, entry M f E (point v) (places r O) x b = c x * localEntry E r O «μ» dt v l b
  torus : (multiplier r a t N v : ℂ) * SL2.torusValue h E (point v) =
    (places r O).outside c * Finsupp.linearCombination ℂ (Mixed.rows r (p E).d W) q v

section Point
variable {M E r O a t «μ» dt} {v : Row (p E).d W} {l : Mixed.Source I S →₀ ℂ}
  {q : Mixed.Target r (p E).d S →₀ ℂ} (D : Probe M E r O a t «μ» dt v l q)

def Probe.Matches : Prop := SL2.torusValue D.h E (point v) = total M D.f true E (point v)

theorem Probe.matches_iff : D.Matches ↔
    Finsupp.linearCombination ℂ (Mixed.groupRows r N a t «μ» dt W) l v =
      Finsupp.linearCombination ℂ (Mixed.rows r (p E).d W) q v := by
  rw [Probe.Matches, ← mul_right_inj' (multiplier r a t N v).ne_zero, D.torus,
    total_linearCombination M D.f E r O a t «μ» dt v l D.c D.compact D.entries,
    mul_right_inj' D.nonzero, eq_comm]

theorem Probe.of_matchesTori (hm : M.MatchesTori D.f D.h) : D.Matches :=
  (matchesTori_iff M D.f D.h).mp hm E (point v)

theorem Probe.of_obstruction (R : Representatives T) (χ : Characters R)
    (hχ : IsObstructionFamily R χ) (f₀ : AdelicGroupPoints K (group K) → ℂ)
    (hm : MatchesByObstruction R χ M D.f f₀ D.h) : D.Matches :=
  ((matchesByObstruction_iff M D.f D.h R χ hχ f₀).mp hm).2 E (point v)

end Point

variable {X : Type*} {m n : ℕ}
  (P : X → Mixed.Source I S →₀ ℂ) (Q : X → Mixed.Target r (p E).d S →₀ ℂ)
  (U : Fin m → X) (V : Fin n → Row (p E).d W)

/-- Family and row selections, with support bounds required only at the chosen indices. -/
def Grid : Prop :=
  Mixed.FamilySamples P Q U ∧
  ∃ (s : Finset (Mixed.Source I S)) (u : Finset (Mixed.Target r (p E).d S)),
    (∀ i, (P (U i)).support ⊆ s) ∧ (∀ i, (Q (U i)).support ⊆ u) ∧
    Mixed.RowSamples s u (Mixed.groupRows r N a t «μ» dt W) (Mixed.rows r (p E).d W) V

theorem exists_grid (W : Set (Coordinates S)) (s : Finset (Mixed.Source I S))
    (u : Finset (Mixed.Target r (p E).d S)) (hp : ∀ x, (P x).support ⊆ s)
    (hq : ∀ x, (Q x).support ⊆ u) :
    ∃ m ≤ s.card + u.card, ∃ n ≤ s.card + u.card,
      ∃ (U : Fin m → X) (V : Fin n → Row (p E).d W),
        Grid E r (N := N) a t «μ» dt P Q U V := by
  obtain ⟨m, hm, U, hu⟩ := Mixed.exists_familySamples s u P Q hp hq
  obtain ⟨n, hn, V, hv⟩ := Mixed.exists_rowSamples s u
    (Mixed.groupRows r N a t «μ» dt W) (Mixed.rows r (p E).d W)
  exact ⟨m, hm, n, hn, U, V, hu, s, u, fun i => hp (U i), fun i => hq (U i), hv⟩

/-- A probe may have different adelic tests and complementary coefficients at each cell. -/
abbrev Probes := ∀ i j, Probe M E r O a t «μ» dt (V j) (P (U i)) (Q (U i))

variable {M E r O a t «μ» dt P Q U V}
  (G : Grid E r (N := N) a t «μ» dt P Q U V)
  (D : Probes M E r O a t «μ» dt P Q U V)
include G

theorem Grid.agreement_iff :
    (∀ x, Mixed.RegularAgreement r N a t «μ» dt W (P x) (Q x)) ↔
      ∀ i j, (D i j).Matches := by
  obtain ⟨hu, s, u, hp, hq, hv⟩ := G
  exact (hu.grid_iff hv hp hq).trans
    (forall_congr' fun i => forall_congr' fun j => (D i j).matches_iff.symm)

theorem Grid.agreement_of_matchesTori (hm : ∀ i j, M.MatchesTori (D i j).f (D i j).h) :
    ∀ x, Mixed.RegularAgreement r N a t «μ» dt W (P x) (Q x) :=
  (G.agreement_iff D).mpr fun i j => (D i j).of_matchesTori (hm i j)

theorem Grid.values_iff [Nonempty I] [BorelSpace (SL(2, ℝ))]
    [∀ i, («μ» i).IsHaarMeasure] (hW : IsOpen W) :
    (∀ (x : X) (w : LocalRow (p E).d W) (z : Points (radicands r (p E).d)),
      Mixed.value r ((P x).mapDomain (Mixed.transferPair r N a t «μ» dt)) w.val z =
        Mixed.value r (Q x) w.val z) ↔ ∀ i j, (D i j).Matches :=
  (forall_congr' fun x => (Mixed.regularAgreement_iff_value r N a t «μ» dt hW
    (P x) (Q x)).symm).trans (G.agreement_iff D)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
