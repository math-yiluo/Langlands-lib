import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantInterpolation
import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantProbes

/-! # Isolating one regular comparison by continuous adelic tests -/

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

set_option maxHeartbeats 800000

section Point
variable {M E r O a t «μ» dt} {v : Row (p E).d W} {l : Mixed.Source I S →₀ ℂ}
  {q : Mixed.Target r (p E).d S →₀ ℂ} (D : Probe M E r O a t «μ» dt v l q)

/-- All comparisons away from this rational point hold automatically. -/
structure Probe.Isolated : Prop where
  continuous : Continuous D.f
  finite : FiniteTests D.h
  unit : D.c = (places r O).unit
  support : ∀ s, s ≠ T.tr ⟨E, point v⟩ → M.value D.f s = 0
  elsewhere : ∀ u : TorusPoints p, u ≠ ⟨E, point v⟩ →
    SL2.torusValue D.h u.1 u.2 = total M D.f true u.1 u.2

variable {D}

theorem Probe.Isolated.matchesTori_iff (h : D.Isolated) :
    M.MatchesTori D.f D.h ↔ D.Matches := by
  refine ⟨D.of_matchesTori, fun he => (Determinant.matchesTori_iff M D.f D.h).mpr ?_⟩
  intro E' z
  let u : TorusPoints p := ⟨E',z⟩
  change SL2.torusValue D.h u.1 u.2 = total M D.f true u.1 u.2
  by_cases hu : u = ⟨E,point v⟩
  · rw [hu]
    exact he
  · exact h.elsewhere u hu

theorem Probe.Isolated.obstruction_iff (h : D.Isolated) (R : Representatives T)
    (χ : Characters R) (hχ : IsObstructionFamily R χ) :
    MatchesByObstruction R χ M D.f D.f D.h ↔ D.Matches := by
  rw [matchesByObstruction_iff M D.f D.h R χ hχ D.f, ← h.matchesTori_iff,
    Determinant.matchesTori_iff]
  exact and_iff_right (fun _ _ => rfl)

end Point

/-- The group test can be fixed before the proposed target is chosen. -/
theorem exists_isolated (v : Row (p E).d W) (l : Mixed.Source I S →₀ ℂ) :
    ∃ f : AdelicGroupPoints K (group K) → ℂ,
      ∀ q : Mixed.Target r (p E).d S →₀ ℂ,
        ∃ D : Probe M E r O a t «μ» dt v l q, D.f = f ∧ D.Isolated := by
  obtain ⟨f, hc, hs, he, hz⟩ := exists_entries M E (point v) (places r O)
    (localEntry E r O «μ» dt v l)
  refine ⟨f, fun q => ?_⟩
  let m := (multiplier r a t N v : ℂ)
  let y := Finsupp.linearCombination ℂ (Mixed.rows r (p E).d W) q v
  obtain ⟨h, hh, hu, hw⟩ := exists_matching_except M f hs ⟨E,point v⟩ (m⁻¹ * y)
  have hn : (places r O).outside (places r O).unit ≠ 0 := by
    rw [Selection.outside_unit]
    exact one_ne_zero
  have ht : m * SL2.torusValue h E (point v) = (places r O).outside (places r O).unit * y := by
    change SL2.torusValue h E (point v) = m⁻¹ * y at hu
    rw [hu, ← mul_assoc, mul_inv_cancel₀ (show m ≠ 0 from (multiplier r a t N v).ne_zero),
      Selection.outside_unit]
  exact ⟨⟨f, h, (places r O).unit, hs, hn, he, ht⟩, rfl, hc, hh, rfl, hz, hw⟩

variable {X : Type*} {m n : ℕ}
  (P : X → Mixed.Source I S →₀ ℂ) (Q : X → Mixed.Target r (p E).d S →₀ ℂ)
  (U : Fin m → X) (V : Fin n → Row (p E).d W)

/-- Simultaneous choice of the group tests for every proposed target family. -/
theorem exists_isolated_grid :
    ∃ F : Fin m → Fin n → AdelicGroupPoints K (group K) → ℂ,
      ∀ Q : X → Mixed.Target r (p E).d S →₀ ℂ,
        ∃ D : Probes M E r O a t «μ» dt P Q U V,
          ∀ i j, (D i j).f = F i j ∧ (D i j).Isolated := by
  choose F hF using fun i j => exists_isolated M E r O a t «μ» dt (V j) (P (U i))
  refine ⟨F, fun Q => ?_⟩
  choose D hD using fun i j => hF i j (Q (U i))
  exact ⟨D, hD⟩

variable {M E r O a t «μ» dt P Q U V}
  (G : Grid E r (N := N) a t «μ» dt P Q U V)
  {D : Probes M E r O a t «μ» dt P Q U V} (h : ∀ i j, (D i j).Isolated)
include G h

theorem Grid.matchesTori_iff :
    (∀ i j, M.MatchesTori (D i j).f (D i j).h) ↔
      ∀ x, Mixed.RegularAgreement r N a t «μ» dt W (P x) (Q x) :=
  (forall_congr' fun i => forall_congr' fun j => (h i j).matchesTori_iff).trans
    (G.agreement_iff D).symm

theorem Grid.obstruction_iff_value [Nonempty I] [BorelSpace (SL(2, ℝ))]
    [∀ i, («μ» i).IsHaarMeasure] (hW : IsOpen W)
    (R : Representatives T) (χ : Characters R) (hχ : IsObstructionFamily R χ) :
    (∀ i j, MatchesByObstruction R χ M (D i j).f (D i j).f (D i j).h) ↔
      ∀ (x : X) (w : LocalRow (p E).d W) (z : Points (radicands r (p E).d)),
        Mixed.value r ((P x).mapDomain (Mixed.transferPair r N a t «μ» dt)) w.val z =
          Mixed.value r (Q x) w.val z :=
  (forall_congr' fun i => forall_congr' fun j => (h i j).obstruction_iff R χ hχ).trans
    (G.values_iff D hW).symm

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
