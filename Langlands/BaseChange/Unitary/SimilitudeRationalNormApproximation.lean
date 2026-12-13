import Langlands.BaseChange.Unitary.SimilitudeNearbyNorms
import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeRealizedLocalComparison
import Langlands.BaseChange.Unitary.SimilitudeRestrictedWeakApproximation

/-! # Rational approximation of a regular similitude norm -/

open AlgebraicGeometry CategoryTheory Filter NumberField Set Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "P" v => FinitePlaceGroupPoints k H v
local notation "upperLoc[" v ", " z "]" => atFinitePlace k H v (rational k H z)

/-- The two prescribed windows, extended by the whole group elsewhere. -/
def similitudeApproximationWindows (U₀ : Set (P D.v₀)) (U₁ : Set (P D.v₁))
    (v : Langlands.Global.FinitePlace k) : Set (P v) :=
  open Classical in
  if h : v = D.v₀ then h.symm ▸ U₀ else if h : v = D.v₁ then h.symm ▸ U₁ else Set.univ

/-- Weak approximation meets the two windows, and rational norm descent
supplies the rational stable parameter of the chosen upper point. -/
theorem exists_rationalNormParameter_in_windows
    (hCount : SimilitudeAdelicNormFibreCount D)
    {U₀ : Set (P D.v₀)} {U₁ : Set (P D.v₁)}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (hn₀ : U₀.Nonempty) (hn₁ : U₁.Nonempty)
    (hWin : ∀ u ∈ U₁, ∃ g : PlaceGroupPoints k G (.inr D.v₁),
      IsSimilitudeRegularAt iG D.v₁ true g ∧ IsSimilitudeStableNorm j τ l g u) :
    ∃ (δ : RationalGroupPoints k H) (g : RationalGroupPoints k G),
      upperLoc[D.v₀, δ] ∈ U₀ ∧ upperLoc[D.v₁, δ] ∈ U₁ ∧
      IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) ∧
      IsSimilitudeStableNorm (k := k) (F := k) j τ l g δ ∧
      IsSimilitudeAdelicNormClass j τ l g (rationalNormOne k H δ) := by
  classical
  let S : Finset (Langlands.Global.FinitePlace k) := {D.v₀, D.v₁}
  let U := similitudeApproximationWindows D U₀ U₁
  have hU₀ : U D.v₀ = U₀ := by
    dsimp only [U, similitudeApproximationWindows]
    rw [dite_eq_left rfl]
  have hU₁ : U D.v₁ = U₁ := by
    dsimp only [U, similitudeApproximationWindows]
    rw [dite_eq_right D.stabilizer_ne, dite_eq_left rfl]
  have hU (v : S) : IsOpen (U v.val) ∧ (U v.val).Nonempty := by
    obtain ⟨v, hv⟩ := v
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hU₀]
      exact ⟨h₀, hn₀⟩
    · rw [hU₁]
      exact ⟨h₁, hn₁⟩
  obtain ⟨δ, hδ⟩ := (D.restrictedWeakApproximation S).exists_mem_open
    (isOpen_set_pi Set.finite_univ fun v _ => (hU v).1)
    (Set.univ_pi_nonempty_iff.mpr fun v => (hU v).2)
  have hAt (v : Langlands.Global.FinitePlace k) (hv : v ∈ S) : upperLoc[v, δ] ∈ U v :=
    hδ ⟨v, hv⟩ (Set.mem_univ _)
  have hAt₀ := hAt D.v₀ (by simp [S])
  have hAt₁ := hAt D.v₁ (by simp [S])
  rw [hU₀] at hAt₀
  rw [hU₁] at hAt₁
  have htrace : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H δ) :=
    hWin _ hAt₁
  obtain ⟨g, hg, hgn, hga⟩ := hCount.1.1 δ htrace
  exact ⟨δ, g, hAt₀, hAt₁, hg, hgn, hga⟩

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n] {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

/-- An upper lift at the prescribed place can be approximated by a rational
upper point whose regular local norm parameter is as close as prescribed. -/
theorem exists_rationalNormParameter_near
    (Q : SimilitudeRealizedLocalComparison D E) (hCount : SimilitudeAdelicNormFibreCount D)
    {x₀ : E.base.G} {z : E.upper.G} (hx₀ : E.base.IsRegularSemisimple x₀) (hz : E.IsNormOf x₀ z)
    {V : Set E.base.G} (hV : V ∈ 𝓝 x₀)
    {U₁ : Set (P D.v₁)} (h₁ : IsOpen U₁) (hn₁ : U₁.Nonempty)
    (hWin : ∀ u ∈ U₁, ∃ g : PlaceGroupPoints k G (.inr D.v₁),
      IsSimilitudeRegularAt iG D.v₁ true g ∧ IsSimilitudeStableNorm j τ l g u) :
    ∃ (δ : RationalGroupPoints k H) (g : RationalGroupPoints k G) (x : E.base.G),
      x ∈ V ∧ E.base.IsRegularSemisimple x ∧ E.IsNormOf x (Q.upper.symm upperLoc[D.v₀, δ]) ∧
      upperLoc[D.v₁, δ] ∈ U₁ ∧ IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) ∧
      IsSimilitudeStableNorm (k := k) (F := k) j τ l g δ ∧
      IsSimilitudeAdelicNormClass j τ l g (rationalNormOne k H δ) := by
  have hnear := E.eventually_exists_norm_near hx₀ hz hV
  obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.mp hnear
  have hQ : (Q.upper.symm ⁻¹' W).Nonempty := ⟨Q.upper z, by
    change Q.upper.symm (Q.upper z) ∈ W
    rwa [Q.upper.symm_apply_apply]⟩
  obtain ⟨δ, g, hδ₀, hδ₁, hg, hgn, hga⟩ := exists_rationalNormParameter_in_windows D hCount
    (hW.preimage Q.upper.symm.continuous) h₁ hQ hn₁ hWin
  obtain ⟨x, hx, hxr, hxn⟩ := hWsub hδ₀
  exact ⟨δ, g, x, hx, hxr, hxn, hδ₁, hg, hgn, hga⟩

end

end Langlands.BaseChange.Unitary
