import Langlands.Endoscopy.GeometricTransfer.KColumnConjugacy

/-! # Lifting functions on regular elliptic tori to cuspidal K-space tests -/

noncomputable section
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer KOrbital RealCusp

universe t
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {m : Z.diagram.Rows}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (D : Z.SourceRows) (X : Coordinates.{0,0,0,t} Z.diagram m) (B : X.Tori)
  (patches : Set X.Patch) (τ : SmoothInvariant C P)

/-- A system of representatives for local source descent. The chosen set of
vanishing columns need only pull back to a dense set in each proper Levi. -/
structure SourceRows.EllipticChart where
  off : Set (Column K)
  dense : ∀ p, DenseColumns (Z.components p) (D.pull p off)
  parameter : B.X → P
  continuous : Continuous parameter
  agrees : ∀ i, τ.index (X.orbit (X.rep i)) = parameter (B.source (X.rep i))
  conjugate : ∀ p, Conjugate C (X.orbit (X.rep (X.loc p))) (X.orbit p) (X.weight p)
  related : ∀ p, X.relate (X.rep (X.loc p)) p (X.weight p)

namespace SourceRows.EllipticChart
variable {D X B τ} (A : D.EllipticChart X B τ)

/-- Parameter values at which the prescribed representative values occur. -/
def parameters (φ : X.P → ℂ) : Set P :=
  {u | ∃ i, τ.index (X.orbit (X.rep i)) = u ∧ φ (X.rep i) ≠ 0}

include A in
theorem compact_closure {φ : X.P → ℂ} (h : B.Bounded φ) :
    IsCompact (closure (parameters (τ := τ) (X := X) φ)) := by
  obtain ⟨s, hs, hv⟩ := h
  apply IsCompact.of_isClosed_subset (hs.image A.continuous) isClosed_closure
  apply closure_minimal _ (hs.image A.continuous).isClosed
  rintro _ ⟨i, rfl, hi⟩
  exact ⟨_, hv _ hi, (A.agrees i).symm⟩

/-- Only a local test is required, and only over the closure of the
nonzero representative parameters. No cuspidality is imposed on that test. -/
def Germs : Prop := ∀ φ, B.Bounded φ → X.Covariant φ → (∀ d ∈ patches, d.Regular φ) →
  ∀ u ∈ closure (parameters (τ := τ) (X := X) φ), ∃ U ∈ 𝓝 u, ∃ x : I C,
    (∀ i, τ.index (X.orbit (X.rep i)) ∈ U →
      (KOrbital.invariant C).tests.eval (X.orbit (X.rep i)) x = φ (X.rep i)) ∧
    ∀ q ∈ A.off, τ.index q ∈ U → (KOrbital.invariant C).tests.eval q x = 0

variable {patches A} [FiniteDimensional ℝ P]

theorem Germs.realize (H : A.Germs patches) (φ : X.P → ℂ) (hb : B.Bounded φ)
    (hc : X.Covariant φ) (hr : ∀ d ∈ patches, d.Regular φ) :
    ∃ x ∈ Z.diagram.cuspidal, ∀ p, (KOrbital.invariant C).tests.eval (X.orbit p) x = φ p := by
  let s := parameters (τ := τ) (X := X) φ
  let J := (Σ a, X.I a) ⊕ ↥A.off
  let q : J → Column K := Sum.elim (fun i => X.orbit (X.rep i)) Subtype.val
  let v : J → ℂ := Sum.elim (fun i => φ (X.rep i)) (fun _ => 0)
  have bound : ∀ j, v j ≠ 0 → τ.index (q j) ∈ closure s := by
    rintro (i | z) hn
    · exact subset_closure ⟨i, rfl, hn⟩
    · exact (hn rfl).elim
  obtain ⟨x, hx⟩ := τ.glue q v ⟨closure s, A.compact_closure hb, bound⟩ (by
    intro u
    by_cases hu : u ∈ closure s
    · obtain ⟨U, hU, y, hy, hz⟩ := H φ hb hc hr u hu
      refine ⟨U, hU, y, ?_⟩
      rintro (i | z)
      · exact hy i
      · exact hz z.val z.property
    · refine ⟨(closure s)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hu, 0, ?_⟩
      intro j hj
      rw [map_zero]
      exact (not_ne_iff.mp (mt (bound j) hj)).symm)
  refine ⟨x, (Z.mem_cuspidal x).mpr (fun p => SourceRows.constant_zero (A.dense p) ?_), ?_⟩
  · exact fun r hr => hx (.inr ⟨r, hr⟩)
  · intro p
    have he : (KOrbital.invariant C).tests.eval (X.orbit (X.rep (X.loc p))) x =
        φ (X.rep (X.loc p)) := hx (.inl (X.loc p))
    rw [(A.conjugate p).eval x, he]
    exact (hc _ _ _ (A.related p)).symm

end SourceRows.EllipticChart
end Langlands.Endoscopy.GeometricTransfer.KDiagram
