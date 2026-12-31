import Langlands.Representation.RealReductive.DiagonalCorootNorm
import Langlands.Representation.RealReductive.VoganUnitaryEstimate

/-! # Compact highest weights in unitary subrepresentations for a diagonal pair -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.DiagonalCartan
open Langlands.Algebra.HarishChandra Zuckerman
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {H : LieSubalgebra ℂ R.kAlgebra} {K : LieSubalgebra ℂ R.complexLieAlgebra}
  (P : DiagonalCartan R.kAlgebra.incl H K)
  {π : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{v,z} G}

/-- An infinitesimal character with a parameter imaginary on the anti-diagonal
of the imaginary compact Cartan has a bounded compact highest weight in every
nonzero unitarily embedded subrepresentation. -/
theorem exists_highest_of_embedding (hH : IsSplitCartan H) (hK : IsSplitCartan K)
    (hb : ∀ t : H, compactConj R t ∈ H) {Y : H} (hr : IsRealRegular H Y)
    (hy : compactConj R Y = -Y.val) {Λ : Module.Dual ℂ K}
    {ψ : R.envelopingCenter →ₐ[ℂ] ℂ} (hp : IsHarishChandraParameter K Λ ψ)
    (hχ : HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet ψ)
    (hz : ∀ h : H, compactConj R h.val = -h.val → (Λ (P.T.symm (h,-h))).re = 0)
    (hu : π.IsUnitary) (T : τ.Space →ₗᵢ[ℂ] π.Space)
    (ht : ∀ g x, T (τ.action g x) = π.action g (T x)) (hn : Nontrivial τ.Space) :
    ∃ μ x, IsHighest ((hilbertPairModule R τ).lieAction.comp R.kAlgebra.incl) Y μ x ∧
      corootNormSq hH μ ≤ corootNormSq hH (P.restrictWeight Λ) := by
  have ht' : τ.IsUnitary := by
    intro g x y
    rw [← T.inner_map_map,ht,ht,hu,T.inner_map_map]
  have : Nontrivial τ.toFrechet.Space := hn
  let _ : Nontrivial (hilbertSubspace R τ) := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro he
    have hc : IsClosed ((⊥ : Submodule ℂ τ.toFrechet.Space) : Set τ.toFrechet.Space) := by
      rw [Submodule.bot_coe]
      exact isClosed_singleton
    have hd := topologicalClosure_harishChandraSpace R τ.toFrechet
    change harishChandraSpace R τ.toFrechet = ⊥ at he
    rw [he,hc.submodule_topologicalClosure_eq] at hd
    exact bot_ne_top hd
  obtain ⟨ρ,d,hd,hs⟩ := hχ
  have hscalar : HasSpecifiedInfinitesimalCharacter R (hilbertLie R τ) ψ :=
    hs.of_linearIsometry R (π₁ := τ) (π₂ := π) T ht
      (isHarishChandraModuleOf_harishChandra R τ.toFrechet) hd
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  have hl := hilbertLie_locallyFinite R τ
  obtain ⟨μ,hm⟩ := exists_lowestShifted hH B hl hr
  obtain ⟨x,hx⟩ := hm.1
  refine ⟨μ,x,hx,P.lowest_le hH (compactUnitaryForm R ht') hK hb hy hl hr hm hp ?_ ?_⟩
  · intro z v
    rw [hscalar z,Module.algebraMap_end_apply]
    rfl
  · intro i
    obtain ⟨hl,hr⟩ := P.restrictWeight_coroot hH hb hz i
    exact hl.trans hr.symm

end Langlands.RealReductive.VoganLieResolution.DiagonalCartan
