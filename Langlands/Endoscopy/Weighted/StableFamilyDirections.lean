import Langlands.Endoscopy.Weighted.PairedLargePeeling
import Langlands.Endoscopy.Weighted.LocalTorusSigns
import Langlands.Endoscopy.Weighted.InvariantLeviDirectionsProof

/-! # Invariant Levi directions from the full row of a stable family -/

noncomputable section
universe z u v w

namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction PrimeDescent LocalField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace StableLieFamily

variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {R : Set D.I}
  {h : IsLevi D σ R} {e : V ≃ₗ[ℝ] RealCocharacters D} (L : StableLieFamily h π e)

/-- Transport the cutting direction for the local Levi of the full row back
to the original character lattice. -/
def cutDirection : D.X →ₗ[ℤ] ℤ :=
  (L.Ci (full h)).invariantCut.choose.comp (L.A (full h)).restrict.e.symm.toLinearMap

theorem cutDirection_invariant (g : Γ) (x : D.X) :
    L.cutDirection ((σ g).weightEquiv x) = L.cutDirection x := by
  let A := L.A (full h)
  obtain ⟨y, rfl⟩ := A.restrict.e.surjective x
  rw [← A.action]
  unfold cutDirection
  simp only [A, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact (L.Ci (full h)).invariantCut.choose_spec.1 g y

theorem cutDirection_zero (i : D.I) : i ∈ R ↔ L.cutDirection (D.datum.root i) = 0 := by
  let A := L.A (full h)
  have hi : i ∈ (full h).val.val := by rw [full_val]; exact Set.mem_univ _
  obtain ⟨j, hj⟩ := A.index.surjective ⟨i, hi⟩
  have he : (A.index j).val = i := congrArg Subtype.val hj
  rw [← he, ← A.roots, ← A.root]
  unfold cutDirection
  simp only [A, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact (L.Ci (full h)).invariantCut.choose_spec.2 j

include L in
theorem invariantCut : InvariantCut σ R :=
  ⟨L.cutDirection, L.cutDirection_invariant, L.cutDirection_zero⟩

include L in
/-- A regular direction for the based action restricts to the chamber
direction inside the Levi. -/
theorem leviDirections (hb : ∀ g, (σ g).indexEquiv '' D.simple = D.simple) : LeviDirections σ R := by
  obtain ⟨y, hy, hr⟩ := (invariantLeviDirections σ R hb).1
  exact ⟨L.invariantCut, y, hy, fun i _ => hr i⟩

end StableLieFamily

variable {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {e : V ≃ₗ[ℝ] RealCocharacters A} (L : StableLieFamily M.levi₁ π e)
  (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))

/-- For the original stable families it suffices to construct the two block
comparisons and splitting data on the full interval over large stages. -/
theorem pairedLocalIdentity_of_peeling (p : ℕ) [Fact p.Prime] [CharP F p]
    (large : ρ.GoodAt p → ∀ (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e),
      ∃ r : ℕ, ∀ (P : UnramifiedStage F) [CharP P.K p], r < residueCardinality P.K →
        (PairedCut.splitting M hd he).PeelingAt.{z} P.K) :
    PairedLocalIdentity M L N p := by
  intro hp he hl hn b c H
  have hd := L.leviDirections (fun g => (ρ.compat g).1)
  obtain ⟨r, hr⟩ := large hp hd he
  exact PairedAt.of_large_peeling (PairedCut.splitting M hd he) p hp hl hn b c H r hr

end Langlands.Endoscopy.Weighted
