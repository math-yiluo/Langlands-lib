import Langlands.Endoscopy.Weighted.LocalAuxiliaryBlocks
import Langlands.Endoscopy.Weighted.ScalarIdentity

/-! # Auxiliary blocks after unramified extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.LocalData
open Nonstandard PrimeDescent LocalField
open scoped ValuativeRel

universe u x y z a b c v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}
  (L : E.LocalData A π e) {p : ℕ} [Fact p.Prime] [CharP F p]
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (hc : E.HasChamber) (he : InvariantFrame σ e) (b : IntegralRegularParameter π ρ S)

/-- At a fixed integral parameter one may enlarge both the residue bound and
the degree modulus. The places and scalar realizations may vary at each stage. -/
structure LargeAuxiliary where
  N : ℕ
  m : ℕ
  hm : 0 < m
  compare : ∀ (P : UnramifiedStage F) [CharP P.K p]
      [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
      (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]),
    Module.finrank F P.K ≡ 1 [MOD L.diagramPeriod b.val] →
    Module.finrank F P.K ≡ 1 [MOD m] → N < residueCardinality P.K →
    InfinityCartan D (ResidueField P.K) →
    ∃ R : L.ScalarDiagram b.val P (P.parameter hn b.val),
      ∃ (Place : Type z) (Q : PlacePartition Place) (X : R.data.Auxiliary.{u,x,y} hw hg hc he),
        X.Compares R.normalized R.normalized_rows (P.parameter hn b.val) Q

variable {L hw hg hc he b}

/-- Apply the two comparisons and cancellation upstairs, then descend the
equation at the single parameter by the scalar congruences. -/
theorem LargeAuxiliary.equation (T : L.LargeAuxiliary.{u,x,y,z} hw hg hc he b)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    (hf : ∀ (P : UnramifiedStage F) [CharP P.K p] (π' : UnramifiedQuotient P.K Γ),
      LocalFaceModelStatement.{u,v,a,b,c} π' p) :
    L.Equation b.val := by
  refine L.equation_of_large_stages b.val p hw h hi T.N T.m T.hm ?_
  intro P _ _ _ hn hd hm hq t
  obtain ⟨R, Place, Q, X, hx⟩ := T.compare P hn hd hm hq t
  exact ⟨R, X.equation R.normalized R.normalized_rows _ Q (hf P _) hx⟩

theorem standard_of_large_auxiliary (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hf : ∀ (P : UnramifiedStage F) [CharP P.K p] (π' : UnramifiedQuotient P.K Γ),
      LocalFaceModelStatement.{u,v,a,b,c} π' p)
    (ha : ∀ (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
      (hc : E.HasChamber) (he : InvariantFrame σ e),
      L.U.Normalized → (∀ i, (L.Ui i).Normalized) → ∀ b : IntegralRegularParameter π ρ S,
      Nonempty (L.LargeAuxiliary.{u,x,y,z} hw hg hc he b)) :
    StandardLocalIdentity L p := by
  intro hw hg hc he h hi b
  obtain ⟨T⟩ := ha hw hg hc he h hi b
  exact T.equation h hi hf

end Langlands.Endoscopy.Weighted.RootInduction.LocalData
