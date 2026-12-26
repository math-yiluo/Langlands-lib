import Langlands.Endoscopy.Weighted.DiagonalTransverseModel

/-! # Reduction to equations at transverse sections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v t w
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r]

namespace DiagonalModel
variable (B : E.DiagonalModel π r) {Z : ToralPoint D (SeparableClosure F)} {N : ℕ}

/-- The local equation at every integral parameter represented by a transverse tuple
of sections in a given degree with a given jet. -/
def TransverseEquation (J : B.Jet Z N) (m : ℕ) (L : E.LocalData A π e) : Prop :=
  ∀ (R : TameResultant B.k D.datum E.endoscopicDatum) x, J.Sections m x →
    Transverse.{u,v,t} B R x → ∀ b, B.Represents x b → b.Integral → L.Equation b

end DiagonalModel

local notation "Ω" => SeparableClosure F

/-- It suffices to prove the equations on transverse tuples for arbitrarily large
section degrees. The residue bound can depend on the jet and section degrees. -/
theorem LocalData.standard_of_transverse (L : E.LocalData A π e) (p : ℕ)
    [Fact p.Prime] [CharP F p]
    (large : (¬ p ∣ Nat.card D.datum.weylGroup) → (¬ p ∣ Nat.card Γ) →
      E.HasChamber → InvariantFrame σ e →
      ∀ r : ℕ, ∀ [NeZero r], 1 < r → (¬ p ∣ r) → Nat.card Γ ∣ r →
      ∀ N m₀ : ℕ, ∃ m ≥ m₀, ∃ q : ℕ, ∀ (Q : UnramifiedStage F) [CharP Q.K p],
        q < residueCardinality Q.K → InfinityCartan D (ResidueField Q.K) →
        ∀ {π' : UnramifiedQuotient Q.K Γ} (T : E.LocalData A π' e),
        T.U.Normalized → (∀ i, (T.Ui i).Normalized) →
        ∀ (B : E.DiagonalModel π' r), Module.finrank B.k B.K = DiagonalTwist.splittingDegree r →
        ∀ (Z : ToralPoint D (SeparableClosure Q.K)) (J : B.Jet Z N),
        B.Liftable J → DiagonalModel.TransverseEquation.{u,v,t,w} B J m T) :
    StandardLocalIdentity L p := by
  apply L.standard_of_nearby_stages p
  intro hw hg hc hf hu hi b hb X hx n _ hd
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hW : IsUnit (Nat.card D.datum.weylGroup : Ω) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff Ω p]
  let r := (p + 1) * Nat.card Γ
  obtain ⟨hr, hp, hΓ⟩ := DiagonalTwist.degree_choice p hg
  let : NeZero r := ⟨ne_of_gt (Nat.zero_lt_of_lt hr)⟩
  let N := leviJetOrder S n
  obtain ⟨m, hm, q, hq⟩ := large hw hg hc hf r hr hp hΓ N
    (max (DiagonalTwist.splittingDegree r * (r-1) + (N+1) + 1) (N+1+1+r))
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm
  obtain ⟨s, hs⟩ := DiagonalModel.exists_transverse.{u,v,t} E r N m hm₁ hm₂
  refine ⟨max (max q s) (r * Nat.card D.I), 1, one_pos, ?_⟩
  intro Q _ _ _ hn hperiod _ hsize hinfty
  obtain ⟨hqs, hsize'⟩ := max_lt_iff.mp hsize
  obtain ⟨hq', hs'⟩ := max_lt_iff.mp hqs
  obtain ⟨T⟩ := L.scalarDiagram_nonempty b Q hu hi hW hn hperiod
  obtain ⟨B, hB⟩ := DiagonalModel.exists_fixedDegree E (Q.quotient π hn) p hw hr hp hΓ hsize'
  obtain ⟨J⟩ := B.jet_nonempty ((Q.parameter_integral_iff hn b).mpr hb) (Q.parameter_rep hn hx) N
  have hJ : B.Liftable J := liftable hW hb hx hd
  have : CharP B.k p := (algebraMap B.k Q.K).charP (algebraMap B.k Q.K).injective p
  have hW' : IsUnit (Nat.card D.datum.weylGroup : B.k) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff B.k p]
  obtain ⟨R⟩ := E.exists_resultant hW'
  obtain ⟨x, hsec, htr⟩ := hs B hs' hB R J hJ
  obtain ⟨c, hrep, hint⟩ := hJ.lift m x hsec
  have heq := hq Q hq' hinfty T.data T.normalized T.normalized_rows B hB _ J hJ
  exact ⟨T, T.nearby_of_sectionEquation hW hb hx hd (B := B) (J := J)
    ⟨m, x, hsec, c, hrep, hint, heq R x hsec htr c hrep hint⟩⟩

end Langlands.Endoscopy.Weighted.RootInduction
