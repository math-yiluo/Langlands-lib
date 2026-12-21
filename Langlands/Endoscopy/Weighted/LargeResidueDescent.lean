import Langlands.Endoscopy.Weighted.ScalarDiagram
import Langlands.Endoscopy.Weighted.InfinityCartan

/-! # Reduction to extensions admitting a regular Cartan value at infinity -/

noncomputable section
universe u v w

namespace Langlands.Endoscopy.Weighted
open Nonstandard PrimeDescent LocalField
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}

/-- A choice of regular split Cartan value over the residue field of a sufficiently
large unramified stage, at the given equal characteristic. -/
def PrimeDescent.UnramifiedStage.infinityCartan (P : UnramifiedStage F) (p : ℕ)
    [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hq : Nat.card D.I < residueCardinality P.K) : InfinityCartan D (ResidueField P.K) := by
  have : CharP P.K p := charP_of_injective_algebraMap (algebraMap F P.K).injective p
  have hp : (p : ↥𝒪[P.K]) = 0 := by
    apply Subtype.ext
    simp
  have : CharP (ResidueField P.K) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (IsLocalRing.residue ↥𝒪[P.K]), hp, map_zero])
  have hu : IsUnit (Nat.card D.datum.weylGroup : ResidueField P.K) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (ResidueField P.K) p]
  exact (InfinityCartan.nonempty D (ResidueField P.K) hu hq).some

namespace RootInduction.LocalData

/-- Descent to a local datum from sufficiently large unramified stages.
The compatibility condition concerns just the character on the ordinary family. -/
theorem standard_of_large_residue (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (N : ℕ)
    (large : ∀ (P : UnramifiedStage F) [CharP P.K p], N < residueCardinality P.K →
      InfinityCartan D (ResidueField P.K) → ∀ {π' : UnramifiedQuotient P.K Γ}
        (L' : E.LocalData A π' e), StandardLocalIdentity L' p)
    (compatible : L.U.Normalized → IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) →
      ∀ (b : RegularParameter π ρ S) (P : UnramifiedStage F)
        [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
        (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]),
        Module.finrank F P.K ≡ 1 [MOD L.U.scalarPeriod (E.image b)] →
        ∀ (R : L.ScalarDiagram b P (P.parameter hn b)) c,
          L.character b c = R.data.character (P.parameter hn b) (R.ordinary.comparison.classes c)) :
    StandardLocalIdentity L p := by
  intro hw hg hch he hU hUi b
  have hu : IsUnit (Nat.card D.datum.weylGroup : F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff F p]
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
    simpa only [map_natCast] using hu.map (algebraMap F (SeparableClosure F))
  refine L.equation_of_scalar_lifts b.val hU.standard (fun i => (hUi i).standard)
    (Nat.mul_pos (Nat.card_pos (α := Γ)) (L.diagramPeriod_pos b.val)) (max N (Nat.card D.I)) ?_
  intro P hd
  let : Algebra F (SeparableClosure P.K) := Algebra.compHom _ (algebraMap F P.K)
  let : IsScalarTower F P.K (SeparableClosure P.K) := IsScalarTower.of_algebraMap_eq' rfl
  have hn := hd.of_dvd (dvd_mul_right _ _)
  have hm := hd.of_dvd (dvd_mul_left _ _)
  obtain ⟨R⟩ := L.scalarDiagram_nonempty b.val P hU hUi hW hn hm
  have hc := compatible hU hW b.val P hn (hm.of_dvd (L.ordinary_dvd_diagramPeriod b.val)) R
  refine ⟨R.toScalarLift hc, fun hq => ?_⟩
  have : CharP P.K p := charP_of_injective_algebraMap (algebraMap F P.K).injective p
  obtain ⟨hN, hD⟩ := max_lt_iff.mp hq
  exact large P hN (P.infinityCartan p hw hD) R.data hw hg hch he R.normalized R.normalized_rows
    ⟨P.parameter hn b.val, (P.parameter_integral_iff hn b.val).mpr b.property⟩

end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
