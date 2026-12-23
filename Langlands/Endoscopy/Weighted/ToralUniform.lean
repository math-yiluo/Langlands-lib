import Langlands.Endoscopy.Weighted.ToralLocus
import Langlands.Endoscopy.Weighted.PrincipalSquareRoot
import Langlands.Endoscopy.Weighted.ScalarRealization

/-! # A common depth for all weighted unit terms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard LocalField PrimeDescent toralCoordinate
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}

local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

namespace PrimeDescent.UnramifiedStage
variable {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] {X : ToralPoint D (SeparableClosure F)}
    {Y : ToralPoint D (SeparableClosure P.K)} {n : ℕ}

theorem ToralMatch.upper_root_eq (h : P.ToralMatch n X Y) (i : D.I) :
    algebraicExtensionAddValuation P.K (SeparableClosure P.K)
      (P.values.comp X (D.datum.root i)) =
    algebraicExtensionAddValuation P.K (SeparableClosure P.K) (Y (D.datum.root i)) := by
  let a := D.datum.root i
  have he := h.root_eq i
  rw [← pullValues_apply P.closureEquiv Y (D.datum.root i)]
  exact le_antisymm ((P.valuation_le_iff (X a) (pullValues P.closureEquiv Y a)).mpr he.ge)
    ((P.valuation_le_iff (pullValues P.closureEquiv Y a) (X a)).mpr he.le)

end PrimeDescent.UnramifiedStage

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e) (b : RegularParameter π ρ S)

/-- One bound for all upper rational classes in every scalar realization. -/
def NearbyDepth (X : ToralPoint D Ω) (N : ℕ) : Prop :=
  ∀ {n : ℕ}, N ≤ n →
    (∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → (ν) (d : Ω) = 0) →
    ∀ {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
      [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ},
      (∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ) →
      ∀ {b₀ b' : RegularParameter π' ρ S} (R : U.ScalarRealization b P b₀)
        {Y : ToralPoint D (SeparableClosure P.K)}, toralOrbit S Y = b'.val →
        P.ToralMatch n X Y → ∀ c : LeviClasses (R.family.y b₀), ∃ z,
          R.upper.IntegralPair (P.values.comp X) Y (R.family.leviPoint b₀ c) z

theorem exists_nearbyDepth {X : ToralPoint D Ω} (hx : toralOrbit S X = b.val)
    (hX : ToralRegular X) : ∃ N, U.NearbyDepth b X N := by
  classical
  choose m hm using fun c => U.diagonalizes b c hx
  choose T a ha N hN using fun c => (hm c).nearby hX
  let := (U.orbit b).finite
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, ?_⟩
  intro n hn hv P _ _ π' hπ b₀ b' R Y hy h c
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation P.K) :=
    { val_isEquiv_comap := by
        intro x y
        change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
          ValuativeRel.valuation P.K (algebraMap F P.K x) ≤
            ValuativeRel.valuation P.K (algebraMap F P.K y)
        simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle] }
  let q : LeviClasses (U.y b) ≃ LeviClasses (R.family.y b₀) := R.comparison.classes
  obtain ⟨i, rfl⟩ := q.surjective c
  obtain ⟨r, hr⟩ := R.comparison.conjugate i
  have hi : N i ≤ n := le_trans (hM (Set.mem_range_self i)) hn
  obtain ⟨y, hdiag, hl⟩ := hN i P Y (h.action hv hπ b' hy (ha i)) (h.lower hi)
  have hr' : ToralRegular (P.values.comp X) := fun j =>
    (map_ne_zero P.closureEquiv).mpr (hX j)
  have hp := LocalLevi.IntegralPair.of_stage (hm i) hdiag hl R.comparison.alignment R.sep
    R.comparison.integral (fun _ => rfl) hr' h.regular
  change ∃ z, R.upper.IntegralPair _ _ (R.family.leviPoint b₀ (R.comparison.classes i)) z
  rw [hr]
  exact ⟨_, hp.smul r⟩

namespace NearbyDepth
variable {U b} {X : ToralPoint D (SeparableClosure F)} {N n : ℕ}
    (hN : U.NearbyDepth b X N) (hn : N ≤ n)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup →
      algebraicExtensionAddValuation F (SeparableClosure F) (d : SeparableClosure F) = 0)
    {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ}
    (hπ : ∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ)
    {b₀ b' : RegularParameter π' ρ S} (R : U.ScalarRealization b P b₀)
    {Y : ToralPoint D (SeparableClosure P.K)}
    (hb₀ : toralOrbit S (P.values.comp X) = b₀.val) (hy : toralOrbit S Y = b'.val)
    (h : P.ToralMatch n X Y)

include hN hn hv hπ hy h in
theorem integralMatch {c : LeviClasses (R.family.y b₀)} {d : LeviClasses (R.family.y b')}
    (hc : R.family.ClassMatch b₀ b' (P.values.comp X) Y c d) :
    R.family.IntegralMatch b₀ b' (P.values.comp X) Y c d := by
  obtain ⟨z, hz⟩ := hN hn hv hπ R hy h c
  exact hc.integralMatch hz (one_smul _ _).symm

include hN hn hv hπ hb₀ hy h in
theorem unitTerm_eq {c : LeviClasses (R.family.y b₀)} {d : LeviClasses (R.family.y b')}
    (hc : R.family.ClassMatch b₀ b' (P.values.comp X) Y c d) :
    (R.family.family.data b₀).unitTerm (R.family.family.measures b₀) c =
      (R.family.family.data b').unitTerm (R.family.family.measures b') d :=
  (hN.integralMatch hn hv hπ R hy h hc).unitTerm_eq R.normalized.standard hb₀ hy h.upper_root_eq

include hN hn hv hπ hb₀ hy h in
theorem exists_classEquiv :
    ∃ q : LeviClasses (R.family.y b₀) ≃ LeviClasses (R.family.y b'),
      ∀ c d, q c = d ↔ R.family.ClassMatch b₀ b' (P.values.comp X) Y c d := by
  obtain ⟨_, hm⟩ := R.family.base_diagonalizes hb₀
  obtain ⟨c, -⟩ := R.family.class_of_diagonalizes hb₀ hm
  obtain ⟨_, hz⟩ := hN hn hv hπ R hy h c
  exact R.family.exists_classEquiv hb₀ hy hz.1

end NearbyDepth
end LocalLieFamily
end Langlands.Endoscopy.Weighted
