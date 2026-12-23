import Langlands.Endoscopy.Weighted.OrdinaryInvariant
import Langlands.Endoscopy.Weighted.ToralUniform
import Langlands.Endoscopy.Weighted.InducedCharacter
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof

/-! # Constancy of weighted unit sums in a toral neighbourhood -/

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
    [IsNonarchimedeanLocalField F]

theorem LieSumData.value_eq_of_unitTerms {D E : LieSumData F} (m : D.Measures) (n : E.Measures)
    {a : D.C → ℂ} {b : E.C → ℂ} (q : D.C ≃ E.C)
    (ht : ∀ c, D.unitTerm m c = E.unitTerm n (q c)) (hw : ∀ c, a c = b (q c)) :
    D.value m a = E.value n b := by
  let := Fintype.ofFinite D.C
  let := Fintype.ofFinite E.C
  exact Fintype.sum_equiv q (fun c => a c * D.unitTerm m c)
    (fun c => b c * E.unitTerm n c) (fun c => congrArg₂ _ (hw c) (ht c))

variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e} {b : RegularParameter π ρ S}
    {X : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F

namespace LocalLieFamily

/-- A bijection simultaneously matching rational classes and their unit integrals. -/
def TermMatch (U : LocalLieFamily C e) (b b' : RegularParameter π ρ S)
    (X Y : ToralPoint D Ω) : Prop :=
  ∃ q : LeviClasses (U.y b) ≃ LeviClasses (U.y b'), ∀ c,
    U.ClassMatch b b' X Y c (q c) ∧
    (U.family.data b).unitTerm (U.family.measures b) c =
      (U.family.data b').unitTerm (U.family.measures b') (q c)

theorem TermMatch.value_eq {b' : RegularParameter π ρ S} {Y : ToralPoint D Ω}
    (ht : U.TermMatch b b' X Y)
    {a : (U.family.data b).C → ℂ} {a' : (U.family.data b').C → ℂ}
    (hw : ∀ c d, U.ClassMatch b b' X Y c d → a c = a' d) :
    U.family.value b a = U.family.value b' a' := by
  obtain ⟨q, hq⟩ := ht
  exact LieSumData.value_eq_of_unitTerms (U.family.measures b) (U.family.measures b') q
    (fun c => (hq c).2) (fun c => hw c _ (hq c).1)

namespace NearbyDepth
variable {N n : ℕ} (hN : U.NearbyDepth b X N) (hn : N ≤ n)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup →
      algebraicExtensionAddValuation F (SeparableClosure F) (d : SeparableClosure F) = 0)
    {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ}
    (hπ : ∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ)
    {b₀ b' : RegularParameter π' ρ S} (R : U.ScalarRealization b P b₀)
    {Y : ToralPoint D (SeparableClosure P.K)}
    (hx : toralOrbit S X = b.val)
    (hb₀ : toralOrbit S (P.values.comp X) = b₀.val) (hy : toralOrbit S Y = b'.val)
    (h : P.ToralMatch n X Y)

include hN hn hv hπ hb₀ hy h in
theorem termMatch : R.family.TermMatch b₀ b' (P.values.comp X) Y := by
  obtain ⟨q, hq⟩ := hN.exists_classEquiv hn hv hπ R hb₀ hy h
  refine ⟨q, fun c => ?_⟩
  have hc := (hq c (q c)).mp rfl
  exact ⟨hc, hN.unitTerm_eq hn hv hπ R hb₀ hy h hc⟩

include hN hn hv hπ hb₀ hy h in
theorem trivial_eq :
    R.family.family.value b₀ (fun _ => 1) = R.family.family.value b' (fun _ => 1) :=
  (hN.termMatch hn hv hπ R hb₀ hy h).value_eq (fun _ _ _ => rfl)

include hN hn hv hπ hx hb₀ hy h in
theorem value_eq {a : (R.family.family.data b₀).C → ℂ} {a' : (R.family.family.data b').C → ℂ}
    {χ : D.Y → ℂ} (ha : R.family.ChartValues b₀ (P.values.comp X) a χ)
    (ha' : R.family.ChartValues b' Y a' χ) :
    R.family.family.value b₀ a = R.family.family.value b' a' := by
  obtain ⟨_, hm⟩ := U.base_diagonalizes hx
  obtain ⟨_, _, _, _, _, _, he⟩ := hm.chart (toralRegular_of_toralOrbit b hx)
  have hr := h.rootComparison hv hπ b' hy he
  refine (hN.termMatch hn hv hπ R hb₀ hy h).value_eq (fun _ _ hc => ?_)
  exact hc.weight_eq hr hb₀ hy (toralRegular_of_toralOrbit b₀ hb₀) h.regular ha ha'

end NearbyDepth
end LocalLieFamily

namespace RootInduction
variable {σ : Γ →* D.datum.Aut} {M : Set D.I} {E : RootInduction ρ σ S M}
    {C' : LocalLevi π σ M} {L : LocalLieFamily C' e}
    {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ}
    {b₀ b' : RegularParameter π' ρ S} {Y : ToralPoint D (SeparableClosure P.K)}
    {N n : ℕ}

theorem nearby_character_eq (hN : L.NearbyDepth (E.image b) X N) (hn : N ≤ n)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup →
      algebraicExtensionAddValuation F Ω (d : Ω) = 0)
    (hπ : ∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ)
    (R : L.ScalarRealization (E.image b) P (E.image b₀))
    (hx : toralOrbit S X = b.val)
    (hb₀ : toralOrbit S (P.values.comp X) = b₀.val) (hy : toralOrbit S Y = b'.val)
    (h : P.ToralMatch n X Y)
    {a : (R.family.family.data (E.image b₀)).C → ℂ}
    {a' : (R.family.family.data (E.image b')).C → ℂ}
    (ha : E.IsCharacter R.family b₀ a) (ha' : E.IsCharacter R.family b' a') :
    R.family.family.value (E.image b₀) a = R.family.family.value (E.image b') a' :=
  hN.value_eq hn hv hπ R (E.projects b X hx) (E.projects b₀ _ hb₀) (E.projects b' _ hy) h
    (χ := E.inverseValue) (ha _ hb₀).2 (ha' _ hy).2

end RootInduction
end Langlands.Endoscopy.Weighted
