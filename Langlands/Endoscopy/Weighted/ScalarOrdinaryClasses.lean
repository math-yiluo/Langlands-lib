import Langlands.Endoscopy.Weighted.ScalarToralChart
import Langlands.Endoscopy.Weighted.ScalarClasses
import Langlands.Endoscopy.Weighted.OrdinaryChart
import Langlands.Endoscopy.Weighted.OrdinaryKernelProof
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof

/-! # Scalar extension on the classes of ordinary Lie sums -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open GeometricLie LocalDuality Representation
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {F E : Type u} [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient E Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {U : LocalLieFamily C e} {U' : LocalLieFamily C' e}
    {b : RegularParameter π ρ S} {b' : RegularParameter π' ρ S}
    {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure E)}

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure E

namespace OrdinaryChart

variable (A : OrdinaryChart U b X) (B : OrdinaryChart U' b' Y)

/-- The ordinary classes are indexed by torsion coinvariants admitting coroot lifts. -/
theorem ordinary_index (hM : IsQuasiSplit C.M) :
    IsOrdinaryIndex (Submodule.span ℤ (D.datum.coroot '' S))
      ((Coinvariants.mk (torusAction F Ω A.T)).comp A.cocharacters.toLinearMap) A.index :=
  isOrdinaryIndex (K := SeparableClosure F) (D := D) ordinaryKernel C.M hM (U.y b)
    A.T A.hm.1 A.j A.hj A.hm A.datum A.geometric A.d A.hd (U.orbit b).A S
    A.cocharacters A.coroots

theorem dual_action (σ : Gal(Ω/F)) (x : D.X) (y : D.Y) :
    D.datum.toLinearMap x (cocharacterAction (torusAction F Ω A.T) A.cocharacters σ y) =
      D.datum.toLinearMap (latticeAction A.characters σ⁻¹ x) y := by
  rw [← A.pairing, ← A.pairing]
  simp only [cocharacterAction, latticeAction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact latticePairing_galoisRepresentation_right F Ω A.T σ _ _

private theorem dual_subset
    (h : Set.range (latticeAction A.characters) ⊆ Set.range (latticeAction B.characters)) :
    Set.range (cocharacterAction (torusAction F Ω A.T) A.cocharacters) ⊆
      Set.range (cocharacterAction (torusAction E L B.T) B.cocharacters) := by
  rintro _ ⟨σ, rfl⟩
  obtain ⟨τ, ht⟩ := h (Set.mem_range_self σ⁻¹)
  refine ⟨τ⁻¹, LinearMap.ext fun y => ?_⟩
  apply D.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun x => ?_
  change D.datum.toLinearMap x (cocharacterAction _ B.cocharacters τ⁻¹ y) =
    D.datum.toLinearMap x (cocharacterAction _ A.cocharacters σ y)
  rw [B.dual_action, A.dual_action, inv_inv, ht]

/-- A common action image identifies the two sets of coroot relations. -/
theorem card_eq_of_range (hM : IsQuasiSplit C.M) (hN : IsQuasiSplit C'.M)
    (h : Set.range (latticeAction A.characters) = Set.range (latticeAction B.characters)) :
    Nat.card (LeviClasses (U.y b)) = Nat.card (LeviClasses (U'.y b')) := by
  have he := Set.Subset.antisymm (A.dual_subset B h.le) (B.dual_subset A h.ge)
  obtain ⟨q, -⟩ := (A.ordinary_index hM).equiv (B.ordinary_index hN)
    (coinvariants_eq_iff_of_range _ _ A.cocharacters B.cocharacters he)
  exact Nat.card_congr q

end OrdinaryChart

/-- A single modulus for monodromy and descent of transporters for this ordinary sum. -/
def scalarPeriod (U : LocalLieFamily C e) (b : RegularParameter π ρ S) : ℕ :=
  let := (U.orbit b).finite
  Nat.card Γ * Nat.card D.datum.weylGroup * classModulus Ω C.M (U.y b) (U.orbit b).A

theorem scalarPeriod_pos (U : LocalLieFamily C e) (b : RegularParameter π ρ S) :
    0 < U.scalarPeriod b := by
  let := (U.orbit b).finite
  have := Langlands.Ngo.finite_weylGroup D.datum
  exact Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos)
    (classModulus_pos Ω C.M (U.y b) (U.orbit b).A)

variable [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [Algebra F (SeparableClosure E)] [IsScalarTower F E (SeparableClosure E)]
    (j : SeparableClosure F ≃ₐ[F] SeparableClosure E)

/-- For a matching pair of parameters, geometric conjugacy of the base vectors
suffices to match all chosen rational representatives by Levi elements. -/
theorem scalar_classes (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj C.M ≅ C'.M)
    (hM : IsQuasiSplit C.M) (hN : IsQuasiSplit C'.M)
    (hπ : ∀ τ, π.proj (scalarRestriction j τ) = π'.proj τ)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω)) (hX : ToralRegular X)
    (hx : toralOrbit S X = b.val) (hy : toralOrbit S Y = b'.val) (hY : ∀ x, j (X x) = Y x)
    (hn : Module.finrank F E ≡ 1 [MOD U.scalarPeriod b])
    (hg : ∃ a : Points L C'.M, a • (extend L C'.M (U'.y b')).val =
      (extend L C'.M (scalarLie i (U.y b))).val) :
    ∃ q : LeviClasses (U.y b) ≃ LeviClasses (U'.y b'),
      ∀ c, ∃ n : rationalPoints C'.M,
        endpoint L C'.M (U'.y b') ((U'.orbit b').A.repr (q c)) =
        n • scalarLie i (endpoint Ω C.M (U.y b) ((U.orbit b).A.repr c)) := by
  let := (U.orbit b).finite
  let := (U'.orbit b').finite
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (weylUnitCentralizer _ C.P.toSplitPinning) b X hx
  obtain ⟨B⟩ := OrdinaryChart.nonempty U' (weylUnitCentralizer _ C'.P.toSplitPinning) b' Y hy
  unfold scalarPeriod at hn
  have hr := ToralChart.scalar_range j hX hW hπ hY
    (A.chart (conjugateToralChart S ρ π.proj C.P C.L.weight))
    (B.chart (conjugateToralChart S ρ π'.proj C'.P C'.L.weight))
    (hn.of_dvd (dvd_mul_right _ _))
  refine exists_scalar_class_equiv i Ω L (U.y b) (U'.y b') (U.orbit b).A (U'.orbit b').A
    A.j A.hj ?_ hg (A.card_eq_of_range B hM hN hr)
  exact Nat.Coprime.symm ((hn.of_dvd (dvd_mul_left _ _)).gcd_eq.trans (Nat.gcd_one_left _))

end Langlands.Endoscopy.Weighted.LocalLieFamily
