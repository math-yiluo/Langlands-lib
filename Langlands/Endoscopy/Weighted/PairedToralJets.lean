import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Langlands.Endoscopy.Weighted.ToralMatch

/-! # Transport of integral lifts at a common toral depth -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard LocalField toralCoordinate PrimeDescent
open scoped ValuativeRel TensorProduct

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {p : ℕ} [Fact p.Prime]

namespace PairedPoint
variable {K : Type*} [Field K] {X : ToralPoint A K} {Y : ToralPoint B K}

private theorem rational_apply {L : Type*} [AddCommGroup L] (a : L ≃ₗ[ℤ] L) (x : L) :
    ratMap L (a x) = a.baseChange ℤ ℚ _ _ (ratMap L x) := by
  change (1 : ℚ) ⊗ₜ[ℤ] a x = a.baseChange ℤ ℚ _ _ ((1 : ℚ) ⊗ₜ[ℤ] x)
  rw [LinearEquiv.baseChange_tmul]

theorem weyl (h : PairedPoint ψ X Y) {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x)) :
    PairedPoint ψ (weylPoint a X) (weylPoint b Y) := by
  intro x y hxy
  apply h (b⁻¹ x) (a⁻¹ y)
  rw [rational_apply, rational_apply, ← compatible_inv hab, hxy]

/-- The graph intertwines the fixed-orbit conditions even when two is not a unit. -/
theorem fixed [CharP K p] (hp : ψ.LatticeCompatible p) (h : PairedPoint ψ X Y)
    (M : LeviPair ρ) (g : Γ) (s : K →ₗ[ℤ] K)
    (hf : (toralOrbit M.first X).IsFixedBy (ρ.first g).weightEquiv s) :
    (toralOrbit M.second Y).IsFixedBy (ρ.second g).weightEquiv s := by
  intro Y' hy'
  obtain ⟨b, hb, rfl⟩ := toralOrbit_eq_iff.mp hy'.symm
  obtain ⟨a, ha, hab⟩ := leviPartnerLeft M b hb
  have hx : toralOrbit M.first (weylPoint a X) = toralOrbit M.first X :=
    (toralOrbit_eq_iff.mpr ⟨a, ha, rfl⟩).symm
  have hg := (h.weyl hab).weyl (ρ.compat g).2.2.1
  have hc : PairedPoint ψ (changePoint (ρ.first g).weightEquiv s (weylPoint a X))
      (changePoint (ρ.second g).weightEquiv s (weylPoint b Y)) :=
    fun x y hxy => congrArg s (hg x y hxy)
  obtain ⟨a', ha', he⟩ := toralOrbit_eq_iff.mp (hf _ hx)
  obtain ⟨b', hb', hab'⟩ := leviPartnerRight M a' ha'
  have hw := hc.weyl hab'
  rw [he] at hw
  exact toralOrbit_eq_iff.mpr ⟨b', hb', (PairedPoint.existsUnique p hp X).unique hw h⟩

/-- Clearing the pullback denominator costs no valuation in the given characteristic. -/
theorem lower_bound [CharP K p] (hp : ψ.LatticeCompatible p) (h : PairedPoint ψ X Y)
    (v : AddValuation K (WithTop ℝ)) {r : WithTop ℝ} (hx : ∀ x, r ≤ v (X x)) :
    ∀ y, r ≤ v (Y y) := by
  obtain ⟨d, f, _, hd, hf, -⟩ := denominator ψ p ((padicComparison ψ p).mpr hp)
  let := ZMod.algebra K p
  have hv : v (d : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) K)]
    exact LeviInvariantJet.constant (ZMod p) v (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  intro y
  have he := h (d • y) (f y) (by rw [map_nsmul, map_nsmul, hf])
  have hl := hx (f y)
  rwa [← he, map_nsmul, nsmul_eq_mul, AddValuation.map_mul, hv, zero_add] at hl

end PairedPoint

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharP F p]
  {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
  {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}
  {X' : ToralPoint A (SeparableClosure P.K)} {Y' : ToralPoint B (SeparableClosure P.K)} {n : ℕ}

namespace PrimeDescent.UnramifiedStage.ToralMatch

theorem paired (hp : ψ.LatticeCompatible p) (h : P.ToralMatch n X X')
    (hxy : PairedPoint ψ X Y) (hxy' : PairedPoint ψ X' Y')
    (hy : RootJetDepth (algebraicExtensionAddValuation F (SeparableClosure F)) Y n) :
    P.ToralMatch n Y Y' := by
  have : CharP (SeparableClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (SeparableClosure F)).injective p
  have hd : PairedPoint ψ (pullValues P.closureEquiv X' - X) (pullValues P.closureEquiv Y' - Y) := by
    intro x y he
    simp only [LinearMap.sub_apply, hxy x y he]
    apply congrArg (· - X y)
    apply P.closureEquiv.injective
    rw [pullValues_apply, pullValues_apply, hxy' x y he]
  exact ⟨hy, hd.lower_bound hp _ h.jet⟩

/-- A lift of the second point in a pair, over an unramified stage. The new
representative is paired with the first lift and has the original jet depth. -/
structure PairedLift (P : UnramifiedStage F) [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] (M : LeviPair ρ) (n : ℕ)
    (Y : ToralPoint B (SeparableClosure F)) (X' : ToralPoint A (SeparableClosure P.K))
    {π' : UnramifiedQuotient P.K Γ} (c' : RegularParameter π' ρ.second M.second)
    (Y' : ToralPoint B (SeparableClosure P.K)) : Prop where
  rep : toralOrbit M.second Y' = c'.val
  integral : c'.Integral
  pair : PairedPoint ψ X' Y'
  nearby : P.ToralMatch n Y Y'

/-- The second lift is an integral rational regular parameter and has the
same accuracy as the first lift. -/
theorem exists_paired (hp : ψ.LatticeCompatible p) (h : P.ToralMatch n X X')
    (hxy : PairedPoint ψ X Y)
    (hy : RootJetDepth (algebraicExtensionAddValuation F (SeparableClosure F)) Y n)
    {π' : UnramifiedQuotient P.K Γ} {b' : RegularParameter π' ρ.first M.first}
    (hb : b'.Integral) (hx : toralOrbit M.first X' = b'.val) :
    ∃ (c' : RegularParameter π' ρ.second M.second) (Y' : ToralPoint B (SeparableClosure P.K)),
      PairedLift P M n Y X' c' Y' := by
  have : CharP (SeparableClosure P.K) p := charP_of_injective_algebraMap
    (algebraMap F (SeparableClosure P.K)).injective p
  obtain ⟨Y', hxy'⟩ := (PairedPoint.existsUnique p hp X').exists
  have hm := h.paired hp hxy hxy' hy
  have hf (σ : Gal(SeparableClosure P.K/P.K)) :=
    hxy'.fixed hp M (π'.proj σ) (galoisValues σ) (by rw [hx]; exact b'.property.2 σ)
  let c' : RegularParameter π' ρ.second M.second :=
    ⟨toralOrbit M.second Y', ⟨Y', rfl, hm.regular⟩, hf⟩
  exact ⟨c', Y', rfl, ⟨Y', rfl, hxy'.lower_bound hp _ ((b'.integral_iff hx).mp hb)⟩, hxy', hm⟩

end PrimeDescent.UnramifiedStage.ToralMatch
end Langlands.Endoscopy.Weighted
