import Langlands.GroupScheme.KottwitzKillingZeroWeightStatement
import Langlands.GroupScheme.KottwitzKillingHyperbolic
import Langlands.GroupScheme.KottwitzTraceFilling
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Rational.GenericTorusCocharacter

/-! # Killing form comparison via the zero weights of split tori -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Module

namespace Langlands.GroupScheme
namespace KottwitzHilbert

variable {K : Type u} [Field K] [CharZero K]

private theorem extend_comparison {V W X Y P Q : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    {r : ℕ} {a : X → K} {b : Y → K} (h : TraceDecomposition r a b)
    (ha : ∀ x, a (-x) = a x) (hb : ∀ y, b (-y) = b y)
    (f : V → K) (g : W → K) (hd : finrank K V = finrank K W)
    (e : (X × (P × Dual K P)) ≃ₗ[K] V) (d : (Y × (Q × Dual K Q)) ≃ₗ[K] W)
    (he : ∀ z, f (e z) = a z.1 + 2 * z.2.2 z.2.1)
    (hd' : ∀ z, g (d z) = b z.1 + 2 * z.2.2 z.2.1) :
    TraceDecomposition r f g := by
  have hxy := (h.fill (F := K) LinearMap.id (fun x => ⟨x, rfl⟩) ha hb).1
  have hpq : finrank K P = finrank K Q := by
    have dim := e.finrank_eq.trans (hd.trans d.finrank_eq.symm)
    simp [finrank_prod] at dim
    omega
  let u := LinearEquiv.ofFinrankEq P Q hpq
  let t := u.symm.prodCongr u.dualMap
  have ht : TraceDecomposition 0 (fun z : P × Dual K P => 2 * z.2 z.1)
      (fun z : Q × Dual K Q => 2 * z.2 z.1) := by
    have h0 := (TraceDecomposition.same (fun z : P × Dual K P => 2 * z.2 z.1)).change
      (LinearEquiv.refl K _) t
    simpa [Function.comp_def, t] using h0
  have h' := (h.sum ht).change e.symm d.symm
  have hf : (fun z : X × (P × Dual K P) => a z.1 + 2 * z.2.2 z.2.1) ∘ e.symm = f := by
    funext v
    simpa using (he (e.symm v)).symm
  have hg : (fun z : Y × (Q × Dual K Q) => b z.1 + 2 * z.2.2 z.2.1) ∘ d.symm = g := by
    funext w
    simpa using (hd' (d.symm w)).symm
  rwa [hf, hg] at h'

open scoped Lie.FieldLie

set_option maxHeartbeats 1200000 in
private theorem split_killing {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of K))} (hS : IsSplitTorus S.toGrp)
    (i : S.toGrp ⟶ G) :
    ∃ (P : Submodule K (Additive (lieKernel G K)))
      (e : (weightSpace i 0 × (P × Dual K P)) ≃ₗ[K] Additive (lieKernel G K)), ∀ z,
      killingForm K _ (e z) (e z) =
        killingForm K (Additive (lieKernel G K)) z.1.val z.1.val + 2 * z.2.2 z.2.1 := by
  have := hG.smooth
  have : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  have : LieAlgebra.HasCentralRadical K (Additive (lieKernel G K)) :=
    Lie.hasCentralRadical_of_isConnectedReductive G hG
  obtain ⟨ν, hν⟩ := hS.exists_cocharacter_centralizer i
  let χ := CommGroupScheme.groupHom ν ≫ i
  have hzero : weightSpace i 0 = weightSpace χ (Gm.powerHom (Spec (CommRingCat.of K)) 0) := by
    ext y
    have h := Lie.mem_dynamicCentralizer_iff_mem_weightSpace_zero χ y.toMul
    rw [show Dynamic.centralizer χ = torusCentralizer i from hν,
      Lie.mem_torusCentralizer_iff_mem_weightSpace_zero] at h
    exact h
  rw [hzero]
  exact killing_hyperbolic (Lie.iSup_weightSpace_powerHom_eq_top χ)
    (Lie.mem_weightSpace_powerHom_iff χ)

end KottwitzHilbert

open KottwitzHilbert
open scoped Lie.FieldLie

set_option maxHeartbeats 1200000 in
/-- Extend the comparison on zero weights by matching hyperbolic summands. -/
theorem kottwitzKillingZeroWeight : KottwitzKillingZeroWeightStatement.{u} := by
  intro K _ _ G H _ _ hG hH hd S T hS hT i j r h
  have := hG.smooth
  have := hH.smooth
  obtain ⟨P, e, he⟩ := split_killing hG hS i
  obtain ⟨Q, d, hd'⟩ := split_killing hH hT j
  exact extend_comparison h (by intro x; simp) (by intro y; simp) _ _ hd e d he hd'

end Langlands.GroupScheme
