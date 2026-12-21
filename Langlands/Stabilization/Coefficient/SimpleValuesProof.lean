import Langlands.Stabilization.Coefficient.SimpleTwist
import Langlands.Stabilization.Coefficient.FixedCoordinates
import Langlands.Stabilization.Coefficient.KerOne

/-! # Coefficients when the twist negates the split character line -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter Endoscopy.LocalDuality

universe u

private theorem componentOrder_connected (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] : componentOrder G = 1 :=
  Subgroup.index_eq_one.mpr (SetLike.coe_injective
    (PreconnectedSpace.connectedComponent_eq_univ (1 : G)))

private theorem componentOrder_two {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] (H : Subgroup G) {s : G} (hs : s ≠ 1)
    (h : ∀ z, z ∈ H ↔ z = 1 ∨ z = s) : componentOrder H = 2 := by
  have hc : Nat.card H = 2 := by
    apply (Nat.card_eq_two_iff' (1 : H)).mpr
    refine ⟨⟨s, (h s).mpr (.inr rfl)⟩, fun he => hs (congrArg Subtype.val he), ?_⟩
    intro z hz
    exact Subtype.ext (((h z.val).mp z.property).resolve_left fun he => hz (Subtype.ext he))
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hbot : Subgroup.connectedComponentOfOne H = ⊥ :=
    SetLike.coe_injective (connectedComponent_eq_singleton (1 : H))
  rw [componentOrder, hbot, Subgroup.index_bot, hc]

/-- Negation on a character line gives absolute determinant two on the moving quotient. -/
theorem quotientDet_neg_line {X : Type} [AddCommGroup X] (θ : X ≃ₗ[ℤ] X)
    (u : X ≃ₗ[ℤ] ℤ) (hθ : ∀ x, θ x = -x) : quotientDet ℚ θ = 2 := by
  have : Module.Free ℤ X := Module.Free.of_equiv u.symm
  let d := (1 - θ.toLinearMap).baseChange ℚ
  have h : 1 - θ.toLinearMap = (1 + 1 : Module.End ℤ X) := by
    apply LinearMap.ext
    intro x
    change x - θ x = x + x
    rw [hθ, sub_neg_eq_add]
  have hd (x) : d x = x + x := by
    dsimp only [d]
    rw [h, LinearMap.baseChange_add, LinearMap.baseChange_one]
    rfl
  have hk : d.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx' := LinearMap.mem_ker.mp hx
    rw [hd, ← two_smul ℚ, smul_eq_zero_iff_right (by norm_num : (2 : ℚ) ≠ 0)] at hx'
    exact hx'
  have hq (hle : d.ker ≤ d.ker.comap d) :
      d.ker.mapQ d.ker d hle = (2 : ℚ) • 1 := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective d.ker z
    rw [Submodule.mapQ_apply, hd, Submodule.Quotient.mk_add, two_smul]
    rfl
  dsimp only [quotientDet]
  rw [hq, LinearMap.det_smul, map_one, (d.ker.quotEquivOfEqBot hk).finrank_eq,
    Module.finrank_baseChange, u.finrank_eq, Module.finrank_self]
  norm_num

private theorem tau_of_cyclic (hker : KerOneStatement)
    {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] {n : ℕ}
    {p : W →* Gal(AlgebraicClosure F/F)} {B : Subgroup (ComplexGL n × W)}
    {Z : Subgroup (ComplexGL n)} (C : CentreModel p B Z)
    (h : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ C.ρ.ker)) :
    C.kernelOrder = 1 ∧ C.tau = Nat.card (Components C.ρ) := by
  have := (hker C.ρ C.smooth).2 h
  have hk : C.kernelOrder = 1 := Nat.card_unique
  refine ⟨hk, ?_⟩
  change (Nat.card (Components C.ρ) : ℚ) / C.kernelOrder = _
  rw [hk, Nat.cast_one, div_one]

/-- The common calculation for a simple twist with cyclic centre actions, two fixed
endoscopic signs and negation on a rank-one split lattice. -/
theorem simpleValues_of_neg (hker : KerOneStatement) (hfixed : FixedCoordinatesStatement.{u})
    {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {n : ℕ} {R : SimpleTwist W n} (A : GlobalData F R.D) (hg : SimpleGeometry R)
    {s : ComplexGL R.L.n} (hs : s ≠ 1) (hV : ∀ z, z ∈ fixedH R.D ↔ z = 1 ∨ z = s)
    (hG : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ A.G.ρ.ker))
    (hH : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ A.H.ρ.ker))
    (u : A.G.splitLattice ≃ₗ[ℤ] ℤ) (hθ : ∀ x, A.θ x = -x) : SimpleValues R A := by
  obtain ⟨_, hU, hκ, ho, _, hout, hA, hC⟩ := hg
  obtain ⟨_, _, _, eG, eH, _⟩ := hfixed A
  have cU := componentOrder_connected (fixedG R.L)
  have cV := componentOrder_two (fixedH R.D) hs hV
  have cκ : componentOrder (kappaG R.L) = 2 := by rw [← hκ, cV]
  have co : componentOrder (overlap R.D) = 2 := by rw [← ho, cV]
  have cA := componentOrder_connected R.D.AutModDual
  have cC := componentOrder_connected (centralQuotient R.D)
  have hb : barredCentreOrder R.D = 1 := by
    apply Subgroup.relIndex_eq_one.mpr
    rw [hκ]
    exact inf_le_left.trans (Subgroup.map_subtype_le _)
  have hO : Nat.card R.D.Out = 1 := by
    change R.D.outKernel.relIndex R.D.aut = 1
    exact Subgroup.relIndex_eq_one.mpr hout.ge
  obtain ⟨hgk, hgt⟩ := tau_of_cyclic hker A.G hG
  obtain ⟨hhk, hht⟩ := tau_of_cyclic hker A.H hH
  rw [← eG, cU, Nat.cast_one] at hgt
  rw [← eH, cV, Nat.cast_ofNat] at hht
  have hj : j A = 2 := quotientDet_neg_line A.θ u hθ
  have hk : k A = 1 := by norm_num [k, hgk, hhk]
  have hδ : delta R.D = 1 := by norm_num [delta, cU, cV, co]
  refine ⟨hgk, hhk, hgt, hht, hj, hk, cκ, hb, hO, hδ, ?_, ?_, ?_⟩
  · norm_num [mwCoefficient, hj, cA, hk, hδ]
  · norm_num [arthurCoefficient, cκ, hk, hb, hO]
  · norm_num [ksCoefficient, ksAmbient, hgt, hht, cC, co, hO]

end Langlands.Stabilization.Coefficient
