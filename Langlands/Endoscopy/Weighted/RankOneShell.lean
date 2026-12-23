import Langlands.Endoscopy.Weighted.LocalShellValue
import Langlands.Endoscopy.Weighted.InducedAuxiliaryHeights
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Langlands.LinearAlgebra.GMFamilyGenericDisplacement

/-! # The rank-one weight from the opposite radical factorization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Plancherel Nonstandard InvariantCut InvariantFrame GMFamily ChamberWeight
open scoped CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie RationalLie RealInnerProductSpace

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000

section Line
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {A : Submodule ℝ E}

/-- Two distinct chambers exhaust the arrangement on a relative line. -/
theorem parabolics_of_relative_line (hc : centralSpace R ≤ A)
    (hd : Module.finrank ℝ (relativeSpace R A) = 1)
    {P Q : parabolics R A} (hne : P ≠ Q) (T : parabolics R A) : T = P ∨ T = Q := by
  let W := relativeSpace R A
  have hW : W ≠ ⊥ := by
    intro h
    change Module.finrank ℝ W = 1 at hd
    rw [h, finrank_bot] at hd
    contradiction
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hroot (r : E) (hr : r ∈ R) : ∃ t : ℝ, ∀ x ∈ A, ⟪r, x⟫ = t * ⟪v, x⟫ := by
    have hm : (restrictedRoot A r : E) ∈ W :=
      ⟨(restrictedRoot A r).property, restrictedRoot_mem_orthogonal_centralSpace hc hr⟩
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : W)
      (fun h => hv0 (congrArg Subtype.val h))).mp hd ⟨_, hm⟩
    have he : t • v = (restrictedRoot A r : E) := congrArg Subtype.val ht
    refine ⟨t, fun x hx => ?_⟩
    have hi : ⟪(restrictedRoot A r : E), x⟫ = ⟪r, x⟫ := inner_restrictedRoot_subtype A r ⟨x,hx⟩
    rw [← hi, ← he, real_inner_smul_left]
  have hn (x : E) (hx : IsRegular R A x) : ⟪v, x⟫ ≠ 0 := by
    intro h
    have hz : v ∈ centralSpace R := by
      apply mem_centralSpace_iff.mpr
      intro r hr
      obtain ⟨t, ht⟩ := hroot r hr
      have hu : restrictedRoot A r = 0 := by
        by_contra hne'
        exact hx.2 r hr hne' (by rw [ht x hx.1, h, mul_zero])
      exact (restrictedRoot_eq_zero_iff_forall_inner A r).mp hu v hv.1
    exact hv0 (inner_self_eq_zero.mp (hv.2 v hz))
  have eq (x y : E) (hx : IsRegular R A x) (hy : IsRegular R A y)
      (he : 0 < ⟪v, x⟫ ↔ 0 < ⟪v, y⟫) : posSet R x = posSet R y := by
    ext r
    rw [mem_posSet_iff, mem_posSet_iff]
    by_cases hr : r ∈ R
    · obtain ⟨t, ht⟩ := hroot r hr
      have hneg : ⟪v, x⟫ < 0 ↔ ⟪v, y⟫ < 0 := by
        rw [← not_le, ← not_le (a := 0) (b := ⟪v, y⟫), le_iff_lt_or_eq, le_iff_lt_or_eq, he]
        simp only [(hn x hx).symm, (hn y hy).symm]
      rw [ht x hx.1, ht y hy.1, mul_pos_iff, mul_pos_iff, he, hneg]
    · simp [hr]
  obtain ⟨x, hx, hP⟩ := mem_parabolics_iff.mp P.property
  obtain ⟨y, hy, hQ⟩ := mem_parabolics_iff.mp Q.property
  obtain ⟨z, hz, hT⟩ := mem_parabolics_iff.mp T.property
  have hxy : ¬ (0 < ⟪v, x⟫ ↔ 0 < ⟪v, y⟫) := fun h => hne
    (Subtype.ext (hP.trans ((eq x y hx hy h).trans hQ.symm)))
  rcases show (0 < ⟪v, z⟫ ↔ 0 < ⟪v, x⟫) ∨ (0 < ⟪v, z⟫ ↔ 0 < ⟪v, y⟫) by tauto with h|h
  · exact Or.inl (Subtype.ext (hT.trans ((eq z x hz hx h).trans hP.symm)))
  · exact Or.inr (Subtype.ext (hT.trans ((eq z y hz hy h).trans hQ.symm)))

end Line

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLevi
variable (C)

/-- The Levi component has the character orders of the coroot at a simple pole. -/
def CorootPole (i : D.I) (m : rationalPoints C.M) : Prop := ∀ χ : rationalCharacters C.M,
  (rationalCharacterValuation C.M m).toAdd χ =
    - D.datum.toLinearMap (LeviHeight.restrict C.P C.L χ) (D.datum.coroot i)

/-- Opposite Iwasawa factorization with a simple pole in one coroot. -/
def OppositePole (b : Fin (C.parabolics.n + 1)) (i : D.I) (g : rationalPoints C.G) : Prop :=
  ∃ n ∈ C.radical (C.chartVector b), ∃ m : rationalPoints C.M, C.CorootPole i m ∧
    ∃ k ∈ C.B.integralPoints, g = n * (rationalPoints.map C.i m * k)

theorem chart_dichotomy (hd : Module.finrank ℝ (relativeFlat e ρ S Set.univ) = 1)
    {a b : Fin (C.parabolics.n + 1)} (hne : a ≠ b) (c : Fin (C.parabolics.n + 1)) :
    c = a ∨ c = b := by
  rw [relativeFlat_eq_map, Submodule.finrank_map_subtype_eq] at hd
  have hc : centralSpace (relativeRoots e ρ Set.univ) ≤ inside e ρ S := by
    rw [centralSpace_relativeRoots]
    exact ((InvariantCut.univ ρ).inside_le_iff e).mpr (Set.subset_univ S)
  have hi := (C.chamber_bijective e).injective
  have hne' : C.chamber e a ≠ C.chamber e b := fun h => hne (hi h)
  exact (parabolics_of_relative_line hc hd hne' (C.chamber e c)).imp (fun h => hi h) (fun h => hi h)

end LocalLevi

namespace LocalLieFamily
variable (U : LocalLieFamily C e)
local notation "v" i:arg => vector e (D.datum.coroot i)
local notation "p" i:arg => Submodule.starProjection (fixedFlat e ρ S) (v i)

theorem lift_of_corootPole (he : InvariantFrame ρ e) {m : rationalPoints C.M} {i : D.I}
    (hm : C.CorootPole i m) :
    (LeviHeight.lift C.P C.L ρ e U.height (valuationHeight C.M m)).val = p i := by
  suffices hh : LeviHeight.lift C.P C.L ρ e U.height (valuationHeight C.M m) =
      (fixedFlat e ρ S).orthogonalProjectionOnto (v i) from congrArg Subtype.val hh
  apply U.height.injective
  apply AddMonoidHom.ext
  intro χ
  rw [LeviHeight.eval_projection C.P C.L π.proj π.surj C.levi.action he, eval_vector]
  refine (LeviHeight.lift_apply C.P C.L ρ e U.height (valuationHeight C.M m) χ).trans ?_
  change -((rationalCharacterValuation C.M m).toAdd χ : ℝ) = _
  rw [hm, Int.cast_neg, neg_neg]

theorem fullWeight_of_oppositePole (he : InvariantFrame ρ e)
    (hd : Module.finrank ℝ (relativeFlat e ρ S Set.univ) = 1)
    {a b : Fin (C.parabolics.n + 1)} (hne : a ≠ b) {i : D.I} {g : rationalPoints C.G}
    (hg : g ∈ C.radical (C.chartVector a)) (ho : C.OppositePole b i g) :
    U.fullWeight g = ‖p i‖ := by
  let W := relativeFlat e ρ S Set.univ
  let Y := fun c => (LeviHeight.lift C.P C.L ρ e U.height (-(C.parabolics.chart c).height g)).val
  have ha : Y a = 0 := by simp only [Y, C.height_radical a hg, neg_zero, map_zero, Submodule.coe_zero]
  have hb : Y b = -(p i) := by
    obtain ⟨n, hn, m, hm, k, hk, hg'⟩ := ho
    dsimp only [Y]
    rw [hg', C.height_radical_mul b hn, LocalParabolic.height_mul,
      show (C.parabolics.chart b).height k = 0 by
        simpa only [one_mul, LocalParabolic.height_one] using
          (C.parabolics.chart b).height_mul_of_mem_integralPoints 1 hk,
      add_zero, map_neg, Submodule.coe_neg, U.lift_of_corootPole he hm]
  have hY : Set.range Y = Set.range (ends (fun _ : Unit => (0 : V)) (-(p i)) 1) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      rcases C.chart_dichotomy hd hne c with rfl | rfl
      · exact ⟨((), false), ha.symm⟩
      · exact ⟨((), true), by simp [ends, hb]⟩
    · rintro ⟨⟨_, t⟩, rfl⟩
      cases t
      · exact ⟨a, ha⟩
      · exact ⟨b, by simp [ends, hb]⟩
  have hp : p i ∈ W := PairedInterval.projectedCoroot_mem
    (G := C.invariantCut.spaces e) (L := ⊤) he (A := Set.univ) rfl (Set.mem_univ i)
  have hW : W ≠ ⊥ := by
    intro h
    change Module.finrank ℝ W = 1 at hd
    rw [h, finrank_bot] at hd
    contradiction
  rw [fullWeight, ← projectedWeight_eq_paired,
    projectedWeight_endpoints hW Y (W.neg_mem hp) zero_le_one hY, ite_eq_left hd, one_mul, norm_neg]

open RationalLie
attribute [local instance] affine_cell affine_cell_source finiteType_cell

/-- A simple pole in the opposite chart computes the whole transverse value. -/
theorem value_of_oppositePole (he : InvariantFrame ρ e) (h : C.Integral) (hp : S ≠ Set.univ)
    (hd : Module.finrank ℝ (relativeFlat e ρ S Set.univ) = 1)
    (b : RegularParameter π ρ S) {a a' : Fin (C.parabolics.n + 1)} (hne : a ≠ a')
    (i : D.I) {r : ℝ} (hr : 1 ≤ r)
    (hratio : ∀ c : LeviClasses (U.y b),
      lieDiscriminantFactor F (U.facePoint h (C.chartVector a) (C.chart_zeros a).ge b c) /
        lieDiscriminantFactor F ((U.family.data b).point c) = r)
    (ho : ∀ (c : LeviClasses (U.y b)) (m : rationalPoints C.M) (n : rationalPoints C.G),
      n ∈ C.radical (C.chartVector a) → n ∉ C.B.integralPoints →
      (rationalAdjoint C.G).smul (rationalPoints.map C.i m * n)⁻¹ ((U.family.data b).point c) ∈
        lattice C.B → C.OppositePole a' i n)
    (χ : LeviClasses (U.y b) → ℂ) :
    U.family.value b χ = ((‖p i‖ * (1 - r⁻¹) : ℝ) : ℂ) * (U.localBlock b χ).mass := by
  refine U.value_of_radicalShell h b a hp hr (norm_nonneg _) (fun c => ⟨hratio c, ?_⟩) χ
  intro m n hn hk hy
  exact U.fullWeight_of_oppositePole he hd hne hn (ho c m n hn hk hy)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
