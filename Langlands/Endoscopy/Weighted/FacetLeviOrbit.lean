import Langlands.Endoscopy.Weighted.FacetCellCovering
import Langlands.Endoscopy.Weighted.FacetProjectionProof

/-! # Levi components of carrying points and the Levi orbit comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- Let `p` and `p'` be properties of vectors, both preserved by every `π n`, with `p'`
holding at zero and closed under addition. If `f` sends vectors with `p` to vectors with
`p'`, then so does `∑ n ∈ s, π n * f * π n`. -/
theorem sum_mul_mul_apply_mem_of {R V Idx : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (p p' : V → Prop) (h0 : p' 0) (hadd : ∀ x y, p' x → p' y → p' (x + y)) (s : Finset Idx)
    (π : Idx → Module.End R V) (hπ : ∀ n x, p x → p (π n x)) (hπ' : ∀ n x, p' x → p' (π n x))
    (f : Module.End R V) (hf : ∀ x, p x → p' (f x)) {x : V} (hx : p x) :
    p' ((∑ n ∈ s, π n * f * π n) x) := by
  rw [LinearMap.sum_apply]
  exact Finset.sum_induction _ p' hadd h0 fun n _ => hπ' n _ (hf _ (hπ n x hx))

section Carrying

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

local notation "K" => SeparableClosure F

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q)

/-- A point `l b` of the parabolic, with `l` in the Levi and `b` in the unipotent radical,
that carries a toral point `w₁` to a toral point `w₂` has its Levi component `l` carrying
`w₁` to `w₂`. -/
theorem carries_levi {w₁ w₂ : ToralPoint D ℚ} {l : rationalPoints J.L.G}
    {b : rationalPoints J.U}
    (h : Y.C.Carries w₁ w₂ (rationalPoints.map J.l l * J.unipotent b)) :
    Y.C.Carries w₁ w₂ (rationalPoints.map J.l l) := by
  obtain ⟨ν, -, hL, hU⟩ := J.exists_cocharacter
  have h' : Y.C.Carries w₂ w₁
      (rationalPoints.map (J.u ≫ J.Q.p) b⁻¹ * rationalPoints.map J.l l⁻¹) := by
    have hs := h.symm
    rwa [mul_inv_rev, ← map_inv, ← map_inv] at hs
  set c := Lie.finiteCoordinates Y.C.G
  have hsum := c.sum_weightPart K ν
  have hcomm (z : rationalPoints J.L.G) (n : ℤ) :
      c.weightPart K ν n * Y.C.geometricAdjoint (rationalPoints.map J.l z) =
        Y.C.geometricAdjoint (rationalPoints.map J.l z) * c.weightPart K ν n :=
    c.weightPart_mul_adjoint_of_mem_centralizer K ν _ (J.map_mem_centralizer hL z) n
  have hunip (z : rationalPoints J.U) (n : ℤ) :
      c.weightPart K ν n * Y.C.geometricAdjoint (rationalPoints.map (J.u ≫ J.Q.p) z) *
        c.weightPart K ν n = c.weightPart K ν n :=
    c.weightPart_mul_adjoint_mul_of_mem_unipotent K ν _ (J.unipotent_mem hU z) n
  have preserve (d : ℚ) {z z' : ToralPoint D ℚ} (s : Finset ℤ)
      (f : Module.End K (Additive (lieKernel Y.C.G K)))
      (hf : ∀ X, Y.C.splitBound z d X → Y.C.splitBound z' d (f X))
      {X : Additive (lieKernel Y.C.G K)} (hX : Y.C.splitBound z d X) :
      Y.C.splitBound z' d ((∑ n ∈ s, c.weightPart K ν n * f * c.weightPart K ν n) X) :=
    sum_mul_mul_apply_mem_of (Y.C.splitBound z d) (Y.C.splitBound z' d)
      (Y.C.splitBound_zero z' d) (fun _ _ => Y.C.splitBound_add) s (c.weightPart K ν)
      (fun n _ hx => J.splitBound_weightPart hL n hx)
      (fun n _ hx => J.splitBound_weightPart hL n hx) f hf hX
  have hA : ∀ d X, Y.C.splitBound w₁ d X →
      Y.C.splitBound w₂ d (Y.C.geometricAdjoint (rationalPoints.map J.l l) X) := by
    intro d X hX
    rw [← sum_mul_mul_right_eq _ _ hsum (hcomm l) (hunip b)]
    refine preserve d _ _ (fun z hz => ?_) hX
    rw [← map_mul]
    exact (h.bounds d z).mpr hz
  have hA' : ∀ d X, Y.C.splitBound w₂ d X →
      Y.C.splitBound w₁ d (Y.C.geometricAdjoint (rationalPoints.map J.l l⁻¹) X) := by
    intro d X hX
    rw [← sum_mul_mul_left_eq _ _ hsum (hcomm l⁻¹) (hunip b⁻¹)]
    refine preserve d _ _ (fun z hz => ?_) hX
    rw [← map_mul]
    exact (h'.bounds d z).mpr hz
  have hinv : Y.C.geometricAdjoint (rationalPoints.map J.l l⁻¹) *
      Y.C.geometricAdjoint (rationalPoints.map J.l l) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  refine ⟨fun χ => ?_, fun d X => ⟨fun hX => ?_, hA d X⟩⟩
  · have hχ := h.height χ
    rwa [valuationHeight_mul, J.valuationHeight_unipotent, add_zero] at hχ
  · have hX' := hA' d (Y.C.geometricAdjoint (rationalPoints.map J.l l) X) hX
    rwa [← Module.End.mul_apply, hinv, Module.End.one_apply] at hX'

end Inherited.Parabolic
end Carrying

/-- Two fields: for two positions of the transport, a rational point of the Levi of a
parabolic carries the first position to the second in one field exactly when a rational
point of the Levi of the parabolic with the same roots does so in the other field
(Bruhat–Tits I, Prop. 7.4.8, in the Levi, and the map `n ↦ n_F` of Waldspurger C,
Proposition 3.8 and §3.9). -/
def LeviOrbitComparisonStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q) (w₁ w₂ : ToralPoint D ℚ),
      t.Position w₁ → t.Position w₂ →
      ((∃ l, Y.C.Carries w₁ w₂ (rationalPoints.map J.l l)) ↔
        ∃ l', Y'.C.Carries w₁ w₂ (rationalPoints.map J'.l l'))

/-- The Levi orbit comparison gives the orbit comparison of realized cell targets: a point
`l b` of the parabolic carrying one target to the other can be replaced by its Levi
component, which the comparison moves to the other field. -/
theorem cellOrbitComparison_of_leviOrbitComparison
    (h : LeviOrbitComparisonStatement.{i,x,y,r,u,u',w}) :
    CellOrbitComparisonStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t v₀ v N
    hN hD h₀e h₀v₀ h₀v he hv₀ hv Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' J J' U U' i i'
    c₁ c₂ n₁ n₂ n₁' n₂' _ _ _ _
  have hM := h hN hD he hv₀ J J' c₁.target c₂.target c₁.position c₂.position
  constructor
  · rintro ⟨l, b, hc⟩
    obtain ⟨l', hl'⟩ := hM.1 ⟨l, J.carries_levi hc⟩
    exact ⟨l', 1, by rwa [map_one, mul_one]⟩
  · rintro ⟨l, b, hc⟩
    obtain ⟨l', hl'⟩ := hM.2 ⟨l, J'.carries_levi hc⟩
    exact ⟨l', 1, by rwa [map_one, mul_one]⟩

end Langlands.Endoscopy.Weighted.Facet
