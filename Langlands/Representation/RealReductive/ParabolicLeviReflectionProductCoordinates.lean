import Langlands.Representation.RealReductive.ParabolicLeviReflectionProductDescent

/-! # Common torus coordinates for products of noncompact imaginary reflections -/

set_option autoImplicit false

noncomputable section

open Function Multiplicative
open scoped TensorProduct Matrix

namespace Langlands.RealReductive.ParabolicPair

open private exists_diagonal_coroot_exponents
  from Langlands.Representation.RealReductive.ParabolicLeviCartanCorootCoordinates
open private conj_monomial_of_real_unit mulVec_eq_neg_of_zpow
  from Langlands.Representation.RealReductive.ParabolicLeviCartanReflectionDescent
open private includeRight_injective
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent
local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "σ" =>
  Units.map (RingHom.toMonoidHom
    (AlgHom.toRingHom (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A))))
local notation "bar" => Units.map Complex.conjAe.toAlgHom.toMonoidHom

/-- A monomial chart identifies the complex Levi Cartan centralizer with a complex
torus and expresses conjugation on that torus by an integral involution. -/
def IsComplexLeviCartanMonomialChart (h : LieSubalgebra ℝ (M₀).lieAlgebra)
    {r : ℕ} (C : (Fin r → ℂˣ) →* Bˣ) (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  Function.Injective C ∧ C.range = P.complexLeviCartanCentralizer h ∧ S * S = 1 ∧
    ∀ t : Fin r → ℂˣ, σ (C t) = C (fun i => ∏ k, bar (t k) ^ S i k)

set_option maxHeartbeats 800000 in
/-- The chart can be chosen once for a family of normalized noncompact imaginary
root planes. Every coroot in that chart has anti-invariant integral exponents. -/
theorem exists_complexLeviCartanCorootCoordinates_family
    {I : Type*} {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    {α : I → h →ₗ[ℝ] ℂ} {T : I → h} {U V : I → (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hCartan : (M₀).IsCompactCartan h)
    (hUV : ∀ i, (M₀).IsNoncompactCartanRootPlane (α i) (U i) (V i))
    (hT : ∀ i, (α i (T i)).im = 1)
    (hBracket : ∀ i, ⁅U i, V i⁆ = (T i : (M₀).lieAlgebra)) :
    ∃ (r : ℕ) (C : (Fin r → ℂˣ) →* Bˣ) (S : Matrix (Fin r) (Fin r) ℤ)
      (a : I → Fin r → ℤ), P.IsComplexLeviCartanMonomialChart h C S ∧
      (∀ i, S *ᵥ a i = -a i) ∧
      ∀ i (x : ℂˣ), (M₀).noncompactCorootCocharacter hCartan.1 (hUV i) (hT i) (hBracket i) x =
        C (fun k => x ^ a i k) := by
  obtain ⟨r, F, lift, weights, hlift, hweights⟩ :=
    P.exists_complexLeviCartanCoordinates hR hCartan
  obtain ⟨S, hS, hσ⟩ :=
    P.exists_complexLeviCartanConjugation hR hCartan F lift weights hlift hweights
  choose n hn using fun i => exists_diagonal_coroot_exponents P hR hCartan (hUV i) (hT i) (hBracket i)
  let C := (P.complexLeviCartanCentralizer h).subtype.comp F.toMonoidHom
  let a (i : I) (k : Fin r) : ℤ := ∑ l, n i l * lift k l
  have hC : Function.Injective C := Subtype.val_injective.comp F.injective
  have hconj (t : Fin r → ℂˣ) : σ (C t) = C (fun k => ∏ l, bar (t l) ^ S k l) := hσ t
  have hcentralizer : C.range = P.complexLeviCartanCentralizer h := by
    ext t
    exact ⟨fun ⟨z, hz⟩ => hz ▸ (F z).property,
      fun ht => ⟨F.symm ⟨t, ht⟩, congrArg Subtype.val (F.apply_symm_apply ⟨t, ht⟩)⟩⟩
  have hcoroot (i : I) (x : ℂˣ) :
      (M₀).noncompactCorootCocharacter hCartan.1 (hUV i) (hT i) (hBracket i) x =
        C (fun k => x ^ a i k) := by
    let χ := P.noncompactCorootInComplexLeviCartan hR hCartan (hUV i) (hT i) (hBracket i)
    have he : χ x = F (fun k => x ^ a i k) := by
      apply F.symm.injective
      rw [F.symm_apply_apply]
      funext k
      rw [← hlift (F.symm (χ x)) k, F.apply_symm_apply]
      rw [funext (hn i x)]
      change (∏ l, (x ^ n i l) ^ lift k l) = x ^ a i k
      simp only [← zpow_mul]
      change (∏ l, zpowersHom ℂˣ x (ofAdd (n i l * lift k l))) =
        zpowersHom ℂˣ x (ofAdd (∑ l, n i l * lift k l))
      rw [ofAdd_sum, map_prod]
    exact congrArg Subtype.val he
  refine ⟨r, C, S, a, ⟨hC, hcentralizer, hS, hconj⟩, fun i => ?_, hcoroot⟩
  let x : ℂˣ := Units.mk0 2 (by norm_num)
  have hx : bar x = x := Units.ext (map_ofNat (starRingEnd ℂ) 2)
  have hc := (M₀).noncompactCorootCocharacter_conj hCartan.1 (hUV i) (hT i) (hBracket i) x
  rw [hx, hcoroot i x, hconj, ← map_inv C] at hc
  apply mulVec_eq_neg_of_zpow x (by
    change 1 < ‖(2 : ℂ)‖
    norm_num)
  intro k
  exact (conj_monomial_of_real_unit S (a i) hx k).symm.trans (congrFun (hC hc) k)

private theorem pairwise_commute_noncompactRootRotation_of_lie_eq_zero
    {I : Type*} {Z : I → (M₀).lieAlgebra} (t : ℂ) (hcommute : Pairwise fun i l => ⁅Z i, Z l⁆ = 0) :
    Pairwise (Commute on fun i => (M₀).noncompactRootRotation (Z i) t) := by
  intro i l hil
  let X (k : I) : (M₀).complexLieAlgebra := (t * Complex.I) ⊗ₜ[ℝ] Z k
  have hX : ⁅X i, X l⁆ = 0 := by
    simp only [X, LieAlgebra.ExtendScalars.bracket_tmul, hcommute hil, TensorProduct.tmul_zero]
  have hX' : ⁅X l, X i⁆ = 0 := by rw [← lie_skew, hX, neg_zero]
  exact ((M₀).complexExp_add_of_lie_eq_zero hX).symm.trans
    ((congrArg (M₀).complexExp (add_comm (X i) (X l))).trans
      ((M₀).complexExp_add_of_lie_eq_zero hX'))

private theorem commute_of_complexRepresentatives
    {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    {n m : Bˣ} {w v : Module.End ℝ h}
    (hn : P.IsComplexZeroLeviCartanActionRepresentative n w)
    (hm : P.IsComplexZeroLeviCartanActionRepresentative m v)
    (hc : Commute n m) : Commute w v := by
  let Z (X : h) := j ((X : (M₀).lieAlgebra) : A)
  have hZ : Function.Injective Z :=
    includeRight_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hn' (X : h) : (n : B) * Z X * ↑n⁻¹ = Z (w X) := hn.2 X
  have hm' (X : h) : (m : B) * Z X * ↑m⁻¹ = Z (v X) := hm.2 X
  apply LinearMap.ext
  intro X
  apply hZ
  change Z (w (v X)) = Z (v (w X))
  calc
    _ = (↑(n * m) : B) * Z X * ↑(n * m)⁻¹ := by
      rw [← hn' (v X), ← hm' X, mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    _ = (↑(m * n) : B) * Z X * ↑(m * n)⁻¹ := by rw [hc.eq]
    _ = _ := by
      rw [← hm' (w X), ← hn' X, mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]

/-- Bracket-commuting first vectors of normalized root planes give commuting
reflections on the Cartan. -/
theorem pairwise_commute_rootReflection_of_lie_eq_zero
    {I : Type*} {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    {α : I → h →ₗ[ℝ] ℂ} {T : I → h} {U V : I → (M₀).lieAlgebra}
    (hUV : ∀ i, (M₀).IsNoncompactCartanRootPlane (α i) (U i) (V i))
    (hT : ∀ i, (α i (T i)).im = 1)
    (hBracket : ∀ i, ⁅U i, V i⁆ = (T i : (M₀).lieAlgebra))
    (hcommute : Pairwise fun i l => ⁅U i, U l⁆ = 0) :
    Pairwise (Commute on fun i => (M₀).rootReflection h (α i)) := by
  intro i l hil
  exact P.commute_of_complexRepresentatives
    ⟨(P.noncompactRootRotationInComplexLeviHull (U i) Real.pi).property,
      (M₀).normalizedNoncompactCartanRootPlane_halfTurn_reflection (hUV i) (hT i) (hBracket i)⟩
    ⟨(P.noncompactRootRotationInComplexLeviHull (U l) Real.pi).property,
      (M₀).normalizedNoncompactCartanRootPlane_halfTurn_reflection (hUV l) (hT l) (hBracket l)⟩
    (P.pairwise_commute_noncompactRootRotation_of_lie_eq_zero Real.pi hcommute hil)

set_option maxHeartbeats 800000 in
/-- For normalized noncompact imaginary root planes with commuting first vectors,
their common coroot coordinates test real realization of every subproduct of reflections. -/
theorem exists_noncompactReflectionProductDescentCoordinates
    {I : Type*} {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    {α : I → h →ₗ[ℝ] ℂ} {T : I → h} {U V : I → (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hCartan : (M₀).IsCompactCartan h)
    (hUV : ∀ i, (M₀).IsNoncompactCartanRootPlane (α i) (U i) (V i))
    (hT : ∀ i, (α i (T i)).im = 1)
    (hBracket : ∀ i, ⁅U i, V i⁆ = (T i : (M₀).lieAlgebra))
    (hcommute : Pairwise fun i l => ⁅U i, U l⁆ = 0) :
    let w : I → Module.End ℝ h := fun i => (M₀).rootReflection h (α i)
    ∃ (hwcommute : Pairwise (Commute on w))
      (r : ℕ) (C : (Fin r → ℂˣ) →* Bˣ) (S : Matrix (Fin r) (Fin r) ℤ)
      (a : I → Fin r → ℤ), P.IsComplexLeviCartanMonomialChart h C S ∧
      (∀ i, S *ᵥ a i = -a i) ∧
      (∀ i (x : ℂˣ), (M₀).noncompactCorootCocharacter hCartan.1 (hUV i) (hT i) (hBracket i) x =
        C (fun k => x ^ a i k)) ∧
      ∀ s : Finset I, P.IsRealizedZeroLeviCartanAction
        (s.noncommProd w (hwcommute.set_pairwise ↑s)) ↔
          (∑ i ∈ s, a i) ∈ torusDifferenceLattice S := by
  intro w
  obtain ⟨r, C, S, a, hchart, ha, hcoroot⟩ :=
    P.exists_complexLeviCartanCorootCoordinates_family hR hCartan hUV hT hBracket
  have hwcommute := P.pairwise_commute_rootReflection_of_lie_eq_zero hUV hT hBracket hcommute
  refine ⟨hwcommute, r, C, S, a, hchart, ha, hcoroot, fun s => ?_⟩
  obtain ⟨hC, hcentralizer, hS, hconj⟩ := hchart
  let n (i : I) := (M₀).noncompactRootRotation (U i) Real.pi
  refine P.isRealizedZeroLeviCartanAction_prod_iff_mem_torusDifferenceLattice
    hR n w
    (fun i => ⟨(P.noncompactRootRotationInComplexLeviHull (U i) Real.pi).property,
      (M₀).normalizedNoncompactCartanRootPlane_halfTurn_reflection (hUV i) (hT i) (hBracket i)⟩)
    (P.pairwise_commute_noncompactRootRotation_of_lie_eq_zero Real.pi hcommute) hwcommute
    ?_ C hC hcentralizer S hS hconj a ha (fun i =>
      ((M₀).normalizedNoncompactCartanRootPlane_cocycle_eq_coroot_neg_one
        hCartan.1 (hUV i) (hT i) (hBracket i)).trans (hcoroot i (-1))) s
  intro i
  dsimp only [n, RealReductiveGroup.noncompactRootRotation]
  rw [(M₀).complexExp_conj_tmul, ← (M₀).complexExp_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, TensorProduct.neg_tmul]

end Langlands.RealReductive.ParabolicPair
