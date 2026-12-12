import Langlands.Representation.Archimedean.RelativeCohomologyLocallyFiniteSum
import Langlands.Representation.RealReductive.ComplexCoefficientCohomologyVanishingProof
import Langlands.Representation.RealReductive.ComplexGroupHarishChandraComparisonProof
import Langlands.Representation.RealReductive.ComplexPrincipalSeriesTwistedCohomologyProof
import Langlands.Representation.RealReductive.ComplexRegularUnitaryPrincipalSeriesProof
import Langlands.Representation.RealReductive.ComplexTwistedCohomologyOperator
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Representation.RealReductive.TwistedConjugacyInKProof
import Langlands.Representation.RealReductive.TwistedEulerPoincareValueStatement
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LocalFactor.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe w w₂

private theorem baseChangeWeight_coefficientDual {n : ℕ} (κ : Fin n → ℤ) :
    (fun b i => -baseChangeWeight κ (!b) i.rev) = baseChangeWeight κ := by
  funext b i
  cases b <;> simp [baseChangeWeight, Fin.rev_rev]

private theorem trace_eq_zero_of_subsingleton {H : Type*} [AddCommGroup H] [Module ℂ H]
    [Subsingleton H] (T : Module.End ℂ H) : LinearMap.trace ℂ H T = 0 := by
  rw [Subsingleton.elim T 0, map_zero]

private theorem complex_twistedEulerPoincare_zero {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hR : ∀ g, R.toUnits g = g)
    (hdag : ∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a)
    (κ : Fin n → ℤ) (F : HilbertRepresentation.{0, w₂} (ComplexGroup n))
    (hFin : FiniteDimensional ℂ F.Space)
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (hξ : IsIrreducibleLieRepresentation ξ)
    (hwt : IsHarrisUnitaryHighestWeight ξ (fun b => baseChangeWeight κ (!b)))
    (hDiff : ∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξ (complexification X) x) 0)
    (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet))
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (P : ComplexGroupRepresentation n) (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (U : V.Space ≃L[ℂ] P.Space)
    (hU : ∀ g x, U (V.action g x) = P.action g (U x))
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hV : IsHarishChandraModuleOf R V.toFrechet ρ dρ)
    (dθ : Module.End ℂ R.complexLieAlgebra)
    (S : Module.End ℂ (harishChandraSpace R V.toFrechet ⊗[ℂ] harishChandraSpace R F.toFrechet))
    (e : ℂ) (he : R.HasTwistedEulerPoincare ρ dρ ρF dF dθ S e)
    (hNo : ¬ HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ)) : e = 0 := by
  have hvanish := complexCoefficientCohomologyVanishing n R hR hdag F hFin ξ _
    hξ hwt hDiff ρF dF hF P V U hU ρ dρ hV
  rw [baseChangeWeight_coefficientDual κ] at hvanish
  obtain ⟨T, _, rfl⟩ := he
  apply Finset.sum_eq_zero
  intro q _
  let := hvanish hNo q
  rw [trace_eq_zero_of_subsingleton, mul_zero]

private theorem complex_cohomology_degree_bound {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (eP : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool) :
    n * (n - 1) / 2 + n ≤ Module.finrank ℂ R.complexLieAlgebra := by
  rw [eP.toLinearEquiv.finrank_eq]
  change n * (n - 1) / 2 + n ≤ Module.finrank ℂ (Bool → Matrix (Fin n) (Fin n) ℂ)
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  have h₁ := (Nat.div_le_self (n * (n - 1)) 2).trans
    (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h₂ : n ≤ n * n := Nat.le_mul_self n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
    two_mul]
  exact Nat.add_le_add h₁ h₂

private theorem alternating_binomial_sum (n r N : ℕ) (hN : r + n ≤ N)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    (∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q *
      ((ε * (-1 : ℂ) ^ (q - r)) * (if r ≤ q then (n.choose (q - r) : ℂ) else 0))) =
      2 ^ n ∨
    (∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q *
      ((ε * (-1 : ℂ) ^ (q - r)) * (if r ≤ q then (n.choose (q - r) : ℂ) else 0))) =
      -2 ^ n := by
  let c := (-1 : ℂ) ^ r * ε
  have hsign (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hterm (q : ℕ) :
      (-1 : ℂ) ^ q *
        ((ε * (-1 : ℂ) ^ (q - r)) * (if r ≤ q then (n.choose (q - r) : ℂ) else 0)) =
      if r ≤ q then c * n.choose (q - r) else 0 := by
    split_ifs with hq
    · have hp : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (q - r) = (-1 : ℂ) ^ q := by
        rw [← pow_add, Nat.add_sub_of_le hq]
      rw [← hp]
      calc
        _ = c * (n.choose (q - r) : ℂ) * ((-1 : ℂ) ^ (q - r)) ^ 2 := by
          dsimp only [c]
          ring
        _ = _ := by rw [hsign, mul_one]
    · simp
  have hsplit : N + 1 = r + (N + 1 - r) := by omega
  have hbelow : (∑ q ∈ Finset.range r, if r ≤ q then c * n.choose (q - r) else 0) = 0 := by
    exact Finset.sum_eq_zero fun q hq => ite_eq_right (Finset.mem_range.mp hq).not_ge
  have hsum : (∑ j ∈ Finset.range (N + 1 - r), (n.choose j : ℂ)) = 2 ^ n := by
    calc
      _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj),
          Nat.cast_zero]
      _ = _ := by exact_mod_cast Nat.sum_range_choose n
  have htotal :
      (∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q *
        ((ε * (-1 : ℂ) ^ (q - r)) * (if r ≤ q then (n.choose (q - r) : ℂ) else 0))) =
      c * 2 ^ n := by
    rw [Finset.sum_congr rfl fun q _ => hterm q, hsplit, Finset.sum_range_add, hbelow, zero_add]
    simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, ← Finset.mul_sum, hsum]
  have hc : c = 1 ∨ c = -1 := by
    apply sq_eq_one_iff.mp
    rw [show c ^ 2 = ((-1 : ℂ) ^ r) ^ 2 * ε ^ 2 from mul_pow _ _ _, hsign,
      sq_eq_one_iff.mpr hε, mul_one]
  rw [htotal]
  rcases hc with hc | hc <;> simp [hc]

private theorem complex_cartan_twist_coordinates {n : ℕ}
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : star J = J) (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hR : ∀ g, R.toUnits g = g)
    (hdag : ∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a)
    (dθ : Module.End ℂ R.complexLieAlgebra)
    (hdθ : ∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) :
    ∃ (j : R.maximalCompact) (D₀ : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra)
      (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra),
      j * j = 1 ∧
      (∀ g : ComplexGroup n, σ.inverseUnits g = j.val * R.cartanUnits g * j.val) ∧
      (∀ k : R.maximalCompact, R.cartanUnits k.val = k.val) ∧
      (∀ X : R.lieAlgebra, (D₀ X : MatrixAlgebra n) = -compactInvolution n (X : MatrixAlgebra n)) ∧
      (∀ X : R.lieAlgebra, D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D₀ X) ∧
      (∀ X : R.lieAlgebra, R.cartanUnits (R.exp X) = R.exp (D₀ X)) ∧
      (∀ X : R.complexLieAlgebra, dθ X = R.pairAdjoint j (D X)) := by
  have hDag (a : MatrixAlgebra n) : R.dagger a = star a :=
    (hdag a).trans (compactInvolution_apply_eq_star a)
  have hCartan (g : ComplexGroup n) : R.cartanUnits g = star g⁻¹ := by
    apply Units.ext
    rw [R.cartanUnits_val, hDag]
    rfl
  have hK (k : R.maximalCompact) : R.cartanUnits k.val = k.val := by
    have h := (R.mem_maximalCompact_iff_cartanUnits k.val).mp k.property
    rwa [hR] at h
  obtain ⟨gJ, hgJ, hstar, hsq⟩ := exists_hermitian_twist_unit σ J hJ hσ
  have hinv : gJ⁻¹ = gJ := mul_eq_one_iff_inv_eq.mp hsq
  have hmem : gJ ∈ R.maximalCompact := by
    rw [R.mem_maximalCompact_iff_cartanUnits, hR, hCartan, hinv, hstar]
  let j : R.maximalCompact := ⟨gJ, hmem⟩
  have hj : j * j = 1 := Subtype.ext hsq
  have htwist (g : ComplexGroup n) : σ.inverseUnits g = j.val * R.cartanUnits g * j.val := by
    rw [hCartan]
    exact inverseUnits_eq_twist_star σ hσ hgJ g
  obtain ⟨_, D₀, D, _, hD₀, hD, hExp, _, _⟩ :=
    matrixInvolutionTwistCompatibility R R.dagger R.cartanUnits
      (fun g => by rw [hR, hR]; rfl) (fun _ => rfl)
  refine ⟨j, D₀, D, hj, htwist, hK, fun X => (hD₀ X).trans (congrArg Neg.neg (hdag X)),
    hD, hExp, ?_⟩
  intro X
  have hpure (Y : R.lieAlgebra) : dθ ((1 : ℂ) ⊗ₜ[ℝ] Y) =
      R.pairAdjoint j (D ((1 : ℂ) ⊗ₜ[ℝ] Y)) := by
    rw [hD, R.pairAdjoint_tmul]
    apply hdθ
    rw [R.coe_maximalCompactAdjoint, hR, hD₀, hDag]
    change (gJ : MatrixAlgebra n) * -star (Y : MatrixAlgebra n) *
      (↑(gJ⁻¹ : ComplexGroup n) : MatrixAlgebra n) = -σ (Y : MatrixAlgebra n)
    rw [hinv]
    funext u
    cases u
    change matrixOf gJ * -star ((Y : MatrixAlgebra n) ()) * matrixOf gJ =
      -σ (Y : MatrixAlgebra n) ()
    rw [hgJ, hσ, mul_neg, neg_mul]
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
      have h : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [h, map_smul, hpure]
  | add X Y hX hY => simp only [map_add, hX, hY]

private theorem complex_cartan_twist_intertwiner {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (j : R.maximalCompact)
    (hj : j * j = 1)
    (hθ : ∀ g : ComplexGroup n, σ.inverseUnits g = j.val * R.cartanUnits g * j.val)
    (hK : ∀ k : R.maximalCompact, R.cartanUnits k.val = k.val)
    (D₀ : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra) (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra)
    (hD : ∀ X : R.lieAlgebra, D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D₀ X)
    (hExp : ∀ X : R.lieAlgebra, R.cartanUnits (R.exp X) = R.exp (D₀ X))
    (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hV : IsHarishChandraModuleOf R V.toFrechet ρ dρ)
    (I : V.Space →L[ℂ] V.Space)
    (hI : ∀ g, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I)
    (hI₂ : I ∘L I = ContinuousLinearMap.id ℂ V.Space)
    (IK : Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hIK : ∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) :
    let A := (ρ j).comp IK
    A.comp A = LinearMap.id ∧
      (∀ k x, A (ρ k x) = ρ k (A x)) ∧
      (∀ X x, A (dρ (D X) x) = dρ X (A x)) ∧
      (∀ x, IK (ρ j x) = ρ j (IK x)) := by
  let gJ : ComplexGroup n := j.val
  have hgJ : gJ * gJ = 1 := congrArg Subtype.val hj
  have hσj : σ.inverseUnits gJ = gJ := by
    rw [hθ, show R.cartanUnits gJ = gJ from hK j]
    change (gJ * gJ) * gJ = gJ
    rw [hgJ, one_mul]
  have hI₀ (g : ComplexGroup n) (x : V.Space) :
      I (V.action g x) = V.action (σ.inverseUnits g) (I x) := DFunLike.congr_fun (hI g) x
  have hJ₂ (x : V.Space) : V.action gJ (V.action gJ x) = x := by
    have h := DFunLike.congr_fun (map_mul V.action gJ gJ).symm x
    change V.action gJ (V.action gJ x) = V.action (gJ * gJ) x at h
    simpa only [hgJ, map_one, one_apply_eq_self] using h
  let B : V.Space →L[ℂ] V.Space := V.action gJ ∘L I
  let A := (ρ j).comp IK
  have hB (g : ComplexGroup n) (x : V.Space) :
      B (V.action (R.cartanUnits g) x) = V.action g (B x) := by
    change V.action gJ (I (V.action (R.cartanUnits g) x)) = _
    rw [hI₀, hθ, R.cartanUnits_cartanUnits, map_mul, map_mul]
    change V.action gJ (V.action gJ (V.action g (V.action gJ (I x)))) =
      V.action g (V.action gJ (I x))
    rw [hJ₂]
  have hB₂ (x : V.Space) : B (B x) = x := by
    change V.action gJ (I (V.action gJ (I x))) = x
    have h := DFunLike.congr_fun hI₂ x
    change I (I x) = x at h
    rw [hI₀, hσj, h, hJ₂]
  have hA (x : harishChandraSpace R V.toFrechet) :
      (A x : V.toFrechet.Space) = B (x : V.toFrechet.Space) := by
    change (ρ j (IK x) : V.toFrechet.Space) = _
    rw [hV.1, hIK]
    rfl
  obtain ⟨hAK, hAL⟩ := harishChandraTwistIntertwining R R.cartanUnits
    (MonoidHom.id R.maximalCompact) D₀.toLinearMap D.toLinearMap
    (fun k => (hK k).symm) hExp hD V.toFrechet ρ dρ hV B A hB hA
  refine ⟨LinearMap.ext fun x => Subtype.ext ((hA (A x)).trans ?_), hAK, hAL, ?_⟩
  · rw [hA]
    exact hB₂ x.val
  · intro x
    apply Subtype.ext
    rw [hIK, hV.1, hV.1, hIK]
    let v : V.Space := x.val
    change I (V.action gJ v) = V.action gJ (I v)
    simpa only [hσj] using hI₀ gJ v

private theorem complex_twisted_operator_iff_cartan {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ R.maximalCompact V) (ρF : Representation ℂ R.maximalCompact W)
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (j : R.maximalCompact) (dθ D : Module.End ℂ R.complexLieAlgebra)
    (hD : ∀ X, dθ X = R.pairAdjoint j (D X))
    (I : Module.End ℂ V) (A : Module.End ℂ W)
    (hI : ∀ x, I (ρ j x) = ρ j (I x))
    (hA : ∀ x, A (ρF j x) = ρF j (A x))
    (q : ℕ) (T : Module.End ℂ (R.cohomologyWithCoefficients ρ dρ ρF dF q)) :
    R.IsTwistedCohomologyOperator ρ dρ ρF dF dθ (TensorProduct.map I A) q T ↔
      R.IsTwistedCohomologyOperator ρ dρ ρF dF D
      (TensorProduct.map ((ρ j).comp I) ((ρF j).comp A)) q T := by
  have hmap : TensorProduct.map ((ρ j).comp I) ((ρF j).comp A) =
      (TensorProduct.map I A).comp ((ρ.tprod ρF) j) := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, Representation.tprod_apply, hI, hA]
  have hcochain
      (c : R.harishChandraPair.cocycles (ρ.tprod ρF) (lieTensorRepresentation dρ dF) q) :
      (TensorProduct.map ((ρ j).comp I) ((ρF j).comp A)).compAlternatingMap (c.val.compLinearMap D) =
        (TensorProduct.map I A).compAlternatingMap (c.val.compLinearMap dθ) := by
    apply AlternatingMap.ext
    intro x
    have hcov := c.property.1.2 j (fun i => D (x i))
    change c.val (fun i => R.pairAdjoint j (D (x i))) = (ρ.tprod ρF) j (c.val (fun i => D (x i))) at hcov
    change TensorProduct.map ((ρ j).comp I) ((ρF j).comp A) (c.val (fun i => D (x i))) =
      TensorProduct.map I A (c.val (fun i => dθ (x i)))
    rw [hmap, LinearMap.comp_apply, show (fun i => dθ (x i)) =
      (fun i => R.pairAdjoint j (D (x i))) from funext fun i => hD (x i), hcov]
  exact ⟨fun h c c' hc => h c c' (hc.trans (hcochain c)),
    fun h c c' hc => h c c' (hc.trans (hcochain c).symm)⟩

private theorem complex_coefficient_harishChandra_highestWeight {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hcurve : ∀ X : R.lieAlgebra,
      IsComplexTangent (fun t => R.exp (t • X)) (X : MatrixAlgebra n))
    (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)) [FiniteDimensional ℂ F.Space]
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (wt : Bool → Fin n → ℤ)
    (hξ : IsIrreducibleLieRepresentation ξ)
    (hwt : IsHarrisUnitaryHighestWeight ξ wt)
    (hDiff : ∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξ (complexification X) x) 0)
    (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet))
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF) :
    ∃ ξ' : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet),
      IsIrreducibleLieRepresentation ξ' ∧ IsHarrisUnitaryHighestWeight ξ' wt ∧
      ∀ X : R.lieAlgebra, dF ((1 : ℂ) ⊗ₜ[ℝ] X) = ξ' (complexification (X : MatrixAlgebra n)) := by
  let W := harishChandraSpace R F.toFrechet
  let E : W ≃ₗ[ℂ] F.Space :=
    (LinearEquiv.ofEq _ _ (R.harishChandraSpace_eq_top_of_finiteDimensional F)).trans Submodule.topEquiv
  let ξ' := E.symm.lieConj.toLieHom.comp ξ
  have hE (X : HarrisUnitaryLieAlgebra n Bool) (x : W) :
      E (ξ' X x) = ξ X (E x) := E.apply_symm_apply _
  refine ⟨ξ', ?_, ?_, ?_⟩
  · let : Nontrivial F.Space := hξ.1
    refine ⟨E.surjective.nontrivial, fun S hS => ?_⟩
    have hstable (X : HarrisUnitaryLieAlgebra n Bool) (x : F.Space)
        (hx : x ∈ S.map E.toLinearMap) : ξ X x ∈ S.map E.toLinearMap := by
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨ξ' X y, hS X y hy, hE X y⟩
    simpa only [Submodule.map_eq_bot_iff, Submodule.map_eq_top_iff] using hξ.2 _ hstable
  · obtain ⟨v, hne, hpos, hdiag⟩ := hwt
    refine ⟨E.symm v, by simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using hne, ?_, ?_⟩
    · intro X hX
      apply E.injective
      rw [hE, E.apply_symm_apply, hpos X hX, map_zero]
    · intro X hX
      apply E.injective
      rw [hE, map_smul, E.apply_symm_apply, hdiag X hX]
  · intro X
    apply LinearMap.ext
    intro x
    apply E.injective
    rw [hE]
    exact (hasDerivAt_hilbert_exp hF X x).unique (hDiff _ _ (hcurve X) x.val)

set_option maxHeartbeats 600000 in
private theorem twisted_cohomology_scalar_of_equiv {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    {V M W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ R.maximalCompact V) (ρM : Representation ℂ R.maximalCompact M)
    (ρF : Representation ℂ R.maximalCompact W)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (πM : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ M)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (E : V ≃ₗ[ℂ] M)
    (hK : ∀ k x, E (ρ k x) = ρM k (E x))
    (hL : ∀ X x, E (π X x) = πM X (E x))
    (D : Module.End ℂ R.complexLieAlgebra)
    (I : Module.End ℂ V) (IM : Module.End ℂ M) (A : Module.End ℂ W)
    (hI : ∀ x, E (I x) = IM (E x))
    (q : ℕ) (a : ℂ)
    (hT : R.IsTwistedCohomologyOperator ρM πM ρF dF D (TensorProduct.map IM A) q
      (a • (LinearMap.id : Module.End ℂ (R.cohomologyWithCoefficients ρM πM ρF dF q)))) :
    Nonempty (R.cohomologyWithCoefficients ρ π ρF dF q ≃ₗ[ℂ]
        R.cohomologyWithCoefficients ρM πM ρF dF q) ∧
      R.IsTwistedCohomologyOperator ρ π ρF dF D (TensorProduct.map I A) q
        (a • (LinearMap.id : Module.End ℂ (R.cohomologyWithCoefficients ρ π ρF dF q))) := by
  let e : V ⊗[ℂ] W ≃ₗ[ℂ] M ⊗[ℂ] W := TensorProduct.congr E (LinearEquiv.refl ℂ W)
  let P := R.harishChandraPair
  let ρ' := ρ.tprod ρF
  let γ := ρM.tprod ρF
  let π' := lieTensorRepresentation π dF
  let τ := lieTensorRepresentation πM dF
  let S := TensorProduct.map I A
  let SM := TensorProduct.map IM A
  have hKt (k : R.maximalCompact) (y : V ⊗[ℂ] W) : e (ρ' k y) = γ k (e y) := by
    change (e.toLinearMap.comp (ρ' k)) y = ((γ k).comp e.toLinearMap) y
    apply LinearMap.congr_fun
    apply TensorProduct.ext'
    intro v z
    simp only [e, ρ', γ, LinearMap.comp_apply, Representation.tprod_apply,
      LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hK]
  have hLt (X : R.complexLieAlgebra) (y : V ⊗[ℂ] W) : e (π' X y) = τ X (e y) := by
    change (e.toLinearMap.comp (π' X)) y = ((τ X).comp e.toLinearMap) y
    apply LinearMap.congr_fun
    apply TensorProduct.ext'
    intro v z
    simp only [e, π', τ, LinearMap.comp_apply, lieTensorRepresentation_tmul,
      LinearEquiv.coe_coe, map_add, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hL]
  have hS (y : V ⊗[ℂ] W) : e (S y) = SM (e y) := by
    change (e.toLinearMap.comp S) y = (SM.comp e.toLinearMap) y
    apply LinearMap.congr_fun
    apply TensorProduct.ext'
    intro v z
    simp only [e, S, SM, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hI]
  let f : HarishChandraPair.coefficientIntertwiners ρ' π' γ τ :=
    ⟨e, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨hKt, hLt⟩⟩
  let g : HarishChandraPair.coefficientIntertwiners γ τ ρ' π' :=
    ⟨e.symm, HarishChandraPair.mem_coefficientIntertwiners.mpr
      ⟨fun k y => e.injective (by
          change e (e.symm (γ k y)) = e (ρ' k (e.symm y))
          rw [e.apply_symm_apply, hKt, e.apply_symm_apply]),
        fun X y => e.injective (by
          change e (e.symm (τ X y)) = e (π' X (e.symm y))
          rw [e.apply_symm_apply, hLt, e.apply_symm_apply])⟩⟩
  have hfg : HarishChandraPair.coefficientIntertwinersComp g f =
      HarishChandraPair.coefficientIntertwinersId γ τ :=
    Subtype.ext (LinearMap.ext e.apply_symm_apply)
  have hgf : HarishChandraPair.coefficientIntertwinersComp f g =
      HarishChandraPair.coefficientIntertwinersId ρ' π' :=
    Subtype.ext (LinearMap.ext e.symm_apply_apply)
  have hf : (P.cohomologyMap f q).comp (P.cohomologyMap g q) = LinearMap.id := by
    rw [← P.cohomologyMap_comp, hfg, P.cohomologyMap_id]
  have hg : (P.cohomologyMap g q).comp (P.cohomologyMap f q) = LinearMap.id := by
    rw [← P.cohomologyMap_comp, hgf, P.cohomologyMap_id]
  let B : P.cohomology ρ' π' q ≃ₗ[ℂ] P.cohomology γ τ q :=
    LinearEquiv.ofLinearMap (P.cohomologyMap f q) (P.cohomologyMap g q) hf hg
  refine ⟨⟨B⟩, ?_⟩
  intro c c' hc
  obtain ⟨z, hz, hzc⟩ := P.cohomologyMap_mk_exists f q c
  obtain ⟨z', hz', hzc'⟩ := P.cohomologyMap_mk_exists f q c'
  have hzop : z'.val = SM.compAlternatingMap (z.val.compLinearMap D) := by
    apply AlternatingMap.ext
    intro x
    have h₁ := congrArg (fun u : R.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] M ⊗[ℂ] W => u x) hz'
    have h₂ := congrArg (fun u : R.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] W => u x) hc
    have h₃ := congrArg (fun u : R.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] M ⊗[ℂ] W =>
      u (fun i => D (x i))) hz
    exact h₁.trans ((congrArg e h₂).trans ((hS _).trans (congrArg SM h₃.symm)))
  apply B.injective
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  exact (congrArg (a • ·) hzc).trans ((hT z z' hzop).trans hzc'.symm)

private theorem trace_scalar_shifted_exteriorPower {H : Type*} [AddCommGroup H] [Module ℂ H]
    (n r q : ℕ) (a : ℂ)
    (hzero : q < r → Subsingleton H)
    (hwedge : r ≤ q → Nonempty (H ≃ₗ[ℂ] ⋀[ℂ]^(q - r) (Fin n → ℂ))) :
    LinearMap.trace ℂ H (a • LinearMap.id) =
      a * (if r ≤ q then (n.choose (q - r) : ℂ) else 0) := by
  by_cases hq : r ≤ q
  · obtain ⟨E⟩ := hwedge hq
    let : FiniteDimensional ℂ H := FiniteDimensional.of_injective E.toLinearMap E.injective
    have hdim := E.finrank_eq
    rw [exteriorPower.finrank_eq] at hdim
    simp [map_smul, smul_eq_mul, hq, hdim]
  · let : Subsingleton H := hzero (Nat.lt_of_not_ge hq)
    simp [trace_eq_zero_of_subsingleton, hq]

set_option maxHeartbeats 4500000 in
private theorem complex_twistedEulerPoincare_of_principalSeries {n : ℕ}
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : star J = J) (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hR : ∀ g, R.toUnits g = g)
    (hdag : ∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a)
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (eP : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (heL : ∀ X : R.lieAlgebra,
      eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()))
    (hcurve : ∀ X : R.lieAlgebra,
      IsComplexTangent (fun t => R.exp (t • X)) (X : MatrixAlgebra n))
    (dθ : Module.End ℂ R.complexLieAlgebra)
    (hdθ : ∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (κ : Fin n → ℤ) (hκ : StrictAnti κ)
    (χ : Fin n → ComplexCharacterData)
    (hχe : ∀ i, (χ i).exponent = 0)
    (hχw : ∀ i, (χ i).weight = 2 * baseChangeWeight κ false i + (n : ℤ) - 1 - 2 * (i : ℕ))
    (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)) (hFin : FiniteDimensional ℂ F.Space)
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (hξ : IsIrreducibleLieRepresentation ξ)
    (hwt : IsHarrisUnitaryHighestWeight ξ (fun b => baseChangeWeight κ (!b)))
    (hDiff : ∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξ (complexification X) x) 0)
    (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet))
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (θF : F.Space →L[ℂ] F.Space)
    (hθF : ∀ g, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF)
    (hθF₂ : θF ∘L θF = ContinuousLinearMap.id ℂ F.Space)
    (θFK : Module.End ℂ (harishChandraSpace R F.toFrechet))
    (hθFK : ∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space))
    (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hV : IsHarishChandraModuleOf R V.toFrechet ρ dρ)
    (I : V.Space →L[ℂ] V.Space)
    (hI : ∀ g, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I)
    (hI₂ : I ∘L I = ContinuousLinearMap.id ℂ V.Space)
    (IK : Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hIK : ∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space))
    (e : ℂ) (he : R.HasTwistedEulerPoincare ρ dρ ρF dF dθ (TensorProduct.map IK θFK) e) :
    let ds := List.ofFn χ
    let ρM := (complexStandardRep n ds).comp eK.toMonoidHom
    let πM := (complexStandardLie n ds).comp eL.toLieHom
    ∀ E : harishChandraSpace R V.toFrechet ≃ₗ[ℂ]
      kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n),
      (∀ k x, E (ρ k x) = ρM k (E x)) →
      (∀ X x, E (dρ X x) = πM X (E x)) →
      e = 2 ^ n ∨ e = -2 ^ n := by
  intro ds ρM πM E hEK hEL
  let W := harishChandraSpace R F.toFrechet
  let M := kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
  let H (q : ℕ) := R.cohomologyWithCoefficients ρ dρ ρF dF q
  let HM (q : ℕ) := R.cohomologyWithCoefficients ρM πM ρF dF q
  let r := n * (n - 1) / 2
  have : FiniteDimensional ℂ F.Space := hFin
  have : FiniteDimensional ℂ F.toFrechet.Space := hFin
  have : FiniteDimensional ℂ W := inferInstanceAs (Module.Finite ℂ (harishChandraSpace R F.toFrechet))
  obtain ⟨j, D₀, D, hj, hθ, hK, hD₀, hD, hExp, hAd⟩ :=
    complex_cartan_twist_coordinates σ J hJ hσ R hR hdag dθ hdθ
  obtain ⟨hB₂, hBK, hBL, hIKj⟩ :=
    complex_cartan_twist_intertwiner R σ j hj hθ hK D₀ D hD hExp V ρ dρ hV I hI hI₂ IK hIK
  obtain ⟨hA₂, hAK, hAL, hθFKj⟩ :=
    complex_cartan_twist_intertwiner R σ j hj hθ hK D₀ D hD hExp F ρF dF hF θF hθF hθF₂ θFK hθFK
  let B := (ρ j).comp IK
  let A := (ρF j).comp θFK
  let IM : Module.End ℂ M := E.conj B
  have hIM (x : harishChandraSpace R V.toFrechet) : E (B x) = IM (E x) := by
    rw [show IM = E.conj B from rfl, LinearEquiv.conj_apply_apply, E.symm_apply_apply]
  have hIM₂ : IM.comp IM = LinearMap.id := by
    rw [show IM = E.conj B from rfl, ← E.conj_comp, show B.comp B = _ from hB₂, E.conj_id]
  have hIMK (k : R.maximalCompact) (x : M) : IM (ρM k x) = ρM k (IM x) := by
    obtain ⟨y, rfl⟩ := E.surjective x
    rw [← hEK, ← hIM, ← hIM, ← hEK, hBK]
  have hIML (X : R.complexLieAlgebra) (x : M) : IM (πM (D X) x) = πM X (IM x) := by
    obtain ⟨y, rfl⟩ := E.surjective x
    rw [← hEL, ← hIM, ← hIM, ← hEL, hBL]
  have hD' (X Y : R.lieAlgebra)
      (hY : (Y : MatrixAlgebra n) = -compactInvolution n (X : MatrixAlgebra n)) :
      D.toLinearMap ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y := by
    rw [show D.toLinearMap ((1 : ℂ) ⊗ₜ[ℝ] X) = _ from hD X, Subtype.ext ((hD₀ X).trans hY.symm)]
  obtain ⟨ξ', hξ', hwt', hξ'D⟩ :=
    complex_coefficient_harishChandra_highestWeight R hcurve F ξ _ hξ hwt hDiff ρF dF hF
  obtain ⟨ε, hε, hcalc⟩ := complexPrincipalSeriesTwistedCohomology.{w₂}
    n κ hκ χ hχe hχw R hR hdag eK eL heK heL D hD' W ρF dF hF.2.2 ξ' hξ' hwt' hξ'D
    IM A hIM₂ hA₂ hIMK hAK hIML hAL
  obtain ⟨T, hT, rfl⟩ := he
  have htrace (q : ℕ) : LinearMap.trace ℂ (H q) (T q) =
      (ε * (-1 : ℂ) ^ (q - r)) * (if r ≤ q then (n.choose (q - r) : ℂ) else 0) := by
    obtain ⟨hzero, hwedge, hscalarM⟩ := hcalc q
    obtain ⟨⟨Eₕ⟩, hscalar⟩ := twisted_cohomology_scalar_of_equiv R ρ ρM ρF dρ πM dF
      E hEK hEL D.toLinearMap B IM A hIM q (ε * (-1 : ℂ) ^ (q - r)) hscalarM
    let a := ε * (-1 : ℂ) ^ (q - r)
    have hscalarθ := (complex_twisted_operator_iff_cartan R ρ ρF dρ dF j dθ D.toLinearMap hAd
      IK θFK hIKj hθFKj q (a • (LinearMap.id : Module.End ℂ (H q)))).mpr hscalar
    obtain ⟨_, _, huniq⟩ := complexTwistedCohomologyOperator_existsUnique.{w, w₂} σ J hJ hσ R hR
      hdag dθ hdθ V.toFrechet F.toFrechet ρ dρ hV ρF dF hF I θF hI hθF IK θFK hIK hθFK q
    have hTq : T q = a • (LinearMap.id : Module.End ℂ (H q)) :=
      (huniq _ (hT q)).trans (huniq _ hscalarθ).symm
    refine (congrArg (LinearMap.trace ℂ (H q)) hTq).trans
      (trace_scalar_shifted_exteriorPower n r q a ?_ ?_)
    · intro hq
      let : Subsingleton (HM q) := hzero hq
      exact Eₕ.injective.subsingleton
    · exact fun hq => (hwedge hq).map Eₕ.trans
  have hsum := Finset.sum_congr
    (rfl : Finset.range (Module.finrank ℂ R.complexLieAlgebra + 1) = _) fun q _ =>
      congrArg ((-1 : ℂ) ^ q * ·) (htrace q)
  rw [hsum]
  exact alternating_binomial_sum n r _ (complex_cohomology_degree_bound R eP) ε hε

set_option maxHeartbeats 600000 in
private theorem complex_harishChandra_standard_equiv {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hR : ∀ g, R.toUnits g = g)
    (hdag : ∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a)
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (eP : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool)
    (heP : ∀ (z : ℂ) (X : R.lieAlgebra),
      eP (z ⊗ₜ[ℝ] X) = z • complexification (X : MatrixAlgebra n))
    (hcurve : ∀ X : R.lieAlgebra,
      IsComplexTangent (fun t => R.exp (t • X)) (X : MatrixAlgebra n))
    (P : ComplexGroupRepresentation n) (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (U : V.Space ≃L[ℂ] P.Space)
    (hU : ∀ g x, U (V.action g x) = P.action g (U x))
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hV : IsHarishChandraModuleOf R V.toFrechet ρ dρ)
    (ds : List ComplexCharacterData)
    (S : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
      ≃ₗ[ℂ] (complexFinite n P.action).toSubmodule)
    (hSK : ∀ (k : R.maximalCompact) x,
      (S (complexStandardRep n ds (eK k) x) : P.Space) =
        P.action (k : ComplexGroup n) (S x : P.Space))
    (hSL : ∀ (X : R.complexLieAlgebra) x,
      S (complexStandardLie n ds (eL X) x) = P.lie (eP X) (S x)) :
    ∃ E : harishChandraSpace R V.toFrechet ≃ₗ[ℂ]
        kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n),
      (∀ k x, E (ρ k x) = complexStandardRep n ds (eK k) (E x)) ∧
      ∀ X x, E (dρ X x) = complexStandardLie n ds (eL X) (E x) := by
  obtain ⟨_, _, _, B, _, hBK, hBL⟩ :=
    complexGroupHarishChandraComparison n R hR hdag eP heP hcurve P V U hU ρ dρ hV
  let E := B.trans S.symm
  have hE (x : harishChandraSpace R V.toFrechet) : S (E x) = B x := S.apply_symm_apply _
  refine ⟨E, fun k x => S.injective (Subtype.ext ?_), fun X x => S.injective ?_⟩
  · rw [hE, hSK, hE, hBK]
  · rw [hE, hSL, hE, hBL]

private theorem twistedEulerPoincareValue_of_regularPrincipalSeries (n : ℕ)
    (hprincipal : ComplexRegularUnitaryPrincipalSeriesStatement n) :
    TwistedEulerPoincareValueStatement.{w, w₂} n := by
  intro σ J hJ hσ R hR hdag dθ hdθ κ hκ F hFin ξ hξ hwt hDiff ρF dF hF θF hθF hθF₂
    θFK hθFK P V U hU ρ dρ hV I hI hI₂ IK hIK e he
  refine ⟨?_, complex_twistedEulerPoincare_zero R hR hdag κ F hFin ξ hξ hwt hDiff
    ρF dF hF P V U hU ρ dρ hV dθ _ e he⟩
  intro hchar
  obtain ⟨χ, hχe, hχw, S, hSK, hSL⟩ := hprincipal κ hκ P hchar
  obtain ⟨eK, eL, eP, heK, heL, heP, hcurve, _⟩ := complexGeneralLinearCoordinates n R hR hdag
  let ds := List.ofFn χ
  have hSL' (Z : R.complexLieAlgebra)
      (x : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
      S (complexStandardLie n ds (eL Z) x) = P.lie (eP Z) (S x) := by
    have hOne (X : R.lieAlgebra) :
        S (complexStandardLie n ds (eL ((1 : ℂ) ⊗ₜ[ℝ] X)) x) =
          P.lie (eP ((1 : ℂ) ⊗ₜ[ℝ] X)) (S x) := by
      rw [heL, heP, one_smul]
      exact hSL (X : MatrixAlgebra n) x
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
        have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp only [hz, map_smul, LinearMap.smul_apply, hOne]
    | add Z₁ Z₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  obtain ⟨E, hEK, hEL⟩ :=
    complex_harishChandra_standard_equiv R hR hdag eK eL eP heP hcurve P V U hU ρ dρ hV
      ds S (fun k x => hSK (eK k) (k : ComplexGroup n) (heK k) x) hSL'
  exact complex_twistedEulerPoincare_of_principalSeries σ J hJ hσ R hR hdag eK eL eP
    heK (heL 1) hcurve dθ hdθ κ hκ χ hχe hχw F hFin ξ hξ hwt hDiff ρF dF hF
    θF hθF hθF₂ θFK hθFK V ρ dρ hV I hI hI₂ IK hIK e he E hEK hEL

/-- The twisted Euler–Poincaré number is a signed power of two at the
cohomological infinitesimal character and vanishes at other characters. -/
theorem twistedEulerPoincareValue (n : ℕ) : TwistedEulerPoincareValueStatement.{w, w₂} n :=
  twistedEulerPoincareValue_of_regularPrincipalSeries n (complexRegularUnitaryPrincipalSeries n)

end Langlands.RealReductive
