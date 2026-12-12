import Langlands.Algebra.ReducedNormSubfield
import Langlands.Representation.Archimedean.HarishChandraRegularSetHaar
import Langlands.Shimura.Unitary.HarrisEllipticWeylImageBound
import Langlands.Shimura.Unitary.HarrisUnitaryConnectedness
import Batteries.Tactic.OpenPrivate

/-! # The placewise regular Harris unitary set is Haar-conull -/

noncomputable section

open Polynomial MeasureTheory Set
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.BaseChange Langlands.GeneralLinear Langlands.JacquetLanglands

open private isFiniteDimensionalCoefficient_charpoly_coeff_sub_one from
  Langlands.Representation.Archimedean.HarishChandraRegularSetHaar
open private adjointCharpoly_of_upperTriangular triangularDiagonalUnit from
  Langlands.BaseChange.WeylDiscriminantRegularity
open private secondCountableTopology_harrisBallGroup from
  Langlands.Shimura.Unitary.HarrisBallTrivialization

private theorem charpoly_piMap {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : I → Module.End ℂ V) :
    (LinearMap.piMap f).charpoly = ∏ j, (f j).charpoly := by
  classical
  let b := Module.finBasis ℂ V
  let B := (Pi.basis (fun _ : I => b)).reindex <|
    (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  simp_rw [← LinearMap.charpoly_toMatrix (b := B) (LinearMap.piMap f),
    ← LinearMap.charpoly_toMatrix (b := b)]
  have h : LinearMap.toMatrix B B (LinearMap.piMap f) =
      Matrix.blockDiagonal (fun j => LinearMap.toMatrix b b (f j)) := by
    apply Matrix.ext
    intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    unfold B
    simp only [LinearMap.toMatrix_apply', Matrix.blockDiagonal_apply, Module.Basis.coe_reindex,
      Function.comp_apply, Module.Basis.repr_reindex_apply, Equiv.symm_trans_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply,
      Prod.swap_prod_mk, Pi.basis_apply, Pi.basis_repr, LinearMap.piMap, LinearMap.pi_apply,
      LinearMap.coe_comp, LinearMap.coe_proj, Function.eval, Pi.single_apply]
    split_ifs with h
    · rw [h]
    · simp
  rw [h, CentralSimple.charpoly_blockDiagonal]

private theorem pow_dvd_adjointCharpoly {n : ℕ} (g : GeneralLinear n ℂ) :
    X ^ n ∣ (linearAdjoint g - LinearMap.id).charpoly := by
  classical
  let ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp (zpowersHom (GeneralLinear n ℂ) g)
  obtain ⟨P, Q, hPQ, htri⟩ := LieKolchin.exists_triangularizing_cyclic n ρ
  let k : GeneralLinear n ℂ := ⟨Q, P, mul_eq_one_comm.mp hPQ, hPQ⟩
  let t := k * g * k⁻¹
  have ht : t.val.IsUpperTriangular := by
    intro i j hj
    have hρ : ρ (Multiplicative.ofAdd 1) = g.val := by simp [ρ]
    have h := htri (Multiplicative.ofAdd 1) i j hj
    rw [hρ] at h
    exact h
  have hk₁ : k.val * (k⁻¹).val = 1 := k.val_inv
  have hk₂ : (k⁻¹).val * k.val = 1 := k.inv_val
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearEquiv.ofLinearMap (linearAdjoint k) (linearAdjoint k⁻¹)
      (LinearMap.ext fun Y => by
        change linearAdjoint k (linearAdjoint k⁻¹ Y) = Y
        simp only [linearAdjoint_apply, inv_inv, mul_assoc, hk₁, mul_one]
        rw [← mul_assoc, hk₁, one_mul])
      (LinearMap.ext fun Y => by
        change linearAdjoint k⁻¹ (linearAdjoint k Y) = Y
        simp only [linearAdjoint_apply, inv_inv, mul_assoc, hk₂, mul_one]
        rw [← mul_assoc, hk₂, one_mul])
  have he : e.conj (linearAdjoint g - LinearMap.id) = linearAdjoint t - LinearMap.id := by
    apply LinearMap.ext
    intro Y
    change linearAdjoint k (linearAdjoint g (linearAdjoint k⁻¹ Y) - linearAdjoint k⁻¹ Y) =
      linearAdjoint (k * g * k⁻¹) Y - Y
    rw [map_sub]
    simp only [linearAdjoint_apply, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, hk₁, mul_one]
    rw [← mul_assoc k.val (k⁻¹).val, hk₁, one_mul]
  rw [← e.charpoly_conj, he, adjointCharpoly_of_upperTriangular t ht]
  let f (p : Fin n × Fin n) : ℂ[X] := X - C (t.val p.1 p.1 * (t⁻¹).val p.2 p.2 - 1)
  have hf (i : Fin n) : f (i, i) = X := by
    have hi : t.val i i * (t⁻¹).val i i = 1 := (triangularDiagonalUnit t ht i).val_inv
    change X - C (t.val i i * (t⁻¹).val i i - 1) = X
    rw [hi, sub_self, map_zero, sub_zero]
  let diag : Fin n ↪ Fin n × Fin n := ⟨fun i => (i, i), fun _ _ h => congrArg Prod.fst h⟩
  have hprod : ∏ p ∈ Finset.univ.map diag, f p = X ^ n := by
    rw [Finset.prod_map]
    change (∏ i : Fin n, f (i, i)) = _
    simp [hf]
  rw [← hprod]
  exact Finset.prod_dvd_prod_of_subset _ _ f (Finset.subset_univ _)

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "N" => (r + 1)
local notation "A" => Matrix (Fin N) (Fin N) ℂ
local notation "G" => HarrisUnitaryGroup N I d
local notation "S" => HarrisUnitaryLieModel N I d
local notation "L" => HarrisUnitaryLieAlgebra N I
local notation "D" => harrisUnitaryAdjointDefect (n := N) (I := I) (d := d)
local notation "v" => harrisUnitaryMatrix (n := N) (I := I) (d := d)
local notation "RF" => harrisUnitaryLieRealForm N I d

private def harrisAdjointRepresentation : Representation ℝ G S where
  toFun := harrisUnitaryLieModelAd
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (1 : I → A) * (x : I → A) * 1 = x
    simp only [one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (harrisUnitaryLieModelAd (g * h) x : I → A) =
      harrisUnitaryLieModelAd g (harrisUnitaryLieModelAd h x)
    simp only [coe_harrisUnitaryLieModelAd, mul_inv_rev]
    change (v g * v h) * (x : I → A) * (v h⁻¹ * v g⁻¹) =
      v g * (v h * (x : I → A) * v h⁻¹) * v g⁻¹
    simp only [mul_assoc]

private def regularCoefficient (g : G) : ℝ := (D g).charpoly.coeff (Fintype.card I * N)

private theorem regularCoefficient_eq (g : G) :
    (regularCoefficient g : ℂ) = ∏ j, weylDiscriminant (harrisUnitaryComponentUnit g j) := by
  classical
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (I → A))
  let T (j : I) := adjointDefect (harrisUnitaryComponentUnit g j)
  let U : Module.End ℂ L := LinearMap.piMap T
  have hU (x : S) : U ((RF).incl x) = (RF).incl (D g x) := by
    funext j
    exact (harrisUnitaryAdjointDefect_component g x j).symm
  have hc := (RF).charpolyOfRealForm (D g) U hU
  have hchar : U.charpoly = ∏ j, (T j).charpoly := charpoly_piMap T
  have hpow (j : I) : X ^ N ∣ (T j).charpoly := pow_dvd_adjointCharpoly _
  choose q hq using hpow
  have hcoeff (j : I) : weylDiscriminant (harrisUnitaryComponentUnit g j) = (q j).coeff 0 := by
    change ((T j).charpoly).coeff N = _
    rw [hq j]
    simpa only [zero_add] using coeff_X_pow_mul (q j) N 0
  have hmap := congrArg (fun p : ℂ[X] => p.coeff (Fintype.card I * N)) hc
  change U.charpoly.coeff (Fintype.card I * N) =
    (((D g).charpoly).map (algebraMap ℝ ℂ)).coeff (Fintype.card I * N) at hmap
  rw [coeff_map] at hmap
  change U.charpoly.coeff (Fintype.card I * N) = (regularCoefficient g : ℂ) at hmap
  rw [← hmap, hchar]
  simp_rw [hq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul,
    mul_comm N (Fintype.card I), hcoeff]
  have hshift : (X ^ (Fintype.card I * N) * ∏ j, q j).coeff (Fintype.card I * N) =
      (∏ j, q j).coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul (∏ j, q j) (Fintype.card I * N) 0
  rw [hshift]
  simp only [coeff_zero_eq_eval_zero, eval_prod]

private theorem regularCoefficient_ne_zero (g : G) :
    regularCoefficient g ≠ 0 ↔ g ∈ harrisUnitaryRegularSet N I d := by
  rw [← Complex.ofReal_ne_zero, regularCoefficient_eq, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, harrisUnitaryRegularSet, Set.mem_ofPred_eq]
  refine forall_congr' fun j => ?_
  rw [complexWeylDiscriminantRegularity, JacquetLanglands.IsRegularSemisimple,
    Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
      (IsAlgClosed.splits _)]

private theorem regularSet_nonempty : (harrisUnitaryRegularSet N I d).Nonempty := by
  let θ (_ : I) (i : Fin N) : ℝ := i.val / (r + 1 : ℝ)
  refine ⟨harrisEllipticCartan N I d θ, fun j => ?_⟩
  let phase (i : Fin N) := Complex.exp ((θ j i : ℂ) * Complex.I)
  have hθ (i : Fin N) : Complex.arg (phase i) = θ j i := by
    change Complex.arg (Complex.exp ((θ j i : ℂ) * Complex.I)) = θ j i
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    have hr : 0 < (r : ℝ) + 1 := by positivity
    have h₀ : 0 ≤ θ j i := div_nonneg (Nat.cast_nonneg _) hr.le
    have h₁ : θ j i ≤ 1 := (div_le_one hr).mpr (by exact_mod_cast i.isLt.le)
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hinj : Function.Injective phase := by
    intro i k h
    have ht := congrArg Complex.arg h
    rw [hθ, hθ] at ht
    have hr : (r : ℝ) + 1 ≠ 0 := by positivity
    have he := (div_left_inj' hr).mp ht
    exact Fin.ext (by exact_mod_cast he)
  change (v (harrisEllipticCartan N I d θ) j).charpoly.Separable
  rw [harrisEllipticCartan_matrix]
  change (Matrix.diagonal phase).charpoly.Separable
  have hroots : (Matrix.diagonal phase).charpoly.roots = (List.ofFn phase : Multiset ℂ) := by
    rw [Matrix.charpoly_diagonal, ← roots_multiset_prod_X_sub_C (List.ofFn phase : Multiset ℂ),
      Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [← Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
    (IsAlgClosed.splits _), hroots, Multiset.coe_nodup]
  exact List.nodup_ofFn.mpr hinj

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]

/-- The nonregular locus in the multiplier-one group has Haar measure zero. -/
def HarrisRegularHaarStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 1) I d)›;
  have := ‹Fintype I›;
  ∀ (μ : Measure G) [μ.IsHaarMeasure], μ (harrisUnitaryRegularSet N I d)ᶜ = 0

theorem harrisRegularHaar : HarrisRegularHaarStatement (r := r) (I := I) (d := d) := by
  intro μ hμ
  let : ConnectedSpace G := harrisUnitaryConnectedness (r := r)
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  obtain ⟨b, hb⟩ := regularSet_nonempty (r := r) (I := I) (d := d)
  have hf : IsFiniteDimensionalCoefficient (regularCoefficient (r := r) (I := I) (d := d)) :=
    isFiniteDimensionalCoefficient_charpoly_coeff_sub_one harrisAdjointRepresentation
      (Module.finBasis ℝ S) (Fintype.card I * N)
  have hc : Continuous (regularCoefficient (r := r) (I := I) (d := d)) := by
    have heq : regularCoefficient (r := r) (I := I) (d := d) =
        fun g : G => (∏ j, weylDiscriminant (harrisUnitaryComponentUnit g j)).re := by
      funext g
      rw [← regularCoefficient_eq]
      rfl
    rw [heq]
    exact Complex.continuous_re.comp (continuous_finsetProd _ fun j _ =>
      continuous_weylDiscriminant.comp (continuous_harrisUnitaryComponentUnit j))
  have hn := hf.measure_zero_on_connectedComponent hc μ
    (a := b) mem_connectedComponent (by exact (regularCoefficient_ne_zero b).mpr hb)
  have heq : (harrisUnitaryRegularSet N I d)ᶜ =
      {g : G | g ∈ connectedComponent b ∧ regularCoefficient g = 0} := by
    ext g
    simp [PreconnectedSpace.connectedComponent_eq_univ, ← regularCoefficient_ne_zero]
  rw [heq]
  exact hn

end Langlands.Shimura
