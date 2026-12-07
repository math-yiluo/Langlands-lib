import Langlands.Covering.KazhdanPatterson.KPWhittakerTorusCoordinates
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension

/-! # The shell function of a simple intertwiner

The transpose of a simple intertwiner on Whittaker functionals is an integral over `t ∈ Fˣ` of
`ψ(t⁻¹)` against the value of the inducing representation of the lifted Borel subgroup at the
diagonal factor `γ_t` of the simple Gauss decomposition (Kazhdan–Patterson, *Metaplectic forms*,
Lemma I.3.3 and its proof). This file computes that integrand on the covered torus: it is
`|t|⁻¹` times a right translate by `γ_t` (`torusEvaluation_kpBorelInducing_gaussFactor`), and the
right translations by `γ_t` satisfy a unit law (`representation_kpSimpleGaussTorus_mul_left`) and a
power law (`representation_kpSimpleGaussTorus_pow_mul`). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory
open scoped NNReal commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A homomorphism from `Fˣ` to the positive reals is invariant under negation. -/
private theorem nnrealUnits_hom_neg (f : Fˣ →* ℝ≥0ˣ) (x : Fˣ) : f (-x) = f x := by
  have h1 : f (-1) = 1 := by
    have h : f (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    apply Units.ext
    have h' := congrArg (fun u : ℝ≥0ˣ => (u : ℝ≥0)) h
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h'
    exact (pow_left_inj₀ zero_le zero_le_one two_ne_zero).mp (h'.trans (one_pow 2).symm)
  rw [← neg_one_mul x, map_mul, h1, one_mul]

/-- The root product of a diagonal element depends only on the absolute values of its
entries. -/
private theorem upperRootProduct_congr (w : Equiv.Perm (Fin (r + 1))) {t s : Fin (r + 1) → Fˣ}
    (h : ∀ j, (LocalFieldData.ofInstances F).normalizedAbsUnits (t j) =
      (LocalFieldData.ofInstances F).normalizedAbsUnits (s j)) :
    GeneralLinear.upperRootProduct F w t = GeneralLinear.upperRootProduct F w s := by
  unfold GeneralLinear.upperRootProduct
  simp only [h]

section GaussTorus

variable {i : Fin r} {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

variable (i) in
/-- The diagonal factor `γ_t` of the simple Gauss decomposition, as an element of the covered
torus. -/
def kpSimpleGaussTorus (t : Fˣ) : T̃ :=
  kpSimpleResidueTorusLift σ hn g i hg t

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpSimpleGaussTorus_coe (t : Fˣ) :
    ((kpSimpleGaussTorus hn i hg t : T̃) : σ.Extension) = kpSimpleResidueChangeLift σ g i t :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal coordinates of `γ_t` are `-t⁻¹` and `t` at the two positions of the simple
root. -/
theorem torusUnits_kpSimpleGaussTorus (t : Fˣ) :
    torusUnits σ (kpSimpleGaussTorus hn i hg t) =
      fun j => if j = i.castSucc then -t⁻¹ else if j = i.succ then t else 1 :=
  torusUnits_kpSimpleResidueTorusLift hn i hg t

/-- The half modulus of `γ_t` is `|t|⁻¹`. -/
theorem kpTorusHalfModulus_kpSimpleGaussTorus (t : Fˣ) :
    (kpTorusHalfModulus σ D hn (kpSimpleGaussTorus hn i hg t) : ℝ≥0) =
      ((LocalFieldData.ofInstances F).normalizedAbsUnits t⁻¹ : ℝ≥0) := by
  have hab := simpleSwap_castSucc_ne_succ i
  let d : Fin (r + 1) → Fˣ := fun j => if j = i.castSucc then -t⁻¹ else if j = i.succ then t else 1
  have hd : projection σ (kpSimpleResidueChangeLift σ g i t) = diagonalUnits d :=
    projection_kpSimpleResidueChangeLift σ hn g i t hg
  have ht : ((projection σ (kpSimpleGaussTorus hn i hg t).val : GeneralLinear (r + 1) F) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) F) = Matrix.diagonal fun k => ((d k : Fˣ) : F) := by
    rw [kpSimpleGaussTorus_coe, hd, GeneralLinear.Iwasawa.diagonalUnits_val]
  have habs : ∀ j, (LocalFieldData.ofInstances F).normalizedAbsUnits (d j) =
      (LocalFieldData.ofInstances F).normalizedAbsUnits
        (kpRootDiagonal i.castSucc i.succ t⁻¹ j) := by
    intro j
    rw [kpRootDiagonal_apply hab]
    by_cases h1 : j = i.castSucc
    · simp only [d, h1, ite_true]
      exact nnrealUnits_hom_neg _ _
    · by_cases h2 : j = i.succ
      · simp only [d, h2, hab.symm, ite_true, ite_false, inv_inv]
      · simp only [d, h1, h2, ite_false]
  rw [kpTorusHalfModulus_val, kpTorusModulus_eq hn _ d ht, upperRootProduct_congr 1 habs,
    upperRootProduct_one_kpRootDiagonal, Units.val_pow_eq_pow_val, NNReal.sqrt_sq]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating `γ_t` by a lift of the diagonal unit `u` in the first position of the simple
root gives `γ_{ut}`: `γ_{ut} = (g⁻¹ x g) γ_t x⁻¹`. -/
theorem kpSimpleResidueChangeLift_mul_left {x : σ.Extension} {u : Fˣ}
    (hx : projection σ x = diagonalUnits (Pi.mulSingle i.castSucc u)) (t : Fˣ) :
    kpSimpleResidueChangeLift σ g i (u * t) =
      (g⁻¹ * x * g) * kpSimpleResidueChangeLift σ g i t * x⁻¹ := by
  have hab := simpleSwap_castSucc_ne_succ i
  have h1 : (Pi.mulSingle i.castSucc u : Fin (r + 1) → Fˣ) i.castSucc = u :=
    Pi.mulSingle_eq_same _ _
  have h2 : (Pi.mulSingle i.castSucc u : Fin (r + 1) → Fˣ) i.succ = 1 :=
    Pi.mulSingle_eq_of_ne hab.symm _
  have hU : x * kpTransvectionPowerLift σ hab (t : F) * x⁻¹ =
      kpTransvectionPowerLift σ hab ((u * t : Fˣ) : F) := by
    rw [conj_kpTransvectionPowerLift_of_diagonal σ hx hab, h1, h2]
    congr 1
    simp
  have hL : x * kpTransvectionPowerLift σ hab.symm (-(t : F)⁻¹) * x⁻¹ =
      kpTransvectionPowerLift σ hab.symm (-((u * t : Fˣ) : F)⁻¹) := by
    rw [conj_kpTransvectionPowerLift_of_diagonal σ hx hab.symm, h1, h2]
    congr 1
    simp only [Units.val_one, one_mul, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
    ring
  simp only [kpSimpleResidueChangeLift]
  rw [← hU, ← hL]
  group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by `g` moves a diagonal unit in the first position of the simple root to the
second position. -/
theorem torusUnits_torusPermutationConj_mulSingle {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) :
    torusUnits σ (torusPermutationConj σ hg x) = Pi.mulSingle i.succ u := by
  apply (torusUnits_eq_iff σ _ _).mpr
  rw [torusPermutationConj_apply_coe, map_mul, map_mul, map_inv, hg,
    (torusUnits_eq_iff σ x _).mp hx, permutation_inv_conj_diagonalUnits]
  exact congrArg diagonalUnits (kpDiagonalWeylPullback_swap_mulSingle u)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- In the covered torus, `γ_{ut} = (g⁻¹ x g) γ_t x⁻¹` for an element `x` with coordinates
`u` in the first position of the simple root. -/
theorem kpSimpleGaussTorus_mul_left {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (t : Fˣ) :
    kpSimpleGaussTorus hn i hg (u * t) =
      torusPermutationConj σ hg x * kpSimpleGaussTorus hn i hg t * x⁻¹ :=
  Subtype.ext (kpSimpleResidueChangeLift_mul_left ((torusUnits_eq_iff σ x _).mp hx) t)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The commutator of `γ_t` with an element whose coordinates are `a` in position `j` and `1`
elsewhere is the central coefficient `H(det(γ_t)^{2c+1} (γ_t)_j⁻¹, a)`. -/
theorem commutatorElement_kpSimpleGaussTorus (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (t : Fˣ) {x : T̃} {j : Fin (r + 1)} {a : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle j a) :
    ⁅kpSimpleGaussTorus hn i hg t, x⁆ = leviCoefficientInclusion σ (BlockShape.singletons (r + 1))
      (H (diagonalDeterminant (torusUnits σ (kpSimpleGaussTorus hn i hg t)) ^ (2 * c + 1) /
        torusUnits σ (kpSimpleGaussTorus hn i hg t) j) a) := by
  rw [commutatorElement_leviPreimage σ H c hσ, hx, torusCommutatorPairing_mulSingle H hskew]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The determinant of `γ_t` is `-1`. -/
theorem diagonalDeterminant_torusUnits_kpSimpleGaussTorus (t : Fˣ) :
    diagonalDeterminant (torusUnits σ (kpSimpleGaussTorus hn i hg t)) = -1 := by
  have hab := simpleSwap_castSucc_ne_succ i
  rw [torusUnits_kpSimpleGaussTorus, diagonalDeterminant_apply,
    Fintype.prod_eq_mul_prod_compl i.castSucc, Finset.prod_eq_single i.succ]
  · simp [hab.symm]
  · intro j hj hjb
    simp only [Finset.mem_compl, Finset.mem_singleton] at hj
    simp [hj, hjb]
  · intro h
    simp [hab.symm] at h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The commutator of `γ_t` with an element whose coordinates are `u` in the second position of
the simple root and `1` elsewhere is the coefficient `H(-t⁻¹, u)`. -/
theorem commutatorElement_kpSimpleGaussTorus_succ (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (t : Fˣ) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.succ u) :
    ⁅kpSimpleGaussTorus hn i hg t, x⁆ =
      leviCoefficientInclusion σ (BlockShape.singletons (r + 1)) (H (-t⁻¹) u) := by
  have hab := simpleSwap_castSucc_ne_succ i
  rw [commutatorElement_kpSimpleGaussTorus hn hg H c hσ hskew t hx,
    diagonalDeterminant_torusUnits_kpSimpleGaussTorus, torusUnits_kpSimpleGaussTorus]
  have hodd : ((-1 : Fˣ) ^ (2 * c + 1)) = -1 := Odd.neg_one_zpow ⟨c, rfl⟩
  simp only [hodd, hab.symm, ite_true, ite_false, div_eq_mul_inv, neg_one_mul]

end GaussTorus

section Power

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  {i : Fin r} {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- In the covered torus, `γ_{yⁿ t}` is `γ_t` times the central power section of the coroot of
`(i + 1, i)` at `y`. -/
theorem kpSimpleGaussTorus_pow_mul (y t : Fˣ) :
    kpSimpleGaussTorus hn i hg (y ^ n * t) =
      (kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.succ i.castSucc y)).val *
        kpSimpleGaussTorus hn i hg t :=
  Subtype.ext (kpSimpleResidueChangeLift_pow_mul σ H c hA hσ hn hg y t)

end Power

/-- A conjugation law for a representation on a joint eigenvector: if `x' γ = z γ x'` with `z`
acting by the scalar `κ`, and `v` is an eigenvector of `x` and `x'` with eigenvalues `α ≠ 0` and
`β`, then `ρ(x' γ x⁻¹) v = α⁻¹ β κ ρ(γ) v`. -/
private theorem representation_conj_of_eigen {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) {x x' γ z : G} (hz : x' * γ = z * γ * x') (v : V)
    {α β κ : ℂ} (hα0 : α ≠ 0) (hα : ρ x v = α • v) (hβ : ρ x' v = β • v)
    (hκ : ∀ w, ρ z w = κ • w) :
    ρ (x' * γ * x⁻¹) v = (α⁻¹ * β * κ) • ρ γ v := by
  have h1 : ρ x⁻¹ (ρ x v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hxinv : ρ x⁻¹ v = α⁻¹ • v := by
    calc ρ x⁻¹ v = α⁻¹ • (α • ρ x⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ hα0, one_smul]
      _ = α⁻¹ • v := by rw [← map_smul, ← hα, h1]
  calc ρ (x' * γ * x⁻¹) v = ρ (x' * γ) (ρ x⁻¹ v) := by rw [map_mul, Module.End.mul_apply]
    _ = α⁻¹ • ρ (z * γ * x') v := by rw [hxinv, map_smul, hz]
    _ = α⁻¹ • ρ z (ρ γ (ρ x' v)) := by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    _ = (α⁻¹ * β * κ) • ρ γ v := by
      rw [hβ, map_smul, map_smul, hκ]
      simp only [smul_smul, mul_assoc]

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- Vectors of the induced torus representation are determined by their torus evaluations. -/
theorem torusEvaluation_ext {v w : P.torusRepresentation.obj.obj}
    (h : ∀ b : T̃, P.torusEvaluation b v = P.torusEvaluation b w) : v = w :=
  Subtype.ext (Subtype.ext (funext h))

/-- The covered torus acts on the induced torus representation by right translation. -/
theorem torusEvaluation_representation (b m : T̃) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      P.torusEvaluation b (P.torusRepresentation.obj.representation m v) =
        P.torusEvaluation (b * m) v :=
  fun _ => rfl

/-- A central element of the covered torus acts on the induced torus representation by the
inducing character. -/
theorem representation_of_mem_center {z : T̃} (hz : z ∈ Subgroup.center T̃) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      P.torusRepresentation.obj.representation z v =
        (P.character ⟨z, P.maximal.center_le hz⟩ : ℂ) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  intro v
  apply torusEvaluation_ext
  intro b
  have hcomm : b * z = z * b := Subgroup.mem_center_iff.mp hz b
  have h1 : P.torusEvaluation b (P.torusRepresentation.obj.representation z v) =
      v.val.val (b * z) := rfl
  have h2 : v.val.val (b * z) = v.val.val (z * b) := congrArg v.val.val hcomm
  have h3 : v.val.val (z * b) =
      (P.character ⟨z, P.maximal.center_le hz⟩ : ℂ) * v.val.val b :=
    v.val.property ⟨z, P.maximal.center_le hz⟩ b
  have h4 : P.torusEvaluation b ((P.character ⟨z, P.maximal.center_le hz⟩ : ℂ) • v) =
      (P.character ⟨z, P.maximal.center_le hz⟩ : ℂ) * v.val.val b := rfl
  exact h1.trans (h2.trans (h3.trans h4.symm))

/-- The inducing representation of the lifted Borel subgroup acts on an element `m` of the
covered torus by `δ^{1/2}(m)` times right translation. -/
theorem torusEvaluation_kpBorelInducing (b m : T̃) (hm : (m : σ.Extension) ∈ kpBorel σ)
    (v : P.torusRepresentation.obj.obj) :
    P.torusEvaluation b (kpBorelInducing σ D hn ε P.torusRepresentation ⟨m.val, hm⟩ v) =
      (((kpTorusHalfModulus σ D hn m : ℝ≥0) : ℝ) : ℂ) * P.torusEvaluation (b * m) v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))
  let χ := ClosedSemidirect.trivialRadicalCharacter T
  let ρ := P.torusRepresentation.obj.representation
  have h1 : kpBorelInducing σ D hn ε P.torusRepresentation ⟨m.val, hm⟩ v =
      (((χ.inflation (T.sectionM m) : ℂ) * (T.halfModulus (T.projection (T.sectionM m)) : ℂ)) •
        ρ (T.projection (T.sectionM m)) v) := rfl
  have h2 : T.projection (T.sectionM m) = m := T.projection_sectionM m
  have h3 : (χ.inflation (T.sectionM m) : ℂ) = 1 := by
    rw [ClosedSemidirect.Character.inflation_sectionM χ m, Units.val_one]
  have h4 : kpBorelInducing σ D hn ε P.torusRepresentation ⟨m.val, hm⟩ v =
      ((1 : ℂ) * (T.halfModulus m : ℂ)) • ρ m v :=
    h1.trans (congrArg₂ (fun (c : ℂ) (p : T.M) => (c * (T.halfModulus p : ℂ)) • ρ p v) h3 h2)
  refine (congrArg (P.torusEvaluation b) h4).trans ?_
  change ((1 : ℂ) * (T.halfModulus m : ℂ)) * v.val.val (b * m) = _
  have h5 : (((kpTorusHalfModulus σ D hn m : ℝ≥0) : ℝ) : ℂ) = (T.halfModulus m : ℂ) := by
    rw [kpTorusHalfModulus_val]
    exact (ClosedSemidirect.Triple.halfModulus_apply T m).symm
  have h6 : P.torusEvaluation (b * m) v = v.val.val (b * m) := rfl
  exact (congrArg (· * v.val.val (b * m)) (one_mul _)).trans
    (congrArg₂ (· * ·) h5.symm h6.symm)

variable {i : Fin r} {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

/-- The shell integrand of a simple intertwiner: evaluating the inducing representation at the
diagonal Gauss factor `γ_t` gives `|t|⁻¹` times the value at `b γ_t`. -/
theorem torusEvaluation_kpBorelInducing_gaussFactor (b : T̃) (t : Fˣ)
    (v : P.torusRepresentation.obj.obj) :
    P.torusEvaluation b (kpBorelInducing σ D hn ε P.torusRepresentation
        (kpSimpleWhittakerGaussFactor σ hn i g hg t) v) =
      (((LocalFieldData.ofInstances F).normalizedAbsUnits t⁻¹ : ℝ≥0) : ℂ) *
        P.torusEvaluation (b * kpSimpleGaussTorus hn i hg t) v := by
  have h := torusEvaluation_kpBorelInducing hn P b (kpSimpleGaussTorus hn i hg t)
    (kpSimpleWhittakerGaussFactor σ hn i g hg t).property v
  have hm := congrArg (fun x : ℝ≥0 => ((x : ℝ) : ℂ))
    (kpTorusHalfModulus_kpSimpleGaussTorus (D := D) hn hg t)
  exact h.trans (congrArg (· * P.torusEvaluation (b * kpSimpleGaussTorus hn i hg t) v) hm)

/-- The unit law of the shell integrand on a joint eigenvector: if `x` has coordinates `u` in
the first position of the simple root, `ρ(x) v = α v` with `α ≠ 0` and `ρ(g⁻¹ x g) v = β v`, then
`ρ(γ_{ut}) v = α⁻¹ β ε(H(-t⁻¹, u))⁻¹ ρ(γ_t) v`. -/
theorem representation_kpSimpleGaussTorus_mul_left (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (t : Fˣ) :
    letI := D.topology
    ∀ (v : P.torusRepresentation.obj.obj) {α β : ℂ}, α ≠ 0 →
      P.torusRepresentation.obj.representation x v = α • v →
      P.torusRepresentation.obj.representation (torusPermutationConj σ hg x) v = β • v →
      P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg (u * t)) v =
        (α⁻¹ * β * ((ε.val (H (-t⁻¹) u) : ℂ))⁻¹) •
          P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg t) v := by
  let : TopologicalSpace σ.Extension := D.topology
  intro v α β hα0 hα hβ
  let ρ := P.torusRepresentation.obj.representation
  let x' := torusPermutationConj σ hg x
  let γ := kpSimpleGaussTorus hn i hg t
  have hx' : torusUnits σ x' = Pi.mulSingle i.succ u :=
    torusUnits_torusPermutationConj_mulSingle hg hx
  have hcomm : ⁅x', γ⁆ = leviCoefficientInclusion σ (BlockShape.singletons (r + 1))
      (H (-t⁻¹) u)⁻¹ := by
    rw [← commutatorElement_inv, commutatorElement_kpSimpleGaussTorus_succ hn hg H c hσ hskew t hx',
      map_inv]
  have hz : x' * γ = ⁅x', γ⁆ * γ * x' := by
    rw [commutatorElement_def]
    group
  have hκ : ∀ w, ρ ⁅x', γ⁆ w = ((ε.val (H (-t⁻¹) u) : ℂ))⁻¹ • w := by
    intro w
    rw [hcomm]
    refine (P.torusRepresentation.property _ w).trans ?_
    rw [map_inv, Units.val_inv_eq_inv_val]
  have hγ : kpSimpleGaussTorus hn i hg (u * t) = x' * γ * x⁻¹ :=
    kpSimpleGaussTorus_mul_left hn hg hx t
  have hmain : ρ (x' * γ * x⁻¹) v = (α⁻¹ * β * ((ε.val (H (-t⁻¹) u) : ℂ))⁻¹) • ρ γ v :=
    representation_conj_of_eigen ρ hz v hα0 hα hβ hκ
  exact (congrArg (fun y => ρ y v) hγ).trans hmain

/-- The power law of the shell integrand: `ρ(γ_{yⁿ t}) = χ(y) ρ(γ_t)`, where `χ` is the root power
character of the central character at the root `(i + 1, i)`. -/
theorem representation_kpSimpleGaussTorus_pow_mul (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (y t : Fˣ) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg (y ^ n * t)) v =
        (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) •
          P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg t) v := by
  let : TopologicalSpace σ.Extension := D.topology
  intro v
  let z := kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.succ i.castSucc y)
  have hγ : kpSimpleGaussTorus hn i hg (y ^ n * t) = z.val * kpSimpleGaussTorus hn i hg t :=
    kpSimpleGaussTorus_pow_mul hn H c hA hσ hg y t
  have hz := P.representation_of_mem_center z.property
    (P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg t) v)
  have hχ : (P.character ⟨z.val, P.maximal.center_le z.property⟩ : ℂ) =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) := rfl
  have hmul : P.torusRepresentation.obj.representation (z.val * kpSimpleGaussTorus hn i hg t) v =
      P.torusRepresentation.obj.representation z.val
        (P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg t) v) := by
    rw [map_mul, Module.End.mul_apply]
  refine (congrArg (fun m => P.torusRepresentation.obj.representation m v) hγ).trans ?_
  exact hmul.trans (hz.trans (congrArg (· • _) hχ))

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
