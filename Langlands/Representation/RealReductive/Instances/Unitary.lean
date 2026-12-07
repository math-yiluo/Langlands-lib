import Langlands.Representation.RealReductive.Basic
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# The unitary groups `U(p, q)` as linear real reductive groups

Following Wallach, *Real Reductive Groups I* (1988), Example 2.1.2 (7), printed p. 43, the
unitary group `U(p, q)` of the Hermitian form of signature `(p, q)` on `ℂⁿ`, `n = p + q`, is a
real reductive group. This module realizes it in the real algebra `Unit → M_n(ℂ)` with the
placewise conjugate transpose `X ↦ X*` (`Langlands.Shimura.piConjTranspose n Unit`) as
positive involution:

* `signatureFormGroup n σ J`: for a matrix `J` with `J* = J` and an involution `σ` of
  `Unit → M_n(ℂ)` acting as `X ↦ J X* J` on the single factor (then `J² = σ(1) = 1`), the
  unitary group `σ.unitary` as a `RealReductiveGroup`, with the equations
  `ℓ(X J X* J - 1) = 0` for the real linear functionals `ℓ` and with `hull = σ.unitary`;
* `unitaryGroup n p`: the case `J = signatureMatrix n p = diag(1_p, -1_q)`, `q = n - p`, on
  the group `(AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary`;
* `clozelNoncompactUnitary n`: the case `J = signatureMatrix n (n - 1)` on the carrier
  `(ClozelRealPlace.noncompactInvolution n).unitary` of `U(n - 1, 1)`, whose fixed subgroup
  `maximalCompact` is `harrisUnitaryK n Unit ()` (`clozelNoncompactUnitary_maximalCompact`);
* `clozelCompactUnitary n`: `unitaryGroup n n` on the carrier
  `(ClozelRealPlace.compactInvolution n).unitary` of `U(n)`, whose fixed subgroup is the
  whole group (`clozelCompactUnitary_maximalCompact`).

For `g` in the unitary group, `g J g* J = 1` and `J² = 1` give `(g*)⁻¹ = J g J`
(`signatureFormGroup_cartan_val`), so `g` is fixed by the Cartan involution exactly when
its component commutes with `J` (`signatureFormGroup_mem_maximalCompact_iff`). For `p ≤ n`
the elements of `U(p, q)` commuting with `diag(1_p, -1_q)` are the block diagonal ones, the
group `U(p) × U(q)`; this module does not prove that block decomposition.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

/-! ## The ambient algebra -/

/-- A finite product `∏_{i ∈ I} M_n(ℂ)` of complex matrix algebras with its product topology
carries the real module topology. -/
instance isModuleTopology_piMatrixComplex (n : ℕ) (I : Type*) [Finite I] :
    IsModuleTopology ℝ (I → Matrix (Fin n) (Fin n) ℂ) :=
  isModuleTopologyOfFiniteDimensional

/-! ## The unitary group of an involution `X ↦ J X* J` -/

section SignatureForm

variable (n : ℕ) (σ : AlgebraInvolution ℝ (𝕄 n)) (J : Matrix (Fin n) (Fin n) ℂ)

/-- The real polynomial functions `X ↦ ℓ(X J X* J - 1)` on `Unit → M_n(ℂ)`, for the real
linear functionals `ℓ`, where `J` is placed in the single factor. -/
def signatureEquations : Set ((𝕄 n) → ℝ) :=
  Set.range fun ℓ : Module.Dual ℝ (𝕄 n) =>
    fun X => ℓ (X * (fun _ => J) * star X * (fun _ => J) - 1)

/-- The bilinear form `(X, Y) ↦ ℓ(X J Y* J)`, whose diagonal gives the equations. -/
private def signatureBilin (ℓ : Module.Dual ℝ (𝕄 n)) : (𝕄 n) →ₗ[ℝ] (𝕄 n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => ℓ (X * (fun _ => J) * star Y * (fun _ => J)))
    (fun X₁ X₂ Y => by simp only [add_mul, map_add])
    (fun r X Y => by simp only [smul_mul_assoc, map_smul, smul_eq_mul])
    (fun X Y₁ Y₂ => by simp only [star_add, mul_add, add_mul, map_add])
    (fun r X Y => by
      rw [star_smul, star_trivial, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul])

/-- The functions `X ↦ ℓ(X J X* J - 1)` are real polynomial functions: each is the diagonal
of a real bilinear form plus a constant. -/
theorem signatureEquations_subset_polynomialFunctions :
    signatureEquations n J ⊆ polynomialFunctions (𝕄 n) := by
  rintro _ ⟨ℓ, rfl⟩
  change (fun X : 𝕄 n => ℓ (X * (fun _ => J) * star X * (fun _ => J) - 1)) ∈
    polynomialFunctions _
  have h : (fun X : 𝕄 n => ℓ (X * (fun _ => J) * star X * (fun _ => J) - 1)) =
      (fun X => signatureBilin n J ℓ X X) + fun _ => -ℓ 1 := by
    funext X
    simp [signatureBilin, sub_eq_add_neg]
  rw [h]
  exact Subalgebra.add_mem _ (bilin_diag_mem_polynomialFunctions _)
    (const_mem_polynomialFunctions _)

variable {n σ J}

/-- On `Unit → M_n(ℂ)`, an involution acting as `X ↦ J X* J` on the single factor is
`X ↦ J X* J` with `J` placed in that factor. -/
theorem signatureForm_eq (hσ : ∀ X, σ X () = J * star (X ()) * J) (X : 𝕄 n) :
    σ X = (fun _ => J) * star X * (fun _ => J) := by
  funext i
  exact hσ X

/-- If an involution acts as `X ↦ J X* J`, then `J² = σ(1) = 1`. -/
theorem signatureForm_mul_self (hσ : ∀ X, σ X () = J * star (X ()) * J) : J * J = 1 := by
  have h := hσ 1
  rw [σ.apply_one, Pi.one_apply, star_one, mul_one] at h
  exact h.symm

/-- An involution `X ↦ J X* J` with `J* = J` commutes with the conjugate transpose. -/
theorem signatureForm_star (hJ : star J = J) (hσ : ∀ X, σ X () = J * star (X ()) * J)
    (X : 𝕄 n) : σ (star X) = star (σ X) := by
  have hJ' : star (fun _ : Unit => J) = fun _ => J := by
    funext i
    exact hJ
  rw [signatureForm_eq hσ, signatureForm_eq hσ, star_mul, star_mul, star_star, hJ', mul_assoc]

/-- A unit `u` lies in the unitary group of `X ↦ J X* J` exactly when `u J u* J = 1`. -/
theorem signatureForm_mem_unitary_iff (hσ : ∀ X, σ X () = J * star (X ()) * J)
    (u : (𝕄 n)ˣ) :
    u ∈ σ.unitary ↔ (u : 𝕄 n) * (fun _ => J) * star (u : 𝕄 n) * (fun _ => J) = 1 := by
  rw [AlgebraInvolution.mem_unitary_iff, signatureForm_eq hσ]
  simp only [mul_assoc]

/-- The common zero set on units of `signatureEquations n J` is the unitary group of
`X ↦ J X* J`. -/
theorem signatureForm_mem_unitary_iff_equations (hσ : ∀ X, σ X () = J * star (X ()) * J)
    (u : (𝕄 n)ˣ) : u ∈ σ.unitary ↔ ∀ f ∈ signatureEquations n J, f u = 0 := by
  rw [signatureForm_mem_unitary_iff hσ, signatureEquations, Set.forall_mem_range,
    ← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff ℝ _).symm

/-- The unitary group of `X ↦ J X* J`, `J* = J`, is stable under the conjugate transpose. -/
theorem signatureForm_dagger_mem_unitary (hJ : star J = J)
    (hσ : ∀ X, σ X () = J * star (X ()) * J) {u : (𝕄 n)ˣ} (hu : u ∈ σ.unitary) :
    (piConjTranspose n Unit).units u ∈ σ.unitary := by
  rw [AlgebraInvolution.mem_unitary_iff] at hu ⊢
  have hinv : σ u = ((u⁻¹ : (𝕄 n)ˣ) : 𝕄 n) := (Units.inv_eq_of_mul_eq_one_right hu).symm
  rw [AlgebraInvolution.units_val, piConjTranspose_apply, signatureForm_star hJ hσ, ← star_mul,
    hinv, Units.inv_mul, star_one]

variable (n σ J)

/-- The unitary group of an involution `σ` of `Unit → M_n(ℂ)` acting as `X ↦ J X* J` on the
single factor, for `J* = J`, as a linear real reductive group (Wallach 1988, §2.1.1 and
Example 2.1.2 (7), printed pp. 42–43): `†` is the placewise conjugate transpose, positive by
`piConjTranspose_isPositive`; `toUnits` is the inclusion of `σ.unitary` in the units, with
its subgroup topology; the equations are `ℓ(X J X* J - 1) = 0` for the real linear
functionals `ℓ`; and the hull is the whole group `σ.unitary`. -/
def signatureFormGroup (hJ : star J = J) (hσ : ∀ X, σ X () = J * star (X ()) * J) :
    RealReductiveGroup (𝕄 n) σ.unitary where
  dagger := piConjTranspose n Unit
  dagger_isPositive := piConjTranspose_isPositive n Unit
  toUnits := σ.unitary.subtype
  isEmbedding := Topology.IsEmbedding.subtypeVal
  equations := signatureEquations n J
  equations_le := signatureEquations_subset_polynomialFunctions n J
  hull := σ.unitary
  mem_hull := signatureForm_mem_unitary_iff_equations hσ
  dagger_mem_hull _ hu := signatureForm_dagger_mem_unitary hJ hσ hu
  range_le := (Subgroup.range_subtype _).le
  isOpen_range := by
    rw [Subgroup.range_subtype, Subgroup.subgroupOf_self, Subgroup.coe_top]
    exact isOpen_univ
  dagger_mem_range g := ⟨⟨_, signatureForm_dagger_mem_unitary hJ hσ g.2⟩, rfl⟩

variable {n σ J}
variable (hJ : star J = J) (hσ : ∀ X, σ X () = J * star (X ()) * J)

@[simp] theorem signatureFormGroup_dagger :
    (signatureFormGroup n σ J hJ hσ).dagger = piConjTranspose n Unit := rfl

@[simp] theorem signatureFormGroup_toUnits (g : σ.unitary) :
    (signatureFormGroup n σ J hJ hσ).toUnits g = g := rfl

@[simp] theorem signatureFormGroup_equations :
    (signatureFormGroup n σ J hJ hσ).equations = signatureEquations n J := rfl

@[simp] theorem signatureFormGroup_hull :
    (signatureFormGroup n σ J hJ hσ).hull = σ.unitary := rfl

/-- The Cartan involution `θ(g) = (g*)⁻¹` of the unitary group of `X ↦ J X* J` is
`g ↦ J g J`. -/
theorem signatureFormGroup_cartan_val (g : σ.unitary) :
    ((((signatureFormGroup n σ J hJ hσ).cartan g : σ.unitary) : (𝕄 n)ˣ) : 𝕄 n) =
      (fun _ => J) * ((g : (𝕄 n)ˣ) : 𝕄 n) * (fun _ => J) := by
  set R := signatureFormGroup n σ J hJ hσ
  have hJ' : star (fun _ : Unit => J) = fun _ => J := by
    funext i
    exact hJ
  have hu := (AlgebraInvolution.mem_unitary_iff σ g).mp g.2
  have hinv : σ ((g : (𝕄 n)ˣ) : 𝕄 n) = ((g⁻¹ : (𝕄 n)ˣ) : 𝕄 n) :=
    (Units.inv_eq_of_mul_eq_one_right hu).symm
  change ((R.toUnits (R.cartan g) : (𝕄 n)ˣ) : 𝕄 n) = _
  rw [R.toUnits_cartan, R.cartanUnits_val, signatureFormGroup_dagger, piConjTranspose_apply,
    signatureFormGroup_toUnits, ← hinv, signatureForm_eq hσ, star_mul, star_mul, star_star, hJ',
    mul_assoc]

/-- An element of the unitary group of `X ↦ J X* J` is fixed by the Cartan involution exactly
when its component commutes with `J`. -/
theorem signatureFormGroup_mem_maximalCompact_iff (g : σ.unitary) :
    g ∈ (signatureFormGroup n σ J hJ hσ).maximalCompact ↔
      ((g : (𝕄 n)ˣ) : 𝕄 n) () * J = J * ((g : (𝕄 n)ˣ) : 𝕄 n) () := by
  have hJJ := signatureForm_mul_self hσ
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, signatureFormGroup_dagger,
    signatureFormGroup_toUnits, piConjTranspose_apply]
  set x := ((g : (𝕄 n)ˣ) : 𝕄 n) ()
  have hu : x * J * star x * J = 1 := by
    have h := congrFun ((signatureForm_mem_unitary_iff hσ (g : (𝕄 n)ˣ)).mp g.2) ()
    simpa only [Pi.mul_apply, Pi.star_apply, Pi.one_apply] using h
  have hfun : star ((g : (𝕄 n)ˣ) : 𝕄 n) * ((g : (𝕄 n)ˣ) : 𝕄 n) = 1 ↔ star x * x = 1 := by
    constructor
    · intro h
      simpa only [Pi.mul_apply, Pi.star_apply, Pi.one_apply] using congrFun h ()
    · intro h
      funext i
      simpa only [Pi.mul_apply, Pi.star_apply, Pi.one_apply] using h
  rw [hfun]
  have hxJ : x * J * star x = J := by
    calc x * J * star x = x * J * star x * J * J := by rw [mul_assoc _ J J, hJJ, mul_one]
      _ = J := by rw [hu, one_mul]
  constructor
  · intro h
    calc x * J = x * J * (star x * x) := by rw [h, mul_one]
      _ = (x * J * star x) * x := by simp only [mul_assoc]
      _ = J * x := by rw [hxJ]
  · intro h
    refine mul_eq_one_comm.mp ?_
    calc x * star x = (J * J) * x * star x * (J * J) := by rw [hJJ, one_mul, mul_one]
      _ = J * ((J * x) * star x * J) * J := by simp only [mul_assoc]
      _ = J * (x * J * star x * J) * J := by rw [← h]
      _ = 1 := by rw [hu, mul_one, hJJ]

end SignatureForm

/-! ## `U(p, q)` -/

/-- The signature matrix `signatureMatrix n p` is the identity once `n ≤ p`. -/
private theorem signatureMatrix_eq_one_of_le {n p : ℕ} (h : n ≤ p) :
    signatureMatrix n p = 1 := by
  rw [signatureMatrix, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp [lt_of_lt_of_le i.isLt h]

/-- `U(p, q)`, `q = n - p`, for `p ≤ n` (Wallach 1988, Example 2.1.2 (7), printed p. 43): the
unitary group of `X ↦ J X* J` with `J = signatureMatrix n p = diag(1_p, -1_q)` on
`Unit → M_n(ℂ)`, as a linear real reductive group with `†` the placewise conjugate transpose,
equations `ℓ(X J X* J - 1) = 0` and hull the whole group. For `n ≤ p` it is `U(n)`. -/
def unitaryGroup (n p : ℕ) :
    RealReductiveGroup (𝕄 n) (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary :=
  signatureFormGroup n _ (signatureMatrix n p) (signatureMatrix_star n p) fun _ => rfl

theorem unitaryGroup_dagger (n p : ℕ) :
    (unitaryGroup n p).dagger = piConjTranspose n Unit := rfl

theorem unitaryGroup_toUnits (n p : ℕ)
    (g : (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary) :
    (unitaryGroup n p).toUnits g = g := rfl

theorem unitaryGroup_equations (n p : ℕ) :
    (unitaryGroup n p).equations = signatureEquations n (signatureMatrix n p) := rfl

theorem unitaryGroup_hull (n p : ℕ) :
    (unitaryGroup n p).hull = (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary :=
  rfl

/-- The Cartan involution of `U(p, q)` is `g ↦ J g J`, `J = signatureMatrix n p`. -/
theorem unitaryGroup_cartan_val (n p : ℕ)
    (g : (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary) :
    ((((unitaryGroup n p).cartan g :
        (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary) : (𝕄 n)ˣ) : 𝕄 n) =
      (fun _ => signatureMatrix n p) * ((g : (𝕄 n)ˣ) : 𝕄 n) * (fun _ => signatureMatrix n p) :=
  signatureFormGroup_cartan_val _ _ g

/-- The fixed subgroup `K` of the Cartan involution of `U(p, q)` consists of the elements whose
component commutes with `J = signatureMatrix n p`; for `p ≤ n` these form `U(p) × U(q)`
(Wallach 1988, Example 2.1.2 (7) and §2.1.5). -/
theorem unitaryGroup_mem_maximalCompact_iff (n p : ℕ)
    (g : (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary) :
    g ∈ (unitaryGroup n p).maximalCompact ↔
      ((g : (𝕄 n)ˣ) : 𝕄 n) () * signatureMatrix n p =
        signatureMatrix n p * ((g : (𝕄 n)ˣ) : 𝕄 n) () :=
  signatureFormGroup_mem_maximalCompact_iff _ _ g

/-- For `n ≤ p`, `unitaryGroup n p` is `U(n)` and its fixed subgroup `K` is the whole
group. -/
theorem unitaryGroup_maximalCompact_eq_top {n p : ℕ} (h : n ≤ p) :
    (unitaryGroup n p).maximalCompact = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
  rw [unitaryGroup_mem_maximalCompact_iff, signatureMatrix_eq_one_of_le h, mul_one, one_mul]

/-! ## The real places of the Clozel unitary groups -/

/-- `U(n - 1, 1)` on the Library's carrier `(ClozelRealPlace.noncompactInvolution n).unitary`
of the noncompact real place: the unitary group of
`noncompactInvolution n = harrisArchimedeanInvolution n Unit ()`, which acts as
`X ↦ J X* J` with `J = signatureMatrix n (n - 1)` on the single factor, as a linear real
reductive group with `†` the placewise conjugate transpose, equations
`ℓ(X J X* J - 1) = 0` and hull the whole group. -/
def clozelNoncompactUnitary (n : ℕ) :
    RealReductiveGroup (𝕄 n) (ClozelRealPlace.noncompactInvolution n).unitary :=
  signatureFormGroup n _ (signatureMatrix n (n - 1)) (signatureMatrix_star n (n - 1)) fun _ =>
    rfl

theorem clozelNoncompactUnitary_dagger (n : ℕ) :
    (clozelNoncompactUnitary n).dagger = piConjTranspose n Unit := rfl

theorem clozelNoncompactUnitary_toUnits (n : ℕ)
    (g : (ClozelRealPlace.noncompactInvolution n).unitary) :
    (clozelNoncompactUnitary n).toUnits g = g := rfl

theorem clozelNoncompactUnitary_equations (n : ℕ) :
    (clozelNoncompactUnitary n).equations = signatureEquations n (signatureMatrix n (n - 1)) :=
  rfl

theorem clozelNoncompactUnitary_hull (n : ℕ) :
    (clozelNoncompactUnitary n).hull = (ClozelRealPlace.noncompactInvolution n).unitary := rfl

/-- The Cartan involution of `U(n - 1, 1)` is `g ↦ J g J`, `J = signatureMatrix n (n - 1)`. -/
theorem clozelNoncompactUnitary_cartan_val (n : ℕ)
    (g : (ClozelRealPlace.noncompactInvolution n).unitary) :
    ((((clozelNoncompactUnitary n).cartan g :
        (ClozelRealPlace.noncompactInvolution n).unitary) : (𝕄 n)ˣ) : 𝕄 n) =
      (fun _ => signatureMatrix n (n - 1)) * ((g : (𝕄 n)ˣ) : 𝕄 n) *
        (fun _ => signatureMatrix n (n - 1)) :=
  signatureFormGroup_cartan_val _ _ g

/-- The fixed subgroup `K` of the Cartan involution of `U(n - 1, 1)` is the Library's
`harrisUnitaryK n Unit ()`, the elements whose component commutes with
`signatureMatrix n (n - 1)` (for `n ≥ 1`, the group `U(n - 1) × U(1)`). -/
theorem clozelNoncompactUnitary_maximalCompact (n : ℕ) :
    (clozelNoncompactUnitary n).maximalCompact = harrisUnitaryK n Unit () := by
  ext g
  exact signatureFormGroup_mem_maximalCompact_iff _ _ g

/-- `U(n)` on the Library's carrier `(ClozelRealPlace.compactInvolution n).unitary` of the
compact real places: `unitaryGroup n n`, whose group is the unitary group of
`compactInvolution n = AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n n`. -/
abbrev clozelCompactUnitary (n : ℕ) :
    RealReductiveGroup (𝕄 n) (ClozelRealPlace.compactInvolution n).unitary :=
  unitaryGroup n n

/-- The fixed subgroup `K` of the Cartan involution of `U(n)` is the whole group. -/
theorem clozelCompactUnitary_maximalCompact (n : ℕ) :
    (clozelCompactUnitary n).maximalCompact = ⊤ :=
  unitaryGroup_maximalCompact_eq_top le_rfl

end Langlands.RealReductive
