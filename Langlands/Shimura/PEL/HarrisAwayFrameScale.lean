import Langlands.Shimura.PEL.HarrisAwayFrameAssembly

/-! # Away frame families from `ℓ`-adic frames with arbitrary similitude factors -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v w

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Algebra.PadicLattice

section Norm

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic integers inside `ℚ_ℓ` are the elements of norm at most one. -/
theorem mem_range_algebraMap_iff_norm_le_one (z : ℚ_[ℓ]) :
    z ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range ↔ ‖z‖ ≤ 1 :=
  ⟨fun ⟨r, hr⟩ => hr ▸ r.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

variable {M : Type*} [AddCommGroup M] [Module ℚ_[ℓ] M] (ψ : LinearMap.BilinForm ℚ_[ℓ] M)

/-- A form that is integral on a set stable under division by `ℓ` vanishes on it. -/
theorem eq_zero_of_inv_smul_mem (L : Set M) (hinv : ∀ x ∈ L, (ℓ : ℚ_[ℓ])⁻¹ • x ∈ L)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ‖ψ x y‖ ≤ 1) {x y : M} (hx : x ∈ L) (hy : y ∈ L) :
    ψ x y = 0 := by
  have hpow : ∀ n : ℕ, ((ℓ : ℚ_[ℓ])⁻¹ ^ n) • x ∈ L := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hinv _ ih
  by_contra hne
  have hpos : 0 < ‖ψ x y‖ := norm_pos_iff.mpr hne
  have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖ψ x y‖)⁻¹ hℓ
  have h := hint _ (hpow n) y hy
  rw [LinearMap.map_smul₂, smul_eq_mul, norm_mul, norm_pow, norm_inv, Padic.norm_p,
    inv_inv] at h
  have h' := mul_lt_mul_of_pos_right hn hpos
  rw [inv_mul_cancel₀ hpos.ne'] at h'
  linarith

/-- **Unit similitude factors.** If a set `L` is self-dual both for a form `ψ` and for `c • ψ`,
and `ψ` does not vanish on `L`, then `c` is an `ℓ`-adic unit. -/
theorem norm_eq_one_of_selfDual (L : Set M) (c : ℚ_[ℓ])
    (h₁ : ∀ x, x ∈ L ↔ ∀ y ∈ L, ‖ψ x y‖ ≤ 1)
    (h₂ : ∀ x, x ∈ L ↔ ∀ y ∈ L, ‖c * ψ x y‖ ≤ 1)
    {x₀ y₀ : M} (hx₀ : x₀ ∈ L) (hy₀ : y₀ ∈ L) (hne : ψ x₀ y₀ ≠ 0) : ‖c‖ = 1 := by
  have hℓ : ‖(ℓ : ℚ_[ℓ])⁻¹‖ = ℓ := by rw [norm_inv, Padic.norm_p, inv_inv]
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have hint : ∀ x ∈ L, ∀ y ∈ L, ‖ψ x y‖ ≤ 1 := fun x hx => (h₁ x).mp hx
  have hsmall (d : ℚ_[ℓ]) (hd : ‖d‖ < 1) : ‖d‖ * ℓ ≤ 1 := by
    have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one d (-1)).mpr (by simpa using hd)
    rw [zpow_neg_one] at h
    calc ‖d‖ * ℓ ≤ (ℓ : ℝ)⁻¹ * ℓ := mul_le_mul_of_nonneg_right h hℓpos.le
      _ = 1 := inv_mul_cancel₀ hℓpos.ne'
  rcases lt_trichotomy ‖c‖ 1 with hlt | heq | hgt
  · exfalso
    apply hne
    refine eq_zero_of_inv_smul_mem ℓ ψ L (fun x hx => (h₂ _).mpr fun y hy => ?_) hint hx₀ hy₀
    rw [LinearMap.map_smul₂, smul_eq_mul, ← mul_assoc, norm_mul, norm_mul, hℓ]
    calc ‖c‖ * ℓ * ‖ψ x y‖ ≤ 1 * 1 :=
          mul_le_mul (hsmall c hlt) (hint x hx y hy) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · exact heq
  · exfalso
    have hc : c ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hgt
      exact absurd hgt (by norm_num)
    have hinv : ‖c⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    apply hne
    refine eq_zero_of_inv_smul_mem ℓ ψ L (fun x hx => (h₁ _).mpr fun y hy => ?_) hint hx₀ hy₀
    have hxy := (h₂ x).mp hx y hy
    have hψ : ψ x y = c⁻¹ * (c * ψ x y) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [LinearMap.map_smul₂, smul_eq_mul, hψ, ← mul_assoc, norm_mul, norm_mul, hℓ]
    calc ℓ * ‖c⁻¹‖ * ‖c * ψ x y‖ ≤ 1 * 1 := by
          refine mul_le_mul ?_ hxy (norm_nonneg _) zero_le_one
          rw [mul_comm]
          exact hsmall _ hinv
      _ = 1 := one_mul 1

end Norm

end Langlands.Algebra.PadicLattice

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

variable (p : ℕ)

/-- The prime-to-`p` finite adele with prescribed `ℓ`-adic components, integral at almost every
place. -/
def ofPadicScalar (c : ∀ v : PrimeToFinitePlace p, ℚ_[placePrime p v])
    (h : ∀ᶠ v in cofinite, ‖c v‖ ≤ 1) : PrimeToFiniteAdeles p :=
  ⟨fun v => (placeEquiv p v).symm (c v), h.mono fun v hv => by
    refine (placeEquiv_mem_range_iff p v _).mp ?_
    rw [AlgEquiv.apply_symm_apply]
    exact ⟨⟨c v, hv⟩, rfl⟩⟩

@[simp] theorem padicEval_ofPadicScalar (c : ∀ v : PrimeToFinitePlace p, ℚ_[placePrime p v])
    (h : ∀ᶠ v in cofinite, ‖c v‖ ≤ 1) (v : PrimeToFinitePlace p) :
    padicEval p v (ofPadicScalar p c h) = c v :=
  (placeEquiv p v).apply_symm_apply _

/-- The prime-to-`p` finite-adelic unit with prescribed nonzero `ℓ`-adic components, units at
almost every place. -/
def unitOfPadic (c : ∀ v : PrimeToFinitePlace p, ℚ_[placePrime p v]) (hc : ∀ v, c v ≠ 0)
    (h : ∀ᶠ v in cofinite, ‖c v‖ = 1) : (PrimeToFiniteAdeles p)ˣ where
  val := ofPadicScalar p c (h.mono fun _ hv => hv.le)
  inv := ofPadicScalar p (fun v => (c v)⁻¹)
    (h.mono fun _ hv => by rw [norm_inv, hv, inv_one])
  val_inv := ext_padicEval p fun v => by
    rw [map_mul, padicEval_ofPadicScalar, padicEval_ofPadicScalar, map_one,
      mul_inv_cancel₀ (hc v)]
  inv_val := ext_padicEval p fun v => by
    rw [map_mul, padicEval_ofPadicScalar, padicEval_ofPadicScalar, map_one,
      inv_mul_cancel₀ (hc v)]

@[simp] theorem padicEval_unitOfPadic (c : ∀ v : PrimeToFinitePlace p, ℚ_[placePrime p v])
    (hc : ∀ v, c v ≠ 0) (h : ∀ᶠ v in cofinite, ‖c v‖ = 1) (v : PrimeToFinitePlace p) :
    padicEval p v (unitOfPadic p c hc h : PrimeToFiniteAdeles p) = c v :=
  padicEval_ofPadicScalar p c (h.mono fun _ hv => hv.le) v

end Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Global.PrimeToFiniteAdeleCoordinates Langlands.AbelianScheme Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u}) (T : Over S)
  (lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry))
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

local notation "primeForm[" ℓ "]" => primeRationalWeilAlongHom0BilinearMap preservation
  composition unitCoherence associativity comparison symmetry stability hA geometryA MA
  evaluationA compatibility T ℓ lam
local notation "PrimeFrame[" ℓ "]" => PrimeWeilHom0Frame ℓ preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T lam B i V ψ

section FrameScale

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The similitude factor of an `ℓ`-adic frame relative to an integral trivialization of the
`ℓ`-adic Tate twist: the trivialization's preimage of the frame's similitude trivialization at
`1`. -/
def frameScale (f : PrimeFrame[ℓ])
    (τ : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] TateTwist.Integral Γ(T.left, ⊤) ℓ) : ℚ_[ℓ] :=
  (TateTwist.primeTwistTrivialization ℓ τ).symm (f.2.choose 1)

variable {preservation composition unitCoherence associativity comparison symmetry stability
  hA geometryA MA evaluationA compatibility T lam B i V ψ ℓ}

/-- An `ℓ`-adic frame transports the reference form through the scaled trivialization. -/
theorem form_frameScale (f : PrimeFrame[ℓ])
    (τ : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] TateTwist.Integral Γ(T.left, ⊤) ℓ) (x y : ℚ_[ℓ] ⊗[ℚ] V) :
    primeForm[ℓ] (f.1 x) (f.1 y) =
      TateTwist.primeTwistTrivialization ℓ τ
        (frameScale preservation composition unitCoherence associativity comparison symmetry
          stability hA geometryA MA evaluationA compatibility T lam B i V ψ ℓ f τ *
          ψ.baseChange ℚ_[ℓ] x y) := by
  rw [f.2.choose_spec x y]
  calc f.2.choose (ψ.baseChange ℚ_[ℓ] x y)
      = f.2.choose (ψ.baseChange ℚ_[ℓ] x y • (1 : ℚ_[ℓ])) := by rw [smul_eq_mul, mul_one]
    _ = ψ.baseChange ℚ_[ℓ] x y • f.2.choose 1 := map_smul _ _ _
    _ = ψ.baseChange ℚ_[ℓ] x y • TateTwist.primeTwistTrivialization ℓ τ
          (frameScale preservation composition unitCoherence associativity comparison symmetry
            stability hA geometryA MA evaluationA compatibility T lam B i V ψ ℓ f τ) := by
        rw [frameScale, LinearEquiv.apply_symm_apply]
    _ = _ := by rw [← map_smul, smul_eq_mul, mul_comm]

theorem frameScale_ne_zero (f : PrimeFrame[ℓ])
    (τ : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] TateTwist.Integral Γ(T.left, ⊤) ℓ) :
    frameScale preservation composition unitCoherence associativity comparison symmetry
      stability hA geometryA MA evaluationA compatibility T lam B i V ψ ℓ f τ ≠ 0 := by
  rw [frameScale, Ne, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  exact one_ne_zero

/-- **The similitude factor of an integral frame is a unit.** If the frame carries a lattice
`L`, self-dual for the reference form, onto the integral Tate module, which is self-dual for
the Weil form read through the trivialization, and the reference form does not vanish on `L`,
then the similitude factor is an `ℓ`-adic unit. -/
theorem norm_frameScale (f : PrimeFrame[ℓ])
    (τ : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] TateTwist.Integral Γ(T.left, ⊤) ℓ)
    (L : Set (ℚ_[ℓ] ⊗[ℚ] V))
    (hint : ∀ x, f.1 x ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T ℓ ↔ x ∈ L)
    (hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, ψ.baseChange ℚ_[ℓ] x y ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range)
    (hΛ : ∀ z, z ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T ℓ ↔
      ∀ w ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T ℓ,
        (TateTwist.primeTwistTrivialization ℓ τ).symm (primeForm[ℓ] z w) ∈
          (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range)
    {x₀ y₀ : ℚ_[ℓ] ⊗[ℚ] V} (hx₀ : x₀ ∈ L) (hy₀ : y₀ ∈ L)
    (hne : ψ.baseChange ℚ_[ℓ] x₀ y₀ ≠ 0) :
    ‖frameScale preservation composition unitCoherence associativity comparison symmetry
      stability hA geometryA MA evaluationA compatibility T lam B i V ψ ℓ f τ‖ = 1 := by
  refine Algebra.PadicLattice.norm_eq_one_of_selfDual ℓ (ψ.baseChange ℚ_[ℓ]) L _
    (fun x => by
      simp only [← Algebra.PadicLattice.mem_range_algebraMap_iff_norm_le_one]
      exact hL x)
    (fun x => ?_) hx₀ hy₀ hne
  simp only [← Algebra.PadicLattice.mem_range_algebraMap_iff_norm_le_one]
  rw [← hint, hΛ]
  constructor
  · intro h y hy
    have := h (f.1 y) ((hint y).mpr hy)
    rwa [form_frameScale, LinearEquiv.symm_apply_apply] at this
  · intro h w hw
    obtain ⟨y, rfl⟩ := f.1.surjective w
    rw [form_frameScale, LinearEquiv.symm_apply_apply]
    exact h y ((hint y).mp hw)

end FrameScale

namespace AwayFrameFamily

variable (p : ℕ) {κ : Type*} [Fintype κ] (b : Module.Basis κ ℚ V)

local notation "Lat[" ℓ "]" => Algebra.PadicLattice.padicSpan ℓ
  (TensorProduct.mk ℚ ℚ_[ℓ] V 1) (Submodule.span ℤ (Set.range b))

omit [Fintype κ] in
/-- A nonzero form takes a nonzero value on two basis vectors, hence on the `ℓ`-adic basis
lattice. -/
theorem exists_basis_ne_zero (hψ : ψ ≠ 0) : ∃ j k, ψ (b j) (b k) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hψ (b.ext fun j => b.ext fun k => by rw [h j k, LinearMap.zero_apply,
    LinearMap.zero_apply])

variable {preservation composition unitCoherence associativity comparison symmetry stability
  hA geometryA MA evaluationA compatibility T lam B i V ψ}

/-- The away frame family attached to `ℓ`-adic frames at all retained places, almost all
integral for the basis lattice, and integral trivializations of the `ℓ`-adic Tate twists: the
scale is the adelic unit formed by the similitude factors of the frames, which are units at
almost every place by self-duality. -/
def ofFrames
    (frame : ∀ v : PrimeToFinitePlace p, PrimeFrame[(placePrime p v : ℕ)])
    (integral : ∀ᶠ v in cofinite, ∀ x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T (placePrime p v) ↔
      x ∈ Lat[(placePrime p v : ℕ)])
    (twist : ∀ v : PrimeToFinitePlace p,
      ℤ_[placePrime p v] ≃ₗ[ℤ_[placePrime p v]] TateTwist.Integral Γ(T.left, ⊤) (placePrime p v))
    (hψ : ψ ≠ 0)
    (hLat : ∀ᶠ v in cofinite, ∀ x, x ∈ Lat[(placePrime p v : ℕ)] ↔
      ∀ y ∈ Lat[(placePrime p v : ℕ)],
        ψ.baseChange ℚ_[placePrime p v] x y ∈
          (algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v]).range)
    (hΛ : ∀ᶠ v in cofinite, ∀ z,
      z ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T (placePrime p v) ↔
        ∀ w ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T (placePrime p v),
          (TateTwist.primeTwistTrivialization (placePrime p v) (twist v)).symm
              (primeForm[(placePrime p v : ℕ)] z w) ∈
            (algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v]).range) :
    AwayFrameFamily p preservation composition unitCoherence associativity comparison symmetry
      stability hA geometryA MA evaluationA compatibility T lam B i V ψ b where
  frame := frame
  integral := integral
  twist := twist
  scale := unitOfPadic p
    (fun v => frameScale preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility T lam B i V ψ
      (placePrime p v) (frame v) (twist v))
    (fun v => frameScale_ne_zero (frame v) (twist v))
    (by
      obtain ⟨j, k, hjk⟩ := exists_basis_ne_zero V ψ b hψ
      filter_upwards [integral, hLat, hΛ] with v h₁ h₂ h₃
      refine norm_frameScale (frame v) (twist v) _ h₁ h₂ h₃
        (Submodule.subset_span ⟨b j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩)
        (Submodule.subset_span ⟨b k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩) ?_
      rw [TensorProduct.mk_apply, TensorProduct.mk_apply, LinearMap.BilinForm.baseChange_tmul,
        one_mul, Ne, smul_eq_zero, not_or]
      exact ⟨hjk, one_ne_zero⟩)
  form v x y := by
    rw [padicEval_unitOfPadic]
    exact form_frameScale (frame v) (twist v) x y

end AwayFrameFamily

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
