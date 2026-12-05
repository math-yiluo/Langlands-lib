import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Representation.Archimedean.RelativeCohomologyRestriction
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors

/-!
# The relative cohomology of `U(n - 1, 1) × ∏ U(n)` through its distinguished factor

Let `σ = harrisArchimedeanInvolution n I d` and let `(ρ, π)` be a module over its pair
`harrisUnitaryPair n I d` whose actions are compatible,
`ρ(k) π(X) = π(Ad(k) X) ρ(k)`. For `n ≥ 1` the unitary group of `σ` is
`U(n - 1, 1) × ∏_{i ≠ d} U(n)`, whose distinguished factor `U(n - 1, 1)` is noncompact for
`n ≥ 2` and is `U(0, 1) ≅ U(1)` for `n = 1`. At `n = 0` the matrix definitions give trivial
groups and zero Lie algebras. All definitions and theorems below hold for every `n : ℕ`.

The relative cohomology `H^q(𝔤, K₀,∞; V)` only sees the vectors on which the factors away from
`d` act trivially: the subgroup of `K₀,∞` of elements with component `1` at `d` fixes them, and
the elements of `∏ 𝔤𝔩_n(ℂ)` with component `0` at `d` kill them. These vectors form a module
over the one-factor pair `harrisUnitaryPair n Unit ()`, and the two cohomologies agree
(`harrisFactorCohomologyEquiv`).

The file also records two general facts about relative cohomology of a `HarishChandraPair`:
an injective coefficient map whose image contains every value of every cochain induces
isomorphisms on cohomology, and a nonzero Euler–Poincaré sum forces nonzero cohomology.

See `HarrisUnitaryFactorCohomology.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section EulerPoincare

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- If the alternating sum `∑_{i ∈ s} (-1)^i dim H^i(𝔤, K; V)` is nonzero, the cohomology is
nonzero in some degree of `s`. -/
theorem exists_nontrivial_cohomology_of_sum_ne_zero (s : Finset ℕ)
    (h : ∑ i ∈ s, (-1 : ℂ) ^ i * (Module.finrank ℂ (P.cohomology ρ π i) : ℂ) ≠ 0) :
    ∃ i ∈ s, Nontrivial (P.cohomology ρ π i) := by
  by_contra hne
  push Not at hne
  apply h
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hne i hi
  rw [Module.finrank_zero_of_subsingleton]
  simp

end EulerPoincare

section Values

variable {K L V V' : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρ' : Representation ℂ K V'} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ V'}
  (ι : coefficientIntertwiners ρ' π' ρ π) (hι : Function.Injective ι.1)
  (hrange : ∀ (q : ℕ) (c : L [⋀^Fin q]→ₗ[ℂ] V), c ∈ P.cochains ρ π q →
    ∀ x, c x ∈ LinearMap.range ι.1)

include hι hrange in
/-- Every cochain with coefficients in `V` factors through `V'` when the image of `V'` contains
all values of cochains. -/
theorem exists_cochain_factor_of_values {m : ℕ} {c : L [⋀^Fin m]→ₗ[ℂ] V}
    (hc : c ∈ P.cochains ρ π m) :
    ∃ c' ∈ P.cochains ρ' π' m, ι.1.compAlternatingMap c' = c := by
  have hcr : ∀ x, c x ∈ LinearMap.range ι.1 := hrange m c hc
  let c' : L [⋀^Fin m]→ₗ[ℂ] V' :=
    (LinearEquiv.ofInjective ι.1 hι).symm.toLinearMap.compAlternatingMap
      (c.codRestrict (LinearMap.range ι.1) hcr)
  have hc' : ι.1.compAlternatingMap c' = c := by
    ext x
    change ι.1 ((LinearEquiv.ofInjective ι.1 hι).symm _) = c x
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  refine ⟨c', P.mem_cochains_of_compAlternatingMap ι hι ?_, hc'⟩
  rw [hc']
  exact hc

include hι hrange in
/-- An injective coefficient intertwiner whose image contains every value of every cochain
induces a bijection on relative cohomology. -/
theorem cohomologyMap_bijective_of_values (q : ℕ) :
    Function.Bijective (P.cohomologyMap ι q) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hz : ι.1.compAlternatingMap (z : L [⋀^Fin q]→ₗ[ℂ] V') ∈ P.cocycles ρ π q :=
      ⟨P.compAlternatingMap_mem_cochains ι q z.2.1, by
        refine LinearMap.mem_ker.mpr ?_
        funext x
        rw [chevalleyEilenbergDifferential_compAlternatingMap ι,
          show chevalleyEilenbergDifferential _ q (z : L [⋀^Fin q]→ₗ[ℂ] V') = 0 from
            LinearMap.mem_ker.mp z.2.2]
        exact ι.1.map_zero⟩
    rw [P.cohomologyMap_mk ι q z hz, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    cases q with
    | zero =>
      change _ ∈ (⊥ : Submodule ℂ _) at hx
      change _ ∈ (⊥ : Submodule ℂ _)
      rw [Submodule.mem_bot] at hx ⊢
      apply Subtype.ext
      ext x
      apply hι
      have h1 : ι.1.compAlternatingMap (z : L [⋀^Fin 0]→ₗ[ℂ] V') = 0 :=
        congrArg Subtype.val hx
      have h2 := congrArg (fun w : L [⋀^Fin 0]→ₗ[ℂ] V => w x) h1
      simpa using h2
    | succ m =>
      obtain ⟨h, hh, hdh⟩ := hx
      obtain ⟨h', hh', rfl⟩ := P.exists_cochain_factor_of_values ι hι hrange hh
      refine ⟨h', hh', ?_⟩
      funext x
      apply hι
      rw [← chevalleyEilenbergDifferential_compAlternatingMap ι]
      exact congrFun hdh x
  · intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z', hz', hzz⟩ := P.exists_cochain_factor_of_values ι hι hrange z.2.1
    have hdz' : chevalleyEilenbergDifferential π' q z' = 0 := by
      funext x
      apply hι
      rw [← chevalleyEilenbergDifferential_compAlternatingMap ι, hzz,
        show chevalleyEilenbergDifferential _ q (z : L [⋀^Fin q]→ₗ[ℂ] V) = 0 from
          LinearMap.mem_ker.mp z.2.2]
      exact (ι.1.map_zero).symm
    let w : P.cocycles ρ' π' q := ⟨z', hz', LinearMap.mem_ker.mpr hdz'⟩
    have hw : ι.1.compAlternatingMap (w : L [⋀^Fin q]→ₗ[ℂ] V') ∈ P.cocycles ρ π q := by
      change ι.1.compAlternatingMap z' ∈ _
      rw [hzz]
      exact z.2
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [P.cohomologyMap_mk ι q w hw]
    congr 1
    exact Subtype.ext hzz

/-- The isomorphism of relative cohomologies induced by an injective coefficient intertwiner
whose image contains every value of every cochain. -/
def cohomologyEquivOfValues (q : ℕ) : P.cohomology ρ' π' q ≃ₗ[ℂ] P.cohomology ρ π q :=
  LinearEquiv.ofBijective (P.cohomologyMap ι q) (P.cohomologyMap_bijective_of_values ι hι hrange q)

end Values

/-- A cochain takes the same value at two families of arguments that differ by elements of the
stabilizer subalgebra. -/
theorem cochain_eq_of_sub_mem {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] (P : HarishChandraPair K L)
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {q : ℕ}
    {z : L [⋀^Fin q]→ₗ[ℂ] V} (hz : z ∈ P.cochains ρ π q) (x y : Fin q → L)
    (h : ∀ j, x j - y j ∈ P.kAlgebra) : z x = z y := by
  have hr : ∀ s : Finset (Fin q), z (s.piecewise x y) = z y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.piecewise_insert, ← sub_add_cancel (x j) (y j), AlternatingMap.map_update_add]
      have hy : (s.piecewise x y) j = y j := Finset.piecewise_eq_of_notMem _ _ _ hj
      rw [hz.1.1 _ j (by rw [Function.update_self]; exact h j),
        zero_add, ← hy, Function.update_eq_self, ih]
  simpa using hr Finset.univ

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

/-! ## The maps between the product and the distinguished factor -/

/-- `X ↦ X_d`, from `∏_{i ∈ I} M_n(ℂ)` to the one-factor algebra `Unit → M_n(ℂ)`. -/
def harrisFactorMatrixProjection :
    (I → Matrix (Fin n) (Fin n) ℂ) →* (Unit → Matrix (Fin n) (Fin n) ℂ) where
  toFun X _ := X d
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `X ↦ (X at d, 1 elsewhere)`, from `Unit → M_n(ℂ)` to `∏_{i ∈ I} M_n(ℂ)`. -/
def harrisFactorMatrixInclusion :
    (Unit → Matrix (Fin n) (Fin n) ℂ) →* (I → Matrix (Fin n) (Fin n) ℂ) where
  toFun X := Pi.mulSingle d (X ())
  map_one' := Pi.mulSingle_one d
  map_mul' X Y := by
    show (Pi.mulSingle d (X () * Y ()) : I → Matrix (Fin n) (Fin n) ℂ) = _
    exact Pi.mulSingle_mul _ _ _

/-- The component at `d`, from the unitary group of `harrisArchimedeanInvolution n I d` to the
unitary group of `harrisArchimedeanInvolution n Unit ()` (`U(n - 1, 1)` for `n ≥ 1`). -/
def harrisFactorProjection :
    (harrisArchimedeanInvolution n I d).unitary →*
      (harrisArchimedeanInvolution n Unit ()).unitary :=
  ((Units.map (harrisFactorMatrixProjection n d)).comp
    (harrisArchimedeanInvolution n I d).unitary.subtype).codRestrict _ fun g => by
    rw [AlgebraInvolution.mem_unitary_iff]
    have hg := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp g.2) d
    funext u
    change (g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ).val d *
      signatureAdjoint n (if u = () then n - 1 else n) ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ).val d)
        = 1
    change (g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ).val d *
      signatureAdjoint n (if d = d then n - 1 else n) ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ).val d)
        = 1 at hg
    simpa using hg

/-- The inclusion of the unitary group of `harrisArchimedeanInvolution n Unit ()`
(`U(n - 1, 1)` for `n ≥ 1`) as the factor at `d` of the unitary group of
`harrisArchimedeanInvolution n I d`, with component `1` elsewhere. -/
def harrisFactorInclusion :
    (harrisArchimedeanInvolution n Unit ()).unitary →*
      (harrisArchimedeanInvolution n I d).unitary :=
  ((Units.map (harrisFactorMatrixInclusion n d)).comp
    (harrisArchimedeanInvolution n Unit ()).unitary.subtype).codRestrict _ fun g => by
    rw [AlgebraInvolution.mem_unitary_iff]
    have hg := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp g.2) ()
    funext i
    change (Pi.mulSingle d ((g : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ).val ()) :
        I → Matrix (Fin n) (Fin n) ℂ) i *
      signatureAdjoint n (if i = d then n - 1 else n)
        ((Pi.mulSingle d ((g : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ).val ()) :
          I → Matrix (Fin n) (Fin n) ℂ) i) = 1
    change (g : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ).val () *
      signatureAdjoint n (if () = () then n - 1 else n)
        ((g : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ).val ()) = 1 at hg
    by_cases hi : i = d
    · subst hi
      simpa using hg
    · simp [Pi.mulSingle_eq_of_ne hi]

/-- The component at `d`, from `K₀,∞` to the compact group `harrisUnitaryK n Unit ()` of the
one-factor pair (`U(n - 1) × U(1)` for `n ≥ 1`). -/
def harrisFactorKProjection : harrisUnitaryK n I d →* harrisUnitaryK n Unit () :=
  ((harrisFactorProjection n d).comp (harrisUnitaryK n I d).subtype).codRestrict _ fun k => k.2

/-- The inclusion of the compact group `harrisUnitaryK n Unit ()` of the one-factor pair
(`U(n - 1) × U(1)` for `n ≥ 1`) into `K₀,∞` as the factor at `d`. -/
def harrisFactorKInclusion : harrisUnitaryK n Unit () →* harrisUnitaryK n I d :=
  ((harrisFactorInclusion n d).comp (harrisUnitaryK n Unit ()).subtype).codRestrict _ fun k => by
    change (Pi.mulSingle d (((k : (harrisArchimedeanInvolution n Unit ()).unitary) :
        (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ).val ()) : I → Matrix (Fin n) (Fin n) ℂ) d *
        signatureMatrix n (n - 1) =
      signatureMatrix n (n - 1) * (Pi.mulSingle d (((k : (harrisArchimedeanInvolution n Unit
        ()).unitary) : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ).val ()) :
          I → Matrix (Fin n) (Fin n) ℂ) d
    rw [Pi.mulSingle_eq_same]
    exact k.2

/-- `X ↦ X_d`, from `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` to `𝔤𝔩_n(ℂ)`. -/
def harrisFactorLieProjection : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit where
  toFun X := HarrisUnitaryLieAlgebra.mk fun _ => X.matrices d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- `X ↦ (X at d, 0 elsewhere)`, from `𝔤𝔩_n(ℂ)` to `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. -/
def harrisFactorLieInclusion : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I where
  toFun X := HarrisUnitaryLieAlgebra.mk (Pi.single d (X.matrices ()))
  map_add' X Y := by
    apply HarrisUnitaryLieAlgebra.ext
    simp [Pi.single_add]
  map_smul' c X := by
    apply HarrisUnitaryLieAlgebra.ext
    simp [Pi.single_smul']
  map_lie' {X Y} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    by_cases hi : i = d
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]

omit [DecidableEq I] in
/-- The projection takes the component at `d`. -/
@[simp] theorem harrisFactorLieProjection_matrices (X : HarrisUnitaryLieAlgebra n I) (u : Unit) :
    (harrisFactorLieProjection n d X).matrices u = X.matrices d := rfl

/-- The inclusion puts the matrix at `d` and `0` elsewhere. -/
@[simp] theorem harrisFactorLieInclusion_matrices (X : HarrisUnitaryLieAlgebra n Unit) :
    (harrisFactorLieInclusion n d X).matrices = Pi.single d (X.matrices ()) := rfl

/-- The Lie projection is a left inverse of the Lie inclusion. -/
theorem harrisFactorLieProjection_inclusion (X : HarrisUnitaryLieAlgebra n Unit) :
    harrisFactorLieProjection n d (harrisFactorLieInclusion n d X) = X := by
  apply HarrisUnitaryLieAlgebra.ext
  funext u
  simp

/-- The projection of `K₀,∞` is a left inverse of the inclusion. -/
theorem harrisFactorKProjection_inclusion (k : harrisUnitaryK n Unit ()) :
    harrisFactorKProjection n d (harrisFactorKInclusion n d k) = k := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  funext u
  change (Pi.mulSingle d _ : I → Matrix (Fin n) (Fin n) ℂ) d = _
  rw [Pi.mulSingle_eq_same]
  rfl

omit [DecidableEq I] in
/-- An element of `∏ 𝔤𝔩_n(ℂ)` with component `0` at `d` lies in `𝔨`. -/
theorem mem_harrisUnitaryKAlgebra_of_projection_eq_zero {X : HarrisUnitaryLieAlgebra n I}
    (hX : harrisFactorLieProjection n d X = 0) : X ∈ harrisUnitaryKAlgebra n I d := by
  have h : X.matrices d = 0 := congrFun (congrArg HarrisUnitaryLieAlgebra.matrices hX) ()
  rw [mem_harrisUnitaryKAlgebra, h, zero_mul, mul_zero]

/-- `X` and the inclusion of its component at `d` have the same component at `d`. -/
theorem harrisFactorLieProjection_sub_inclusion (X : HarrisUnitaryLieAlgebra n I) :
    harrisFactorLieProjection n d (X - harrisFactorLieInclusion n d
      (harrisFactorLieProjection n d X)) = 0 := by
  rw [map_sub, harrisFactorLieProjection_inclusion, sub_self]

/-- The matrix family of the inclusion of `g`: `g` at `d` and `1` elsewhere. -/
@[simp] theorem harrisFactorInclusion_val (g : (harrisArchimedeanInvolution n Unit ()).unitary) :
    (((harrisFactorInclusion n d g : (harrisArchimedeanInvolution n I d).unitary) :
      (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) =
      Pi.mulSingle d (((g : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Unit → Matrix (Fin n) (Fin n) ℂ) ()) := rfl

/-- The matrix family of the inclusion of `k ∈ harrisUnitaryK n Unit ()`. -/
@[simp] theorem harrisFactorKInclusion_val (k : harrisUnitaryK n Unit ()) :
    ((((harrisFactorKInclusion n d k : harrisUnitaryK n I d) :
      (harrisArchimedeanInvolution n I d).unitary) : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
        I → Matrix (Fin n) (Fin n) ℂ) =
      Pi.mulSingle d (((((k : harrisUnitaryK n Unit ()) :
        (harrisArchimedeanInvolution n Unit ()).unitary) : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ) :
          Unit → Matrix (Fin n) (Fin n) ℂ) ()) := rfl

/-- The inverse of an included element of `K₀,∞`, as an element of the unitary group. -/
theorem harrisFactorKInclusion_coe_inv (k : harrisUnitaryK n Unit ()) :
    ((harrisFactorKInclusion n d k : harrisUnitaryK n I d) :
      (harrisArchimedeanInvolution n I d).unitary)⁻¹ =
      harrisFactorInclusion n d ((k : (harrisArchimedeanInvolution n Unit ()).unitary)⁻¹) := by
  change (harrisFactorInclusion n d (k : (harrisArchimedeanInvolution n Unit ()).unitary))⁻¹ = _
  rw [map_inv]

/-- The Lie projection intertwines the adjoint actions through the projection of `K₀,∞`. -/
theorem harrisFactorLieProjection_ad (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) :
    harrisFactorLieProjection n d ((harrisUnitaryPair n I d).ad k X) =
      (harrisUnitaryPair n Unit ()).ad (harrisFactorKProjection n d k)
        (harrisFactorLieProjection n d X) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext u
  change (harrisUnitaryAd n I d (k : (harrisArchimedeanInvolution n I d).unitary) X).matrices d =
    (harrisUnitaryAd n Unit () ((harrisFactorKProjection n d k :
      harrisUnitaryK n Unit ()) : (harrisArchimedeanInvolution n Unit ()).unitary)
        (harrisFactorLieProjection n d X)).matrices u
  rw [matrices_harrisUnitaryAd, matrices_harrisUnitaryAd]
  rfl

/-- The Lie inclusion intertwines the adjoint actions through the inclusion of `K₀,∞`. -/
theorem harrisFactorLieInclusion_ad (k : harrisUnitaryK n Unit ())
    (X : HarrisUnitaryLieAlgebra n Unit) :
    harrisFactorLieInclusion n d ((harrisUnitaryPair n Unit ()).ad k X) =
      (harrisUnitaryPair n I d).ad (harrisFactorKInclusion n d k)
        (harrisFactorLieInclusion n d X) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  change (Pi.single d ((harrisUnitaryAd n Unit () (k : (harrisArchimedeanInvolution n Unit
    ()).unitary) X).matrices ()) : I → Matrix (Fin n) (Fin n) ℂ) i =
    (harrisUnitaryAd n I d ((harrisFactorKInclusion n d k : harrisUnitaryK n I d) :
      (harrisArchimedeanInvolution n I d).unitary) (harrisFactorLieInclusion n d X)).matrices i
  rw [matrices_harrisUnitaryAd, matrices_harrisUnitaryAd, Pi.mul_apply, Pi.mul_apply,
    harrisFactorKInclusion_coe_inv, harrisFactorInclusion_val, harrisFactorKInclusion_val,
    harrisFactorLieInclusion_matrices]
  by_cases hi : i = d
  · subst hi
    simp only [Pi.single_eq_same, Pi.mulSingle_eq_same, Pi.mul_apply]
  · simp [Pi.single_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi]

/-- The component at `d`, as a map of pairs from `harrisUnitaryPair n I d` to
`harrisUnitaryPair n Unit ()`. -/
def harrisFactorPairProjection :
    (harrisUnitaryPair n I d).RelativePairHom (harrisUnitaryPair n Unit ()) where
  groupHom := harrisFactorKProjection n d
  lieHom := harrisFactorLieProjection n d
  map_kAlgebra X hX := by
    change X ∈ harrisUnitaryKAlgebra n I d at hX
    change harrisFactorLieProjection n d X ∈ harrisUnitaryKAlgebra n Unit ()
    rw [mem_harrisUnitaryKAlgebra] at hX ⊢
    exact hX
  map_ad k X := harrisFactorLieProjection_ad n d k X

/-- The inclusion of the factor at `d`, as a map of pairs from `harrisUnitaryPair n Unit ()` to
`harrisUnitaryPair n I d`. -/
def harrisFactorPairInclusion :
    (harrisUnitaryPair n Unit ()).RelativePairHom (harrisUnitaryPair n I d) where
  groupHom := harrisFactorKInclusion n d
  lieHom := harrisFactorLieInclusion n d
  map_kAlgebra X hX := by
    change X ∈ harrisUnitaryKAlgebra n Unit () at hX
    change harrisFactorLieInclusion n d X ∈ harrisUnitaryKAlgebra n I d
    rw [mem_harrisUnitaryKAlgebra] at hX ⊢
    rw [harrisFactorLieInclusion_matrices, Pi.single_eq_same]
    exact hX
  map_ad k X := harrisFactorLieInclusion_ad n d k X

/-- An element of `K₀,∞` with component `1` at `d` does not change the component at `d` of the
Lie algebra. -/
theorem harrisFactorLieProjection_ad_sub_of_eq_one {k : harrisUnitaryK n I d}
    (hk : harrisFactorKProjection n d k = 1) (X : HarrisUnitaryLieAlgebra n I) :
    harrisFactorLieProjection n d ((harrisUnitaryPair n I d).ad k X - X) = 0 := by
  rw [map_sub, harrisFactorLieProjection_ad, hk, map_one, Module.End.one_apply, sub_self]

/-- `k` differs from the inclusion of its component at `d` by an element with component `1`
at `d`. -/
theorem harrisFactorKProjection_inv_inclusion_mul (k : harrisUnitaryK n I d) :
    harrisFactorKProjection n d
      ((harrisFactorKInclusion n d (harrisFactorKProjection n d k))⁻¹ * k) = 1 := by
  rw [map_mul, map_inv, harrisFactorKProjection_inclusion, inv_mul_cancel]

/-! ## The vectors on which the factors away from `d` act trivially -/

section FactorVectors

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (harrisUnitaryK n I d) V)
  (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The vectors fixed by every `k ∈ K₀,∞` with component `1` at `d` and killed by every
`X ∈ ∏ 𝔤𝔩_n(ℂ)` with component `0` at `d`. -/
def harrisFactorVectors : Submodule ℂ V where
  carrier := {v | (∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 → ρ k v = v) ∧
    ∀ X : HarrisUnitaryLieAlgebra n I, harrisFactorLieProjection n d X = 0 → π X v = 0}
  zero_mem' := ⟨fun k _ => map_zero _, fun X _ => map_zero _⟩
  add_mem' {v w} hv hw := ⟨fun k hk => by rw [map_add, hv.1 k hk, hw.1 k hk],
    fun X hX => by rw [map_add, hv.2 X hX, hw.2 X hX, add_zero]⟩
  smul_mem' c v hv := ⟨fun k hk => by rw [map_smul, hv.1 k hk],
    fun X hX => by rw [map_smul, hv.2 X hX, smul_zero]⟩

variable {ρ π}

/-- Every value of a relative cochain of `harrisUnitaryPair n I d` lies in
`harrisFactorVectors`. -/
theorem cochain_apply_mem_harrisFactorVectors {q : ℕ}
    {c : HarrisUnitaryLieAlgebra n I [⋀^Fin q]→ₗ[ℂ] V}
    (hc : c ∈ (harrisUnitaryPair n I d).cochains ρ π q) (x : Fin q → HarrisUnitaryLieAlgebra n I) :
    c x ∈ harrisFactorVectors n d ρ π := by
  refine ⟨fun k hk => ?_, fun Y hY => ?_⟩
  · rw [← hc.2 k x]
    exact (harrisUnitaryPair n I d).cochain_eq_of_sub_mem hc _ _ fun j =>
      mem_harrisUnitaryKAlgebra_of_projection_eq_zero n d
        (harrisFactorLieProjection_ad_sub_of_eq_one n d hk (x j))
  · have hYk : Y ∈ (harrisUnitaryPair n I d).kAlgebra :=
      mem_harrisUnitaryKAlgebra_of_projection_eq_zero n d hY
    rw [hc.1.2 Y hYk x]
    refine Finset.sum_eq_zero fun j _ => hc.1.1 _ j ?_
    rw [Function.update_self]
    exact mem_harrisUnitaryKAlgebra_of_projection_eq_zero n d
      (by rw [LieHom.map_lie, hY, zero_lie])

variable (hcov : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : V),
  ρ k (π X v) = π ((harrisUnitaryPair n I d).ad k X) (ρ k v))

include hcov in
/-- `harrisFactorVectors` is stable under `K₀,∞`. -/
theorem harrisFactorVectors_rho_mem (k : harrisUnitaryK n I d) {v : V}
    (hv : v ∈ harrisFactorVectors n d ρ π) : ρ k v ∈ harrisFactorVectors n d ρ π := by
  refine ⟨fun k' hk' => ?_, fun Y hY => ?_⟩
  · have h1 : harrisFactorKProjection n d (k⁻¹ * k' * k) = 1 := by
      rw [map_mul, map_mul, hk', mul_one, map_inv, inv_mul_cancel]
    calc ρ k' (ρ k v) = ρ (k' * k) v := by rw [map_mul]; rfl
      _ = ρ (k * (k⁻¹ * k' * k)) v := by rw [show k * (k⁻¹ * k' * k) = k' * k by group]
      _ = ρ k (ρ (k⁻¹ * k' * k) v) := by rw [map_mul]; rfl
      _ = ρ k v := by rw [hv.1 _ h1]
  · have hY' : harrisFactorLieProjection n d ((harrisUnitaryPair n I d).ad k⁻¹ Y) = 0 := by
      rw [harrisFactorLieProjection_ad, hY, map_zero]
    have hadk : (harrisUnitaryPair n I d).ad k ((harrisUnitaryPair n I d).ad k⁻¹ Y) = Y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have h := hcov k ((harrisUnitaryPair n I d).ad k⁻¹ Y) v
    rw [hadk, hv.2 _ hY', map_zero] at h
    exact h.symm

include hcov in
/-- `harrisFactorVectors` is stable under `∏ 𝔤𝔩_n(ℂ)`. -/
theorem harrisFactorVectors_pi_mem (X : HarrisUnitaryLieAlgebra n I) {v : V}
    (hv : v ∈ harrisFactorVectors n d ρ π) : π X v ∈ harrisFactorVectors n d ρ π := by
  refine ⟨fun k hk => ?_, fun Y hY => ?_⟩
  · rw [hcov, hv.1 k hk]
    have h0 : π ((harrisUnitaryPair n I d).ad k X - X) v = 0 :=
      hv.2 _ (harrisFactorLieProjection_ad_sub_of_eq_one n d hk X)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  · have hb : π ⁅Y, X⁆ v = 0 := hv.2 _ (by rw [LieHom.map_lie, hY, zero_lie])
    have h2 : π Y (π X v) = π ⁅Y, X⁆ v + π X (π Y v) := by
      rw [LieHom.map_lie, Ring.lie_def]
      simp
    rw [h2, hb, hv.2 Y hY, map_zero, add_zero]

/-- `K₀,∞` acting on `harrisFactorVectors`. -/
def harrisFactorVectorsK :
    Representation ℂ (harrisUnitaryK n I d) (harrisFactorVectors n d ρ π) where
  toFun k := (ρ k).restrict fun _ hv => harrisFactorVectors_rho_mem n d hcov k hv
  map_one' := by
    ext v
    simp
  map_mul' k k' := by
    ext v
    simp [map_mul]

/-- `∏ 𝔤𝔩_n(ℂ)` acting on `harrisFactorVectors`. -/
def harrisFactorVectorsLie :
    HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisFactorVectors n d ρ π) where
  toFun X := (π X).restrict fun _ hv => harrisFactorVectors_pi_mem n d hcov X hv
  map_add' X Y := by
    ext v
    simp
  map_smul' c X := by
    ext v
    simp
  map_lie' {X Y} := by
    ext v
    change π ⁅X, Y⁆ (v : V) = _
    rw [LieHom.map_lie]
    rfl

/-- The compact group `harrisUnitaryK n Unit ()` of the one-factor pair acting on
`harrisFactorVectors` through the factor at `d`. -/
def harrisFactorVectorsUnitK :
    Representation ℂ (harrisUnitaryK n Unit ()) (harrisFactorVectors n d ρ π) :=
  (harrisFactorVectorsK n d hcov).comp (harrisFactorKInclusion n d)

/-- `𝔤𝔩_n(ℂ)` acting on `harrisFactorVectors` through the factor at `d`. -/
def harrisFactorVectorsUnitLie :
    HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (harrisFactorVectors n d ρ π) :=
  (harrisFactorVectorsLie n d hcov).comp (harrisFactorLieInclusion n d)

/-- The inclusion of `harrisFactorVectors` as a coefficient intertwiner. -/
def harrisFactorVectorsSubtype :
    coefficientIntertwiners (harrisFactorVectorsK n d hcov) (harrisFactorVectorsLie n d hcov)
      ρ π :=
  ⟨(harrisFactorVectors n d ρ π).subtype,
    mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- **The relative cohomology of `harrisUnitaryPair n I d` through its distinguished factor.**
For a module `(ρ, π)` of `harrisUnitaryPair n I d` (for `n ≥ 1` the pair of
`U(n - 1, 1) × ∏_{i ≠ d} U(n)`) whose two actions are compatible, `H^q(𝔤, K₀,∞; V)` is
isomorphic to the relative cohomology of the one-factor pair `harrisUnitaryPair n Unit ()` (for
`n ≥ 1` the pair of `U(n - 1, 1)`) with coefficients in the vectors on which the factors away
from `d` act trivially. This holds for every `n : ℕ`. -/
def harrisFactorCohomologyEquiv (q : ℕ) :
    (harrisUnitaryPair n Unit ()).cohomology (harrisFactorVectorsUnitK n d hcov)
        (harrisFactorVectorsUnitLie n d hcov) q ≃ₗ[ℂ]
      (harrisUnitaryPair n I d).cohomology ρ π q :=
  (cohomologyEquivOfSplitProjection (harrisFactorPairProjection n d)
      (ρ := harrisFactorVectorsK n d hcov) (π := harrisFactorVectorsLie n d hcov)
      (ρ' := harrisFactorVectorsUnitK n d hcov) (π' := harrisFactorVectorsUnitLie n d hcov)
      (fun k => by
        ext v
        change ρ k v = ρ (harrisFactorKInclusion n d (harrisFactorKProjection n d k)) v
        conv_lhs => rw [← mul_inv_cancel_left
          (harrisFactorKInclusion n d (harrisFactorKProjection n d k)) k]
        rw [map_mul, Module.End.mul_apply,
          v.2.1 _ (harrisFactorKProjection_inv_inclusion_mul n d k)])
      (fun X => by
        ext v
        change π X v = π (harrisFactorLieInclusion n d (harrisFactorLieProjection n d X)) v
        have h0 := v.2.2 _ (harrisFactorLieProjection_sub_inclusion n d X)
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
        exact h0)
      (harrisFactorPairInclusion n d) (fun _ => rfl) (fun _ => rfl)
      (fun X => harrisFactorLieProjection_inclusion n d X)
      (fun X => mem_harrisUnitaryKAlgebra_of_projection_eq_zero n d
        (harrisFactorLieProjection_sub_inclusion n d X)) q).symm.trans
    ((harrisUnitaryPair n I d).cohomologyEquivOfValues (harrisFactorVectorsSubtype n d hcov)
      Subtype.val_injective
      (fun _ _ hc x => by
        rw [show (harrisFactorVectorsSubtype n d hcov).1 = (harrisFactorVectors n d ρ π).subtype
          from rfl, Submodule.range_subtype]
        exact cochain_apply_mem_harrisFactorVectors n d hc x) q)

include hcov in
/-- The relative cohomology of `harrisUnitaryPair n I d` is nonzero in degree `q` exactly when
that of its distinguished factor with coefficients in `harrisFactorVectors` is. -/
theorem nontrivial_cohomology_iff_harrisFactor (q : ℕ) :
    Nontrivial ((harrisUnitaryPair n I d).cohomology ρ π q) ↔
      Nontrivial ((harrisUnitaryPair n Unit ()).cohomology (harrisFactorVectorsUnitK n d hcov)
        (harrisFactorVectorsUnitLie n d hcov) q) :=
  ⟨fun _ => (harrisFactorCohomologyEquiv n d hcov q).symm.injective.nontrivial,
    fun _ => (harrisFactorCohomologyEquiv n d hcov q).injective.nontrivial⟩

end FactorVectors

end Langlands.Shimura
