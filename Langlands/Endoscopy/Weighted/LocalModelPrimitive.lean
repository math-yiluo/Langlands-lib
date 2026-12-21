import Langlands.Endoscopy.Weighted.RationalKostant
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.LocalField.AlgebraicExtensionValuation
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Langlands.Galois.Local.SeparableValueArithmetic

/-! # Primitive generators in the geometric Lie lattice -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "vK" => LocalField.algebraicExtensionAddValuation F K

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (B : IntegralModel ↥𝒪[F] F G)

/-- The lattice over the valuation ring of the separable closure, before specifying a Levi. -/
def geometricLattice : Set (Additive (lieKernel G K)) :=
  {x | ∃ (n : ℕ) (y : Fin n → RationalLie.Space G) (a : Fin n → K),
    (∀ i, y i ∈ RationalLie.lattice B) ∧
    (∀ i, 0 ≤ vK (a i)) ∧
    ∑ i, a i • (GeometricLie.extend K G (y i)).val = x}

/-- The multiples lying in the lattice are precisely the integral multiples. -/
def Primitive (x : Additive (lieKernel G K)) : Prop :=
  ∀ a : K, a • x ∈ geometricLattice B ↔ 0 ≤ vK a

private theorem integral_value (a : ↥𝒪[F]) :
    0 ≤ vK (algebraMap F K (a : F)) := by
  by_cases h : (a : F) = 0
  · simp [h]
  let u := Units.mk0 (a : F) h
  have hu : 0 ≤ FML.ord F (u : F) := (FML.ord_nonneg_iff_mem_integer F _).mpr a.property
  rw [Plancherel.fieldOrderUnits_ord, WithTop.coe_nonneg] at hu
  change 0 ≤ vK (algebraMap F K (u : F))
  rw [LocalField.algebraicExtensionAddValuation_base_unit, WithTop.coe_nonneg]
  exact_mod_cast hu

variable [LocallyOfFiniteType G.X.hom]

/-- Extending a basis of the smooth model's Lie lattice gives coordinates in which
Galois acts on coefficients and integrality is checked one coordinate at a time. -/
theorem integralCoordinates (hB : B.IsSmooth) :
    ∃ (n : ℕ) (e : Additive (lieKernel G K) ≃ₗ[K] (Fin n → K)),
      (∀ (σ : K ≃ₐ[F] K) x i, e (lieKernelMapLinear G σ.toAlgHom x) i = σ (e x i)) ∧
      ∀ x, x ∈ geometricLattice B ↔ ∀ i, 0 ≤ vK (e x i) := by
  classical
  let : Submodule.IsLattice F B.lieLattice := B.lieLattice_isLattice hB
  let n := Module.finrank ↥𝒪[F] B.lieLattice
  let b₀ : Module.Basis (Fin n) ↥𝒪[F] B.lieLattice := Module.finBasis _ _
  let E := GenericLie.equiv ↥𝒪[F] G
  let b := (b₀.extendOfIsLattice F).map E
  let C := Lie.finiteCoordinatesOfBasis G b
  let e : Additive (lieKernel G K) ≃ₗ[K] (Fin n → K) := C.equiv (CommAlgCat.of F K)
  refine ⟨n, e, fun σ x i => congrFun (C.naturality (CommAlgCat.ofHom σ.toAlgHom) x) i, ?_⟩
  have hsymm (a : Fin n → K) :
      e.symm a = ∑ i, a i • (GeometricLie.extend K G (b i)).val := by
    change Lie.kernelScalarExtension G K ((b.baseChange K).equivFun.symm a) = _
    simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul,
      Module.Basis.baseChange_apply, Lie.kernelScalarExtension_tmul, one_smul]
    rfl
  have hb (i : Fin n) : b i = E (b₀ i).val := by
    simp only [b, Module.Basis.map_apply, Module.Basis.extendOfIsLattice_apply]
  have hint (y : RationalLie.Space G) (hy : y ∈ RationalLie.lattice B) (j : Fin n) :
      0 ≤ vK (e (GeometricLie.extend K G y).val j) := by
    let z : B.lieLattice := ⟨E.symm y, hy⟩
    let a : Fin n → K := fun i => algebraMap F K (b₀.repr z i : F)
    have ha : e (GeometricLie.extend K G y).val = a := by
      apply e.symm.injective
      rw [e.symm_apply_apply, hsymm]
      have hyz : y = E (∑ i, b₀.repr z i • b₀ i : B.lieLattice).val := by
        rw [b₀.sum_repr]
        exact (E.apply_symm_apply y).symm
      change lieKernelMapLinear G (Algebra.ofId F K) y = _
      rw [hyz, Submodule.coe_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.coe_smul, GenericLie.smul_def, map_smul, map_smulₛₗ, hb]
      rfl
    rw [ha]
    exact integral_value (b₀.repr z j)
  intro x
  constructor
  · rintro ⟨m, y, a, hy, ha, rfl⟩ j
    rw [map_sum, Finset.sum_apply]
    apply AddValuation.map_le_sum
    intro i _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul]
    exact add_nonneg (ha i) (hint (y i) (hy i) j)
  · intro hx
    refine ⟨n, b, e x, ?_, hx, (hsymm (e x)).symm.trans (e.symm_apply_apply x)⟩
    intro i
    change E.symm (b i) ∈ B.lieLattice
    rw [hb, E.symm_apply_apply]
    exact (b₀ i).property

open LocalGalois.Separable

private theorem inertia_value {x : K} (hx : x ≠ 0) (hi : x ∈ inertiaFixedField F) :
    ∃ a : Fˣ, vK (algebraMap F K (a : F)) = vK x := by
  let z : inertiaFixedField F := ⟨x, hi⟩
  obtain ⟨a, ha⟩ := fixedFieldValuesFromBase F z
  have hb : fixedFieldValuation F z =
      fixedFieldValuation F (algebraMap F (inertiaFixedField F) a) := by
    rw [fixedFieldValuation_base]
    exact ha
  have hg : vK x = vK (algebraMap F K a) := by
    change LocalField.negativeLogValue _ (fixedFieldValuation F z) =
      LocalField.negativeLogValue _ _
    rw [hb]
    rfl
  have ha0 : a ≠ 0 := by
    intro h
    apply hx
    exact (AddValuation.top_iff vK).mp (by simpa [h] using hg)
  exact ⟨Units.mk0 a ha0, hg.symm⟩

private theorem profile_scaling (n : ℕ) :
    ∃ c : (Fin n → WithTop ℝ) → Fˣ, ∀ t : Fin n → K, t ≠ 0 →
      (∀ i, t i ∈ inertiaFixedField F) →
      let u := algebraMap F K (c (fun i => vK (t i)) : F)
      (∀ i, 0 ≤ vK u + vK (t i)) ∧ ∃ j, vK u + vK (t j) = 0 := by
  classical
  let good (m : Fin n → WithTop ℝ) (c : Fˣ) : Prop :=
    (∀ i, 0 ≤ vK (algebraMap F K (c : F)) + m i) ∧
    ∃ j, vK (algebraMap F K (c : F)) + m j = 0
  refine ⟨fun m => Classical.epsilon (good m), ?_⟩
  intro t ht hi
  let m := fun i => vK (t i)
  change good m (Classical.epsilon (good m))
  apply Classical.epsilon_spec
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ht
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image m ⟨k, Finset.mem_univ k⟩
  have hmin (i : Fin n) : vK (t j) ≤ vK (t i) := hj i (Finset.mem_univ _)
  have hj0 : t j ≠ 0 := by
    intro h
    apply hk
    exact (AddValuation.top_iff vK).mp (top_unique (by simpa [h] using hmin k))
  obtain ⟨a, ha⟩ := inertia_value hj0 (hi j)
  have hz : vK (algebraMap F K (↑a⁻¹ : F)) + vK (t j) = 0 := by
    rw [← ha, ← AddValuation.map_mul, ← map_mul, Units.inv_mul, map_one, AddValuation.map_one]
  refine ⟨a⁻¹, fun i => ?_, j, hz⟩
  exact hz.ge.trans (add_le_add_right (hmin i) _)

/-- A Galois-invariant choice of base scalars normalizes every nonzero vector
fixed by inertia. No choice of representatives of Galois orbits is needed. -/
theorem primitiveScaling (hB : B.IsSmooth) :
    ∃ c : Additive (lieKernel G K) → Fˣ,
      (∀ (σ : K ≃ₐ[F] K) x, c (lieKernelMapLinear G σ.toAlgHom x) = c x) ∧
      ∀ x, x ≠ 0 → (∀ σ ∈ separableInertia F, lieKernelMapLinear G σ.toAlgHom x = x) →
        Primitive B (algebraMap F K (c x : F) • x) := by
  obtain ⟨n, e, he, hl⟩ := integralCoordinates B hB
  obtain ⟨d, hd⟩ := profile_scaling (F := F) n
  refine ⟨fun x => d (fun i => vK (e x i)), ?_, ?_⟩
  · intro σ x
    apply congrArg d
    funext i
    rw [he, LocalField.algebraicExtensionAddValuation_invariant]
  intro x hx hi
  have hfix (i : Fin n) : e x i ∈ inertiaFixedField F := by
    apply (mem_inertiaFixedField_iff F _).mpr
    intro σ hσ
    rw [← he, hi σ hσ]
  obtain ⟨hn, j, hj⟩ := hd (e x) (by simpa using hx) hfix
  intro a
  rw [hl]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul]
  constructor
  · intro h
    simpa only [hj, add_zero] using h j
  · exact fun ha i => add_nonneg ha (hn i)

open Nonstandard

variable {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum} {S : Set D.I}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom]

local instance affineBaseChange : IsAffineHom ((GroupScheme.baseChange
    (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

variable {P : GaloisPinningData F (SeparableClosure F) M}
variable {L : LeviCoordinates P.toSplitPinning D S}

private theorem inertia_action (h : RationalKostant.Compatible (M := M) π ρ P L)
    {σ : K ≃ₐ[F] K} (hσ : σ ∈ separableInertia F) : P.galoisAction σ = 1 := by
  apply RootPairing.Equiv.weightHom_injective P.rootDatum
  apply LinearEquiv.ext
  intro x
  obtain ⟨χ, rfl⟩ := L.weight.surjective x
  change (P.galoisAction σ).weightEquiv (L.weight χ) = L.weight χ
  have hπ : π.proj σ = 1 := π.inertia hσ
  rw [h.action, hπ, map_one]
  rfl

/-- Rescale a pinning to be primitive in the ambient model under a Galois-equivariant
Lie embedding. The torus, root datum, base and ordinary Galois action are unchanged. -/
theorem primitivePinning (hB : B.IsSmooth) (h : RationalKostant.Compatible (M := M) π ρ P L)
    (f : Additive (lieKernel M K) →ₗ[K] Additive (lieKernel G K))
    (hf : Function.Injective f)
    (he : ∀ (σ : K ≃ₐ[F] K) x,
      lieKernelMapLinear G σ.toAlgHom (f x) = f (lieKernelMapLinear M σ.toAlgHom x)) :
    ∃ q : RootPinning P.toSplitPinning.inclusion P.rootDatum P.base,
      (∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ ({P with pinning := q} : GaloisPinningData F K M)) ∧
      ∀ a : P.base.support, Primitive B
        (f (Lie.kernelBaseChangeLinearEquiv F K M K (q.rootVector a))) := by
  let E := Lie.kernelBaseChangeLinearEquiv F K M K
  let x := fun a : P.base.support => f (E (P.pinning.rootVector a))
  let r := fun (σ : K ≃ₐ[F] K) (a : P.base.support) =>
    (⟨(P.galoisAction σ).indexEquiv a.val, ((h.pinned σ).based a.val).mp a.property⟩ : P.base.support)
  have hx (σ : K ≃ₐ[F] K) (a : P.base.support) :
      lieKernelMapLinear G σ.toAlgHom (x a) = x (r σ a) := by
    have hs : Lie.baseChangeGaloisEquiv F K M σ (P.pinning.rootVector a) =
        P.pinning.rootVector (r σ a) := (h.pinned σ).simple a
    unfold x
    rw [he, ← hs, Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
  have hI (a : P.base.support) (σ : K ≃ₐ[F] K) (hσ : σ ∈ separableInertia F) :
      lieKernelMapLinear G σ.toAlgHom (x a) = x a := by
    rw [hx]
    apply congrArg x
    apply Subtype.ext
    change (P.galoisAction σ).indexEquiv a.val = a.val
    rw [inertia_action h hσ]
    rfl
  obtain ⟨c, hc, hp⟩ := primitiveScaling B hB
  let d (a : P.base.support) : Kˣ := Units.map (algebraMap F K).toMonoidHom (c (x a))
  let q : RootPinning P.toSplitPinning.inclusion P.rootDatum P.base :=
    { trivialization := fun a => (LinearEquiv.smulOfUnit (d a)).trans (P.pinning.trivialization a) }
  have hq (a : P.base.support) : q.rootVector a =
      algebraMap F K (c (x a) : F) • P.pinning.rootVector a := by
    change (P.pinning.trivialization a ((d a : K) • (1 : K))).val = _
    rw [P.pinning.trivialization_apply_val, smul_eq_mul, mul_one]
    rfl
  refine ⟨q, fun σ => ⟨(h.pinned σ).based, ?_⟩, ?_⟩
  · intro a
    change Lie.baseChangeGaloisEquiv F K M σ (q.rootVector a) = q.rootVector (r σ a)
    have hs : Lie.baseChangeGaloisEquiv F K M σ (P.pinning.rootVector a) =
        P.pinning.rootVector (r σ a) := (h.pinned σ).simple a
    rw [hq, hq, LinearEquiv.map_smulₛₗ, hs, ← hx, hc]
    exact congrArg (fun z : K => z • P.pinning.rootVector (r σ a)) (σ.commutes _)
  · intro a
    have hx0 : x a ≠ 0 := by
      intro hz
      apply P.pinning.rootVector_ne_zero a
      apply E.injective
      apply hf
      rw [map_zero, map_zero]
      exact hz
    rw [hq, LinearEquiv.map_smul, LinearMap.map_smul]
    exact hp _ hx0 (hI a)

end Langlands.Endoscopy.Weighted.LocalModel
