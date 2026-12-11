import Langlands.Algebra.CyclicLiftTrace
import Langlands.Shimura.LevelHeckeAbsoluteIrreducibility

/-! # An isolating element of the algebraic level Hecke algebra -/

noncomputable section

set_option autoImplicit false

universe uM uN uS uV

open Langlands.Cohomology (baseChangeRepresentation isSmooth_baseChangeRepresentation)
open Langlands.Algebra.SplitCyclicModule (postcompose)
open Langlands.Algebra.CyclicLift
open scoped TensorProduct

namespace Langlands.Shimura.LevelHecke

/-- A product of two semisimple modules is semisimple. -/
private theorem isSemisimpleModule_prod {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsSemisimpleModule R M] [IsSemisimpleModule R N] :
    IsSemisimpleModule R (M × N) := by
  have h := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl R M N))
    (IsSemisimpleModule.range (LinearMap.inr R M N))
  rw [LinearMap.sup_range_inl_inr] at h
  exact IsSemisimpleModule.congr Submodule.topEquiv.symm

variable {k G : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (K : CompactOpenLevel G) {V : Type*} [AddCommGroup V] [Module k V]
  (π : Representation k G V) {ι : Type*} [Finite ι] (B : ι → Type*) [∀ i, AddCommGroup (B i)]
  [∀ i, Module k (B i)] [∀ i, Module (LevelHeckeAlgebra k K.subgroup) (B i)]
  [∀ i, IsScalarTower k (LevelHeckeAlgebra k K.subgroup) (B i)]

local notation "H" => LevelHeckeAlgebra k K.subgroup
local notation "Pπ" => fixedVectors π K.subgroup
local notation "H[" M "]" => LevelHeckeAlgebra M K.subgroup
local notation "P[" M "]" => fixedVectors (baseChangeRepresentation M π) K.subgroup
local notation "chg(" M ")" => changeCoefficientRing K.subgroup (algebraMap k M)

omit [CharZero k] [IsTopologicalGroup G] in
/-- With full Hecke image on the fixed vectors, a nonzero fixed vector is moved to any fixed
vector by a Hecke element. -/
private theorem exists_smul_eq_of_surjective [Module.Finite k Pπ]
    (hP : Function.Surjective (Algebra.lsmul k k Pπ (A := H))) {w : Pπ} (hw : w ≠ 0) (x : Pπ) :
    ∃ a : H, a • w = x := by
  have : Module.Projective k Pπ :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace k (fixedVectors π K.subgroup : Type _))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hw
  obtain ⟨a, ha⟩ := hP (l.smulRight x)
  refine ⟨a, ?_⟩
  have h := LinearMap.congr_fun ha w
  simpa only [Algebra.lsmul_apply, LinearMap.smulRight_apply, hl, one_smul] using h

omit [CharZero k] [IsTopologicalGroup G] in
/-- Over the coefficient field: a lift of a nonzero fixed vector `u` which is Hecke-linear
modulo the annihilator of the fixed vectors and of every `B i`, normalized to act on the fixed
vectors by a rank-one map `y ↦ ℓ(y) u` with `ℓ(u) = 1`. -/
private theorem exists_normalized_lift [Module.Finite k Pπ]
    (hP : Function.Surjective (Algebra.lsmul k k Pπ (A := H)))
    [∀ i, Module.Finite k (B i)] [∀ i, IsSemisimpleModule H (B i)] (u : Pπ) (hu : u ≠ 0) :
    ∃ (σ : Pπ →ₗ[k] H) (ℓ : Module.Dual k Pπ), ℓ u = 1 ∧ (∀ x, σ x • u = x) ∧
      (∀ (a : H) (x : Pπ) (i : ι) (b : B i), (σ (a • x) - a * σ x) • b = 0) ∧
      ∀ y : Pπ, σ u • y = ℓ y • u := by
  classical
  have : Module.Projective k Pπ :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace k (fixedVectors π K.subgroup : Type _))
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hu
  have hcyc : ∀ x : Pπ, ∃ a : H, a • u = x := exists_smul_eq_of_surjective K π hP hu
  have hsimple : IsSimpleModule H Pπ := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨⟨⟨u, 0, hu⟩⟩, ?_⟩
    intro w hw x
    exact exists_smul_eq_of_surjective K π hP hw x
  have : IsSemisimpleModule H (Pπ × ∀ i, B i) := isSemisimpleModule_prod
  obtain ⟨σ₀, hσ₀u, hσ₀⟩ := cyclicLift (k := k) (LinearMap.inl H Pπ (∀ i, B i)) u
    inferInstance inferInstance LinearMap.inl_injective hcyc
  obtain ⟨a₀, ha₀⟩ := hP (ℓ.smulRight u)
  have ha₀y (y : Pπ) : a₀ • y = ℓ y • u := by
    have h := LinearMap.congr_fun ha₀ y
    simpa only [Algebra.lsmul_apply, LinearMap.smulRight_apply] using h
  refine ⟨LinearMap.mulRight k a₀ ∘ₗ σ₀, ℓ, hℓ, fun x => ?_, fun a x i b => ?_, fun y => ?_⟩
  · change (σ₀ x * a₀) • u = x
    rw [mul_smul, ha₀y, hℓ, one_smul, hσ₀u]
  · change (σ₀ (a • x) * a₀ - a * (σ₀ x * a₀)) • b = 0
    rw [← mul_assoc, ← sub_mul, mul_smul]
    have h := congrFun (congrArg Prod.snd (hσ₀ a x (0, Pi.single i (a₀ • b)))) i
    simpa only [Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same, Prod.snd_zero,
      Pi.zero_apply] using h
  · change (σ₀ u * a₀) • y = ℓ y • u
    rw [mul_smul, ha₀y, smul_comm, hσ₀u]

/-- An isolating element of the level Hecke algebra: given an admissible representation `π`
over a characteristic-zero field `k`, irreducible over the algebraic closure, with nonzero
`K`-fixed vectors, and finitely many finite-dimensional semisimple Hecke modules `B i` over `k`,
there is a Hecke element of trace `1` on `π^K` such that, after any extension of coefficients
to a field `M` and on any Hecke module `N` modelled on `M ⊗ B i`, it projects the trace of a
Hecke-linear endomorphism onto the trace of composition on `Hom(π_M^K, N)` and kills every
simple Hecke submodule of `N` not isomorphic to `π_M^K`. -/
def IsolatingLevelHeckeElementStatement : Prop :=
  have := ‹Finite ι›;
  have := ‹IsTopologicalGroup G›;
  have := ‹CharZero k›;
  IsAdmissible π → Representation.IsIrreducible (baseChangeRepresentation (AlgebraicClosure k) π) →
  Pπ ≠ ⊥ → (∀ i, Module.Finite k (B i)) → (∀ i, IsSemisimpleModule H (B i)) →
  ∃ h : H, LinearMap.trace k Pπ (DistribSMul.toLinearMap k Pπ h) = 1 ∧
    ∀ (M : Type uM) [Field M] [Algebra k M] (i : ι) (N : Type uN) [AddCommGroup N] [Module M N]
      [Module H[M] N] [IsScalarTower M H[M] N] (e : M ⊗[k] B i ≃ₗ[M] N),
      (∀ (a : H) (t : M ⊗[k] B i),
        e ((DistribSMul.toLinearMap k (B i) a).baseChange M t) = chg(M) a • e t) →
      (Module.Finite M (P[M] →ₗ[H[M]] N) ∧ ∀ γ : N →ₗ[H[M]] N,
        LinearMap.trace M N (DistribSMul.toLinearMap M N (chg(M) h) ∘ₗ γ.restrictScalars M) =
          LinearMap.trace M (P[M] →ₗ[H[M]] N) (postcompose (k := M) (P := P[M]) γ)) ∧
      ∀ (S : Type uS) [AddCommGroup S] [Module H[M] S] [IsSimpleModule H[M] S]
        (f : S →ₗ[H[M]] N), f ≠ 0 → IsEmpty (P[M] ≃ₗ[H[M]] S) → ∀ y : S, chg(M) h • y = 0

/-- Take the normalized lift over `k` and extend it to `M` through the fixed-vector
base-change equivalence; it is Hecke-linear modulo elements killing `N`, so the trace and
isolation lemmas for cyclic lifts apply. -/
theorem isolatingLevelHeckeElement : IsolatingLevelHeckeElementStatement.{uM, uN, uS} K π B := by
  intro hadm hirr hfix hBfin hBss
  have : Module.Finite k Pπ := hadm.2 K.openSubgroup
  have hP := surjective_hecke_action_of_absolute K π hadm.1 hirr hfix
  obtain ⟨u, hu0⟩ : ∃ u : Pπ, u ≠ 0 := by
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hfix
    exact ⟨⟨z, hz⟩, fun h => hz0 (congrArg Subtype.val h)⟩
  obtain ⟨σ, ℓ, hℓ, hσu, hσB, hσtr⟩ := exists_normalized_lift K π B hP u hu0
  refine ⟨σ u, ?_, ?_⟩
  · have h : DistribSMul.toLinearMap k Pπ (σ u) = ℓ.smulRight u := LinearMap.ext hσtr
    rw [h, LinearMap.trace_smulRight, hℓ]
  intro M _ _ i N _ _ _ _ e he
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let c := chg(M)
  have hfinN : Module.Finite M N := Module.Finite.equiv e
  have hann : ∀ d : H, (∀ b : B i, d • b = 0) → ∀ y : N, c d • y = 0 := by
    intro d hd y
    obtain ⟨t, rfl⟩ := e.surjective y
    rw [← he]
    have h0 : DistribSMul.toLinearMap k (B i) d = 0 := LinearMap.ext hd
    rw [h0, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]
  let E := fixedVectorsBaseChangeEquiv M π hadm.1 K.subgroup
  have hEtmul (a : H) (m : M) (x : Pπ) : c a • E (m ⊗ₜ x) = E (m ⊗ₜ (a • x)) := by
    rw [← fixedVectorsBaseChangeEquiv_hecke (M := M) K.subgroup π hadm.1 a (m ⊗ₜ x)]
    simp only [LinearMap.baseChange_tmul]
    rfl
  let : Module k H[M] := Module.compHom H[M] (algebraMap k M)
  have : IsScalarTower k M H[M] := ⟨fun r m a => by
    change (r • m) • a = algebraMap k M r • (m • a)
    rw [Algebra.smul_def r m, mul_smul]⟩
  let cσ : Pπ →ₗ[k] H[M] :=
    { toFun := fun x => c (σ x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        rw [map_smul, changeCoefficientRing_smul]
        rfl }
  let σM : P[M] →ₗ[M] H[M] := cσ.liftBaseChange M ∘ₗ E.symm.toLinearMap
  have hσM (m : M) (x : Pπ) : σM (E (m ⊗ₜ x)) = m • c (σ x) := by
    simp only [σM, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.liftBaseChange_tmul]
    rfl
  let uM : P[M] := E (1 ⊗ₜ u)
  have hσMuM : σM uM = c (σ u) := by rw [hσM, one_smul]
  have hσMu : ∀ x : P[M], σM x • uM = x := by
    intro x
    obtain ⟨t, rfl⟩ := E.surjective x
    induction t using TensorProduct.inductionOn with
    | tmul m x =>
      rw [hσM, smul_assoc, hEtmul, hσu, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add s t hs ht => rw [map_add, map_add, add_smul, hs, ht]
  have hσMN : ∀ (r : H[M]) (x : P[M]) (y : N), σM (r • x) • y = r • (σM x • y) := by
    intro r x y
    have hr : r ∈ Submodule.span M (Set.range c) := by
      rw [span_range_changeCoefficientRing (algebraMap k M) K]
      trivial
    induction hr using Submodule.span_induction generalizing x with
    | mem r hr =>
      obtain ⟨a, rfl⟩ := hr
      obtain ⟨t, rfl⟩ := E.surjective x
      induction t using TensorProduct.inductionOn with
      | tmul m x₀ =>
        rw [hEtmul, hσM, hσM, smul_assoc, smul_assoc, smul_comm (c a) m, ← mul_smul, ← map_mul]
        congr 1
        rw [← sub_eq_zero, ← sub_smul, ← map_sub]
        exact hann _ (hσB a x₀ i) y
      | add s t hs ht => simp only [map_add, smul_add, add_smul, hs, ht]
    | zero => simp
    | add r r' _ _ hr hr' => simp only [add_smul, map_add, hr, hr']
    | smul m r _ hr => simp only [smul_assoc, map_smul, hr]
  let σA : P[M] →+ H[M] := σM.toAddMonoidHom
  have hσAu : ∀ x, σA x • uM = x := fun x => hσMu x
  have hσAN : ∀ (r : H[M]) (x : P[M]) (y : N), σA (r • x) • y = r • (σA x • y) :=
    fun r x y => hσMN r x y
  have hσAuM : σA uM = c (σ u) := hσMuM
  refine ⟨?_, ?_⟩
  · have h := cyclicLiftTrace (k := M) (N := N) uM σA hσAu hσAN hfinN
    rw [hσAuM] at h
    exact h
  · intro S _ _ _ f hf hS y
    have hinj : Function.Injective f := f.injective_or_eq_zero.resolve_right hf
    have hσS := lift_equivariant_of_injective (P := P[M]) σA hσAN f hinj
    have : IsSimpleModule H[M] P[M] :=
      isSimpleModule_fixedVectors K (baseChangeRepresentation M π)
        (isSmooth_baseChangeRepresentation M hadm.1)
        (isIrreducible_baseChange_of_absolute K π M hadm hirr hfix)
        ((fixedVectors_baseChange_ne_bot_iff K π hadm.1 M).mpr hfix)
    have h := lift_smul_eq_zero uM σA hσS hS y
    rwa [hσAuM] at h

section Model

variable {k L M G : Type*} [Field k] [Field L] [Field M] [Algebra k L] [Algebra L M]
  [Algebra k M] [IsScalarTower k L M] [Group G] [TopologicalSpace G] (Kc : Subgroup G)

omit [Algebra k M] [IsScalarTower k L M] [TopologicalSpace G] in
/-- Changing coefficients along two ring homomorphisms in turn is changing them along the
composite. -/
theorem changeCoefficientRing_changeCoefficientRing (a : LevelHeckeAlgebra k Kc) :
    changeCoefficientRing Kc (algebraMap L M) (changeCoefficientRing Kc (algebraMap k L) a) =
      changeCoefficientRing Kc ((algebraMap L M).comp (algebraMap k L)) a :=
  Subtype.ext (Finsupp.ext fun _ => rfl)

variable {X : Type*} [AddCommGroup X] [Module L X] (ρ : Representation L G X) (hρ : IsSmooth ρ)
  (B : Type*) [AddCommGroup B] [Module k B] [Module (LevelHeckeAlgebra k Kc) B]
  [IsScalarTower k (LevelHeckeAlgebra k Kc) B]

/-- A Hecke-compatible model `L ⊗[k] B ≃ X^{K}` of the fixed vectors of a smooth
representation over `L` gives a Hecke-compatible model `M ⊗[k] B ≃ (M ⊗[L] X)^{K}` for every
field extension `M` of `L`. -/
def HeckeModelBaseChangeStatement : Prop :=
  have := ‹TopologicalSpace G›;
  have := ‹IsScalarTower k L M›;
  ∀ e : L ⊗[k] B ≃ₗ[L] fixedVectors ρ Kc,
    (∀ (a : LevelHeckeAlgebra k Kc) (t : L ⊗[k] B),
      e ((DistribSMul.toLinearMap k B a).baseChange L t) =
        changeCoefficientRing Kc (algebraMap k L) a • e t) →
    ∃ eM : M ⊗[k] B ≃ₗ[M] fixedVectors (baseChangeRepresentation M ρ) Kc,
      ∀ (a : LevelHeckeAlgebra k Kc) (t : M ⊗[k] B),
        eM ((DistribSMul.toLinearMap k B a).baseChange M t) =
          changeCoefficientRing Kc (algebraMap k M) a • eM t

include hρ in
/-- Compose the cancellation `M ⊗[L] (L ⊗[k] B) ≃ M ⊗[k] B`, the base change of the model and
the fixed-vector base-change equivalence, and check Hecke compatibility on pure tensors. -/
theorem heckeModelBaseChange : HeckeModelBaseChangeStatement (k := k) (M := M) Kc ρ B := by
  intro e he
  let E := fixedVectorsBaseChangeEquiv M ρ hρ Kc
  refine ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange k L M M B).symm ≪≫ₗ
    e.baseChange L M _ _ ≪≫ₗ E, fun a t => ?_⟩
  have hE (r : LevelHeckeAlgebra L Kc) (m : M) (z : fixedVectors ρ Kc) :
      E (m ⊗ₜ (r • z)) = changeCoefficientRing Kc (algebraMap L M) r • E (m ⊗ₜ z) := by
    rw [← fixedVectorsBaseChangeEquiv_hecke (M := M) Kc ρ hρ r (m ⊗ₜ z)]
    rfl
  induction t using TensorProduct.inductionOn with
  | tmul m b =>
    have h1 := he a (1 ⊗ₜ b)
    simp only [LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply] at h1
    simp only [LinearEquiv.trans_apply, LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]
    rw [h1, hE, changeCoefficientRing_changeCoefficientRing, ← IsScalarTower.algebraMap_eq]
  | add s t hs ht => simp only [map_add, smul_add, hs, ht]

end Model

section ActionModel

open CategoryTheory
open Langlands.Shimura.ScalarExtensionFixedVectors (extendScalarsActionFunctor)

variable {k L M G Γ : Type*} [Field k] [Field L] [Field M] [Algebra k L] [Algebra L M]
  [Algebra k M] [IsScalarTower k L M] [Group G] [TopologicalSpace G] [Group Γ]
  (X : Action (SmoothRep.{_, _, uV} L G) Γ) (Kc : Subgroup G)

omit [Algebra k M] [IsScalarTower k L M] in
/-- The fixed vectors of a scalar extension of a smooth representation with a commuting action
are a module over the Hecke algebra compatibly with the new coefficients. -/
theorem isScalarTower_fixedVectors_extendScalars :
    IsScalarTower M (LevelHeckeAlgebra M Kc)
      (fixedVectors ((extendScalarsActionFunctor M Γ).obj X).V.representation Kc) :=
  inferInstance

variable (B : Type*) [AddCommGroup B] [Module k B] [Module (LevelHeckeAlgebra k Kc) B]
  [IsScalarTower k (LevelHeckeAlgebra k Kc) B]

/-- `HeckeModelBaseChangeStatement` for a smooth representation with a commuting action of
`Γ`, with the extended fixed vectors written through `extendScalarsActionFunctor`. -/
def HeckeModelExtendScalarsStatement : Prop :=
  have := ‹IsScalarTower k L M›;
  ∀ e : L ⊗[k] B ≃ₗ[L] fixedVectors X.V.representation Kc,
    (∀ (a : LevelHeckeAlgebra k Kc) (t : L ⊗[k] B),
      e ((DistribSMul.toLinearMap k B a).baseChange L t) =
        changeCoefficientRing Kc (algebraMap k L) a • e t) →
    ∃ eM : M ⊗[k] B ≃ₗ[M] fixedVectors ((extendScalarsActionFunctor M Γ).obj X).V.representation Kc,
      ∀ (a : LevelHeckeAlgebra k Kc) (t : M ⊗[k] B),
        eM ((DistribSMul.toLinearMap k B a).baseChange M t) =
          changeCoefficientRing Kc (algebraMap k M) a • eM t

/-- The extended representation is `baseChangeRepresentation M` of the original one, so
`heckeModelBaseChange` applies. -/
theorem heckeModelExtendScalars : HeckeModelExtendScalarsStatement (k := k) (M := M) X Kc B := by
  intro e he
  exact heckeModelBaseChange (M := M) Kc X.V.representation X.V.isSmooth B e he

end ActionModel

end Langlands.Shimura.LevelHecke
