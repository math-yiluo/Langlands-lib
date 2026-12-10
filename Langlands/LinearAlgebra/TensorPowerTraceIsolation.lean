import Langlands.Algebra.CyclicLiftTrace
import Langlands.LinearAlgebra.PositiveTraceForms
import Langlands.LinearAlgebra.SimpleTensorModuleCharacter

/-! # Trace isolation with a prescribed central factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.LinearAlgebra

open Langlands.Algebra.CyclicLift Langlands.PositiveTraceForms
open scoped TensorProduct

universe u v

section FiniteModule

variable {R : Type u} [Ring R] [Algebra ℂ R]

omit [Algebra ℂ R] in
private theorem isSemisimpleModule_prod {X Y : Type v}
    [AddCommGroup X] [Module R X] [IsSemisimpleModule R X]
    [AddCommGroup Y] [Module R Y] [IsSemisimpleModule R Y] :
    IsSemisimpleModule R (X × Y) := by
  have h := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl R X Y))
    (IsSemisimpleModule.range (LinearMap.inr R X Y))
  rw [LinearMap.sup_range_inl_inr] at h
  exact IsSemisimpleModule.congr Submodule.topEquiv.symm

/-- Every finite-dimensional module has a semisimple module with the same action traces. -/
private theorem exists_semisimple_traceModel (n : ℕ) {M : Type v}
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
    [FiniteDimensional ℂ M] (hn : Module.finrank ℂ M = n) :
    ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module ℂ Q) (_ : Module R Q)
      (_ : IsScalarTower ℂ R Q), FiniteDimensional ℂ Q ∧ IsSemisimpleModule R Q ∧
      ∀ a : R, LinearMap.trace ℂ M (act M a) = LinearMap.trace ℂ Q (act Q a) := by
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, IsSemisimpleModule.of_sSup_simples_eq_top (Subsingleton.elim _ _),
        fun _ => rfl⟩
    · have : IsArtinian R M := isArtinian_of_tower ℂ (inferInstance : IsArtinian ℂ M)
      obtain ⟨S : Submodule R M, hS⟩ := IsAtomic.exists_atom (Submodule R M)
      have : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS
      have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS.1
      have : FiniteDimensional ℂ S :=
        Module.Finite.of_injective (S.subtype.restrictScalars ℂ) Subtype.val_injective
      let Sℂ := S.restrictScalars ℂ
      have hsum : Module.finrank ℂ (M ⧸ S) + Module.finrank ℂ S = n :=
        (Submodule.finrank_quotient_add_finrank Sℂ).trans hn
      have hpos : 0 < Module.finrank ℂ S := Module.finrank_pos
      have hlt : Module.finrank ℂ (M ⧸ S) < n := by omega
      obtain ⟨Q, _, _, _, _, _, _, hQ⟩ := ih _ hlt (M := M ⧸ S) rfl
      refine ⟨S × Q, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, isSemisimpleModule_prod, fun a => ?_⟩
      rw [trace_act_eq_add S a, hQ, ← LinearMap.trace_prodMap']
      rfl

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module R V]
  [IsScalarTower ℂ R V] [FiniteDimensional ℂ V]

/-- A central element acting non-nilpotently acts nontrivially on some simple
submodule. Take a simple submodule of its eventual image. -/
private theorem exists_simple_submodule_of_nonnilpotent (t : R)
    (ht : ∀ a : R, Commute t a) (hn : ¬ IsNilpotent (act V t)) :
    ∃ S : Submodule R V, IsSimpleModule R S ∧ ∃ x : S, t • x ≠ 0 := by
  let T : Module.End R V :=
    { toFun := fun x => t • x
      map_add' := smul_add t
      map_smul' := fun a x => by
        change t • (a • x) = a • (t • x)
        rw [← mul_smul, (ht a).eq, mul_smul] }
  have : IsArtinian R V := isArtinian_of_tower ℂ (inferInstance : IsArtinian ℂ V)
  obtain ⟨n, hn'⟩ := IsArtinian.monotone_stabilizes T.iterateRange
  let L := LinearMap.range (T ^ n)
  have hL : L = LinearMap.range (T ^ (n + 1)) := hn' (n + 1) (Nat.le_succ n)
  have hne : L ≠ ⊥ := by
    intro hbot
    apply hn
    have hzero : T ^ n = 0 := LinearMap.range_eq_bot.mp hbot
    let restrict : Module.End R V →* Module.End ℂ V :=
      { toFun := fun f => f.restrictScalars ℂ
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have h := congrArg restrict hzero
    rw [map_pow] at h
    exact ⟨n, h⟩
  let T₀ : Module.End R L := T.restrict fun {x} hx => by
    obtain ⟨y, rfl⟩ := hx
    rw [hL, pow_succ']
    exact LinearMap.mem_range_self _ _
  have hsurj : Function.Surjective T₀ := by
    intro x
    have hx : (x : V) ∈ LinearMap.range (T ^ (n + 1)) := hL ▸ x.property
    obtain ⟨y, hy⟩ := hx
    refine ⟨⟨(T ^ n) y, LinearMap.mem_range_self _ _⟩, Subtype.ext ?_⟩
    rwa [pow_succ'] at hy
  have : FiniteDimensional ℂ L :=
    Module.Finite.of_injective (L.subtype.restrictScalars ℂ) Subtype.val_injective
  have hinj : Function.Injective T₀ :=
    (LinearMap.injective_iff_surjective (f := T₀.restrictScalars ℂ)).mpr hsurj
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨S : Submodule R L, hS⟩ := IsAtomic.exists_atom (Submodule R L)
  have : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS.1
  let f : S →ₗ[R] V := L.subtype ∘ₗ S.subtype
  let e := LinearEquiv.ofInjective f (Subtype.val_injective.comp Subtype.val_injective)
  refine ⟨LinearMap.range f, IsSimpleModule.congr e.symm, ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  refine ⟨e x, fun hz => hx (Subtype.ext (hinj ?_))⟩
  apply Subtype.ext
  change t • ((x : L) : V) = t • (0 : V)
  rw [smul_zero]
  exact congrArg (fun y : LinearMap.range f => (y : V)) hz

end FiniteModule

section Projector

variable {R : Type u} [Ring R] [Algebra ℂ R]
variable {M : Type v} [AddCommGroup M] [Module ℂ M] [Module R M]
  [IsScalarTower ℂ R M] [FiniteDimensional ℂ M]

/-- If a simple submodule has a nonzero scalar action of `t`, the isolating lift
can be multiplied by `t` while retaining its action on the trace model. -/
private theorem exists_traceProjector_mul (t : R) (S : Submodule R M)
    [IsSimpleModule R S] (χ : ℂ) (hχ : χ ≠ 0) (ht : ∀ x : S, t • x = χ • x) :
    ∃ (z : R) (d : ℕ), 0 < d ∧ ∀ (y : R) (l : ℂ), (∀ x : S, y • x = l • x) →
      ∀ m : ℕ, 0 < m →
      LinearMap.trace ℂ M (act M ((t * z) ^ m * y)) = (d : ℂ) * l := by
  have : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (S.subtype.restrictScalars ℂ) Subtype.val_injective
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨Q, _, _, _, _, _, _, hQ⟩ :=
    exists_semisimple_traceModel (R := R) (M := M ⧸ S) _ rfl
  let N := S × Q
  have : Module.Finite ℂ N := inferInstanceAs (Module.Finite ℂ (S × Q))
  have : IsSemisimpleModule R N := isSemisimpleModule_prod
  have htrace (r : R) : LinearMap.trace ℂ M (act M r) = LinearMap.trace ℂ N (act N r) := by
    rw [trace_act_eq_add S r, hQ, ← LinearMap.trace_prodMap']
    rfl
  let j : S →ₗ[R] N := LinearMap.inl R S Q
  obtain ⟨u, hu⟩ := exists_ne (0 : S)
  obtain ⟨σ, hσu, hσ⟩ := cyclicLift (k := ℂ) j u inferInstance inferInstance
    LinearMap.inl_injective (IsSimpleModule.toSpanSingleton_surjective R hu)
  have hσlin (r : R) (x : S) (y : N) : σ (r • x) • y = r • (σ x • y) := by
    simpa only [sub_smul, mul_smul, sub_eq_zero] using hσ r x y
  let f (x : N) : S →ₗ[R] N := homOfLift σ.toAddMonoidHom hσlin x
  have hscalar (x : N) (y : R) (l : ℂ) (hy : ∀ v : S, y • v = l • v) :
      y • f x u = l • f x u := by
    rw [← map_smul, hy, LinearMap.map_smul_of_tower]
  let z : R := χ⁻¹ • σ u
  let T : Module.End ℂ N := act N (t * z)
  have hT (x : N) : T x = f x u := by
    change (t * (χ⁻¹ • σ u)) • x = _
    rw [mul_smul, smul_assoc, smul_comm t]
    change χ⁻¹ • (t • f x u) = _
    rw [hscalar x t χ ht, smul_smul, inv_mul_cancel₀ hχ, one_smul]
  have htu : (t * z) • u = u := by
    change (t * (χ⁻¹ • σ u)) • u = u
    rw [mul_smul, smul_assoc, hσu, smul_comm t, ht, smul_smul, inv_mul_cancel₀ hχ, one_smul]
  have hfix (g : S →ₗ[R] N) : T (g u) = g u := by
    change (t * z) • g u = _
    rw [← map_smul, htu]
  have hproj : IsIdempotentElem T := by
    change T * T = T
    apply LinearMap.ext
    intro x
    change T (T x) = T x
    rw [hT x, hfix]
  have hTne : T ≠ 0 := by
    intro hzero
    have h := hfix j
    rw [hzero, LinearMap.zero_apply] at h
    apply hu
    apply (show Function.Injective j from LinearMap.inl_injective)
    rw [map_zero]
    exact h.symm
  have : Nontrivial (LinearMap.range T) :=
    Submodule.nontrivial_iff_ne_bot.mpr (fun h => hTne (LinearMap.range_eq_bot.mp h))
  refine ⟨z, Module.finrank ℂ (LinearMap.range T), Module.finrank_pos, fun y l hy m hm => ?_⟩
  have hTm : act N ((t * z) ^ m) = T := by
    change (Algebra.lsmul ℂ ℂ N (A := R)) ((t * z) ^ m) = T
    rw [map_pow]
    exact hproj.pow_eq hm.ne'
  have hyT : act N y ∘ₗ T = l • T := by
    apply LinearMap.ext
    intro x
    change y • T x = l • T x
    rw [hT, hscalar x y l hy]
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem T).mpr hproj).trace
  rw [htrace, act_mul, hTm, LinearMap.trace_comp_comm', hyT, map_smul, htr, smul_eq_mul, mul_comm]

end Projector

section Tensor

universe w

variable {A : Type u} {B : Type v} [CommRing A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
set_option hygiene false in
local notation "R" => A ⊗[ℂ] B

variable {V M : Type w} [AddCommGroup V] [Module ℂ V] [Module R V]
  [IsScalarTower ℂ R V] [FiniteDimensional ℂ V]
  [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [FiniteDimensional ℂ M]

/-- In a tensor product with commutative first algebra, a first-factor element acting
non-nilpotently on the distinguished module can be used as a factor of a trace projector.
Every positive power has the same trace after composition with an element acting by a scalar
on the distinguished module. -/
theorem exists_traceProjector_tensor
    (hchar : SimpleTensorModuleCharacterStatement.{0, u, v, w})
    (j : V →ₗ[R] M) (hj : Function.Injective j) (a : A)
    (hn : ¬ IsNilpotent (act V (a ⊗ₜ[ℂ] (1 : B)))) :
    ∃ (z : R) (d : ℕ), 0 < d ∧ ∀ (y : R) (l : ℂ), (∀ x : V, y • x = l • x) →
      ∀ m : ℕ, 0 < m →
      LinearMap.trace ℂ M (act M (((a ⊗ₜ[ℂ] (1 : B)) * z) ^ m * y)) = (d : ℂ) * l := by
  let t : R := a ⊗ₜ[ℂ] (1 : B)
  have ht (x : R) : Commute t x := by
    refine TensorProduct.inductionOn (motive := fun y => Commute t y) x
      ?_ (fun _ _ hx hy => hx.add_right hy)
    · intro a' b
      change (a ⊗ₜ[ℂ] (1 : B)) * (a' ⊗ₜ[ℂ] b) = (a' ⊗ₜ[ℂ] b) * (a ⊗ₜ[ℂ] (1 : B))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm a a', one_mul, mul_one]
  obtain ⟨S, hS, x, hx⟩ := exists_simple_submodule_of_nonnilpotent t ht hn
  have : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (S.subtype.restrictScalars ℂ) Subtype.val_injective
  obtain ⟨⟨χ, hχ⟩, _⟩ := hchar hS
  have hχa : χ a ≠ 0 := by
    intro hz
    exact hx (by simpa only [t, hz, zero_smul] using hχ a x)
  let f : S →ₗ[R] M := j ∘ₗ S.subtype
  let e := LinearEquiv.ofInjective f (hj.comp Subtype.val_injective)
  have : IsSimpleModule R (LinearMap.range f) := IsSimpleModule.congr e.symm
  have hscalar (u : LinearMap.range f) : t • u = χ a • u := by
    obtain ⟨s, rfl⟩ := e.surjective u
    rw [← map_smul, show t • s = χ a • s from hχ a s]
    exact LinearMap.map_smul_of_tower e.toLinearMap _ _
  obtain ⟨z, d, hd, hproj⟩ := exists_traceProjector_mul t (LinearMap.range f) (χ a) hχa hscalar
  refine ⟨z, d, hd, fun y l hy => hproj y l fun u => ?_⟩
  obtain ⟨s, rfl⟩ := e.surjective u
  apply Subtype.ext
  change y • j (s : V) = l • j (s : V)
  rw [← map_smul, hy, LinearMap.map_smul_of_tower]

end Tensor

end Langlands.LinearAlgebra
