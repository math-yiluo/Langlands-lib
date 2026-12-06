import Langlands.Algebra.AbelianEnvelopingPolynomial
import Langlands.Algebra.FiniteCharacterFibre
import Langlands.Algebra.ParabolicCenterProjectionExistence
import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Data.List.NodupEquivFin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Highest-weight functionals from a regular integral element -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra

open Langlands.Archimedean (IsIrreducibleLieRepresentation
  exists_intertwiner_of_matching_highest_vectors)
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open Langlands.Algebra.ParabolicCenterProjection (positiveRightIdeal)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g m V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The contragredient Lie action on the algebraic dual. -/
def dualLieRepresentation (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    g →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) where
  toFun X := -(π X).dualMap
  map_add' X Y := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    change -(f (π (X + Y) v)) = (-f (π X v)) + (-f (π Y v))
    rw [map_add, LinearMap.add_apply, map_add, neg_add]
  map_smul' c X := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    change -(f (π (c • X) v)) = c • (-f (π X v))
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_neg]
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    change -(f (π ⁅X, Y⁆ v)) = _
    rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, map_sub, neg_sub]
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.neg_apply, LinearMap.dualMap_apply, neg_neg]

@[simp] theorem dualLieRepresentation_apply (π : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : g) (f : Module.Dual ℂ V) (v : V) :
    dualLieRepresentation π X f v = -f (π X v) :=
  rfl

theorem isIrreducibleLieRepresentation_dual [FiniteDimensional ℂ V]
    (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hs : IsIrreducibleLieRepresentation π) :
    IsIrreducibleLieRepresentation (dualLieRepresentation π) := by
  let := hs.1
  refine ⟨inferInstance, ?_⟩
  intro S hS
  have hU (X : g) (v : V) (hv : v ∈ S.dualCoannihilator) :
      π X v ∈ S.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator] at hv ⊢
    intro f hf
    have h := hv (dualLieRepresentation π X f) (hS X f hf)
    rw [dualLieRepresentation_apply, neg_eq_zero] at h
    exact h
  have he := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)
  rcases hs.2 _ hU with h | h
  · right
    rwa [h, Submodule.dualAnnihilator_bot, eq_comm] at he
  · left
    rwa [h, Submodule.dualAnnihilator_top, eq_comm] at he

private theorem eigenvector_raised
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (H Y : g) (c μ : ℂ)
    (hY : ⁅H, Y⁆ = c • Y) (w : W) (hw : σ H w = μ • w) :
    σ H (σ Y w) = (μ + c) • σ Y w := by
  have h := DFunLike.congr_fun (σ.map_lie H Y) w
  rw [hY, map_smul, LinearMap.smul_apply, Ring.lie_def, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, hw, map_smul] at h
  rw [add_smul, add_comm]
  exact sub_eq_iff_eq_add.mp h.symm

variable [FiniteDimensional ℂ V] [Nontrivial V]

private theorem exists_weightFunctional (π : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (j : m →ₗ⁅ℂ⁆ g) (H : g) (hj : ∀ X : m, ⁅H, j X⁆ = 0)
    [LieAlgebra.IsSolvable m] :
    ∃ (f : Module.Dual ℂ V) (lam : m →ₗ[ℂ] ℂ), f ≠ 0 ∧
      (∀ X : m, ∀ v, f (π (j X) v) = lam X * f v) ∧
      ∀ (Y : g) (k : ℕ), ⁅H, Y⁆ = ((k + 1 : ℕ) : ℂ) • Y → ∀ v, f (π Y v) = 0 := by
  let σ := dualLieRepresentation π
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image {μ : ℂ | (σ H).HasEigenvalue μ} Complex.re
    (σ H).finite_hasEigenvalue (Module.End.exists_eigenvalue (σ H))
  let W := (σ H).eigenspace μ
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hμ)
  let _ : LieRingModule m (Module.Dual ℂ V) := LieRingModule.compLieHom _ (σ.comp j)
  let _ : LieModule ℂ m (Module.Dual ℂ V) := LieModule.compLieHom _ (σ.comp j)
  let T : LieSubmodule ℂ m (Module.Dual ℂ V) :=
    { W with
      lie_mem := by
        intro X w hw
        change σ (j X) w ∈ W
        have hHw := Module.End.mem_eigenspace_iff.mp hw
        exact Module.End.mem_eigenspace_iff.mpr (by
          simpa using eigenvector_raised σ H (j X) 0 μ (by simpa using hj X) w hHw) }
  let : Nontrivial T := ‹Nontrivial W›
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable
    (k := ℂ) (L := m) (V := T)
  let := hχ
  obtain ⟨f, hf⟩ := exists_ne (0 : LieModule.weightSpace T (χ : m → ℂ))
  let F : Module.Dual ℂ V := f.1.1
  have hF : F ≠ 0 := fun h => hf (Subtype.ext (Subtype.ext h))
  refine ⟨F, -χ, hF, ?_, ?_⟩
  · intro X v
    have h := (LieModule.mem_weightSpace (χ : m → ℂ) f.1).mp f.2 X
    have hv := DFunLike.congr_fun (congrArg Subtype.val h) v
    change -F (π (j X) v) = χ X * F v at hv
    change F (π (j X) v) = (-χ X) * F v
    rw [neg_mul, ← hv, neg_neg]
  · intro Y k hY v
    have hzero : σ Y F = 0 := by
      by_contra hn
      have h := eigenvector_raised σ H Y _ μ hY F (Module.End.mem_eigenspace_iff.mp f.1.2)
      have he := Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hn⟩)
      have hl := hmax _ he
      simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one,
        Complex.one_re] at hl
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have hv := DFunLike.congr_fun hzero v
    exact neg_eq_zero.mp hv

section Abelian

variable (hab : ∀ X Y : m, ⁅X, Y⁆ = 0)

/-- In the enveloping algebra of an abelian Lie algebra every Lie generator is central. -/
def abelianCenterGenerator (X : m) : Subalgebra.center ℂ (U m) :=
  ⟨ι ℂ X, AbelianEnveloping.mem_center hab _⟩

omit [FiniteDimensional ℂ V] [Nontrivial V] in
/-- A nonzero functional with given action of the zero-weight algebra that
annihilates the images of positive integer weight elements. -/
def IsHighestWeightFunctional (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (j : m →ₗ⁅ℂ⁆ g) (H : g)
    (χ : Subalgebra.center ℂ (U m) →ₐ[ℂ] ℂ) (f : Module.Dual ℂ V) : Prop :=
  f ≠ 0 ∧ (∀ X : m, ∀ v, f (π (j X) v) = χ (abelianCenterGenerator hab X) * f v) ∧
    ∀ (Y : g) (k : ℕ), ⁅H, Y⁆ = ((k + 1 : ℕ) : ℂ) • Y → ∀ v, f (π Y v) = 0

/-- A finite-dimensional module with fixed scalar centre action has a highest
weight functional whose zero-weight algebra character lies over those scalars. -/
theorem exists_highestWeightFunctional
    (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (j : m →ₗ⁅ℂ⁆ g) (H : g) (hj : ∀ X : m, ⁅H, j X⁆ = 0)
    (p : Subalgebra.center ℂ (U g) →ₐ[ℂ] Subalgebra.center ℂ (U m))
    (hp : ∀ z : Subalgebra.center ℂ (U g), (z : U g) -
        LieEnvelopingEquiv.map j (p z : U m) ∈ positiveRightIdeal H)
    (κ : Subalgebra.center ℂ (U g) → ℂ)
    (hκ : ∀ z : Subalgebra.center ℂ (U g), lift ℂ π z = κ z • 1) :
    ∃ (χ : Subalgebra.center ℂ (U m) →ₐ[ℂ] ℂ) (f : Module.Dual ℂ V),
      χ ∈ characterFibre p κ ∧ IsHighestWeightFunctional hab π j H χ f := by
  let : IsLieAbelian m := ⟨hab⟩
  obtain ⟨f, lam, hf, heig, hpos⟩ := exists_weightFunctional π j H hj
  let l : m →ₗ⁅ℂ⁆ ℂ :=
    { lam with
      map_lie' := fun {X Y} => by simp [hab X Y, Ring.lie_def, mul_comm] }
  let a := lift ℂ l
  let χ := a.comp (Subalgebra.center ℂ (U m)).val
  have hχ (X : m) : χ (abelianCenterGenerator hab X) = lam X := lift_ι_apply ℂ l X
  refine ⟨χ, f, ?_, hf, fun X v => (heig X v).trans (by rw [hχ]), hpos⟩
  have he (u : U m) (v : V) :
      f (lift ℂ π (LieEnvelopingEquiv.map j u) v) = a u * f v := by
    induction u using envInduction generalizing v with
    | algebraMap c =>
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      exact f.map_smul c v
    | ι X => rw [LieEnvelopingEquiv.map_generator, lift_ι_apply]; exact (heig X v).trans (by
        rw [show a (ι ℂ X) = lam X from lift_ι_apply ℂ l X])
    | mul u w hu hw =>
      rw [map_mul, map_mul, Module.End.mul_apply, hu, hw, map_mul, mul_assoc]
    | add u w hu hw =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, hu, hw, map_add, add_mul]
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hf (LinearMap.ext hn)
  have hle : positiveRightIdeal H ≤ LinearMap.ker
      (f.comp ((LinearMap.applyₗ (R := ℂ) v).comp (lift ℂ π).toLinearMap)) := by
    rw [positiveRightIdeal, Submodule.span_le]
    rintro _ ⟨k, Y, hY, u, rfl⟩
    change f (lift ℂ π (ι ℂ Y * u) v) = 0
    rw [map_mul, Module.End.mul_apply, lift_ι_apply]
    exact hpos Y k hY _
  intro z
  have hz := hle (hp z)
  change f (lift ℂ π ((z : U g) - LieEnvelopingEquiv.map j (p z : U m)) v) = 0 at hz
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero, hκ, he] at hz
  change f (κ z • v) = χ (p z) * f v at hz
  rw [map_smul] at hz
  exact (mul_right_cancel₀ hv hz).symm

end Abelian

private theorem exists_ordered_ad_basis [FiniteDimensional ℂ g] (H : g)
    (hspan : Submodule.span ℂ {Y : g | ∃ k : ℤ, ⁅H, Y⁆ = (k : ℂ) • Y} = ⊤) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ g) (d : Fin n → ℤ),
      Monotone d ∧ ∀ i, ⁅H, b i⁆ = (d i : ℂ) • b i := by
  classical
  obtain ⟨t, hsub, ht, hli⟩ :=
    exists_linearIndependent ℂ {Y : g | ∃ k : ℤ, ⁅H, Y⁆ = (k : ℂ) • Y}
  let : Fintype t := hli.setFinite.fintype
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, ht, hspan])
  have hb (i : t) : b i = (i : g) := Module.Basis.mk_apply _ _ _
  choose d hd using fun i : t => hsub i.2
  let wt : t → ℝ := fun i => -(d i : ℝ)
  let l := LieWeightProjection.weightOrderedIndices wt
  let e := List.Nodup.getEquivOfForallMemList l (LieWeightProjection.weightOrderedIndices_nodup wt)
    (LieWeightProjection.mem_weightOrderedIndices wt)
  refine ⟨l.length, b.reindex e.symm, d ∘ e, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · have hpair := LieWeightProjection.weightOrderedIndices_pairwise wt
      have h := List.pairwise_iff_getElem.mp hpair i j i.isLt j.isLt h
      change -(d (e j) : ℝ) ≤ -(d (e i) : ℝ) at h
      exact_mod_cast (neg_le_neg_iff.mp h)
    · rfl
  · intro i
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hb]
    exact hd (e i)

omit [Nontrivial V] in
/-- Two simple finite-dimensional representations with the same highest
functional character for a regular integral element are equivalent. -/
theorem exists_equiv_of_matchingHighestWeightFunctionals
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ g]
    (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hπ : IsIrreducibleLieRepresentation π) (hσ : IsIrreducibleLieRepresentation σ)
    (j : m →ₗ⁅ℂ⁆ g) (H : g) (hab : ∀ X Y : m, ⁅X, Y⁆ = 0)
    (hz : ∀ X : g, ⁅H, X⁆ = 0 → X ∈ Set.range j)
    (hspan : Submodule.span ℂ {Y : g | ∃ k : ℤ, ⁅H, Y⁆ = (k : ℂ) • Y} = ⊤)
    (χ : Subalgebra.center ℂ (U m) →ₐ[ℂ] ℂ)
    (f : Module.Dual ℂ V) (q : Module.Dual ℂ W)
    (hf : IsHighestWeightFunctional hab π j H χ f)
    (hq : IsHighestWeightFunctional hab σ j H χ q) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ X v, e (π X v) = σ X (e v) := by
  obtain ⟨n, b, d, hmono, hb⟩ := exists_ordered_ad_basis H hspan
  let grade : Fin n → ℝ := fun i => d i
  let pD := dualLieRepresentation π
  let sD := dualLieRepresentation σ
  have hzero (X : m) : pD (j X) f = (-χ (abelianCenterGenerator hab X)) • f ∧
      sD (j X) q = (-χ (abelianCenterGenerator hab X)) • q := by
    constructor <;> apply LinearMap.ext <;> intro v
    · simp [pD, hf.2.1, smul_eq_mul]
    · simp [sD, hq.2.1, smul_eq_mul]
  obtain ⟨X, hX⟩ := hz H (lie_self H)
  obtain ⟨fH, qH⟩ := hX ▸ hzero X
  have hbr (i : Fin n) : ⁅H, b i⁆ = (grade i : ℂ) • b i := by
    simpa [grade] using hb i
  have hscalar (i : Fin n) (hi : 0 ≤ grade i) :
      ∃ c : ℂ, pD (b i) f = c • f ∧ sD (b i) q = c • q := by
    change (0 : ℝ) ≤ (d i : ℝ) at hi
    have hi' : 0 ≤ d i := by exact_mod_cast hi
    by_cases h : d i = 0
    · obtain ⟨Y, hY⟩ := hz (b i) (by simp [hb, h])
      exact ⟨_, hY ▸ hzero Y⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, d i = ((k + 1 : ℕ) : ℤ) := by
        exact ⟨(d i - 1).toNat, by omega⟩
      have hpos : ⁅H, b i⁆ = ((k + 1 : ℕ) : ℂ) • b i := by simp [hb, hk]
      refine ⟨0, ?_, ?_⟩ <;> apply LinearMap.ext <;> intro v
      · simp [pD, hf.2.2 _ k hpos]
      · simp [sD, hq.2.2 _ k hpos]
  obtain ⟨e, _, he⟩ := exists_intertwiner_of_matching_highest_vectors pD sD
    (isIrreducibleLieRepresentation_dual π hπ) (isIrreducibleLieRepresentation_dual σ hσ)
    f q hf.1 hq.1 H _ fH qH b grade (fun i j hij => by
      change (d i : ℝ) ≤ (d j : ℝ)
      exact_mod_cast hmono hij) hbr hscalar
  let E := (Module.evalEquiv ℂ V).trans (e.symm.dualMap.trans (Module.evalEquiv ℂ W).symm)
  refine ⟨E, fun Y v => (Module.evalEquiv ℂ W).injective ?_⟩
  apply LinearMap.ext
  intro t
  have he' : e.symm (sD Y t) = pD Y (e.symm t) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have ht := DFunLike.congr_fun he' v
  change (e.symm (sD Y t)) v = -e.symm t (π Y v) at ht
  change t (E (π Y v)) = t (σ Y (E v))
  have hE (t : Module.Dual ℂ W) (v : V) : t (E v) = e.symm t v := by
    exact Module.apply_evalEquiv_symm_apply ℂ W t _
  rw [hE, ← neg_inj]
  change -e.symm t (π Y v) = sD Y t (E v)
  exact ht.symm.trans (hE (sD Y t) v).symm

end Langlands.Algebra
