import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Langlands.Algebra.HarishChandra.CenterBorelInjectivityStatement

/-! # Eigenvectors of a Cartan subalgebra killed by the positive root vectors

Let `𝔥` be a Lie subalgebra of a complex Lie algebra `𝔤` and `Y ∈ 𝔥`. Suppose that `𝔥` acts
on a complex vector space `M` by commuting operators `ρ(h)`, and that operators `σ(E)`,
`E ∈ 𝔤`, satisfy `σ(E) ρ(h) - ρ(h) σ(E) = χ(h) σ(E)` for `E` in the weight space of a weight
`χ` with `Re χ(Y) > 0`. This mixed commutator relation is satisfied by the transposed action
`σ(E) λ = λ ∘ π(E)`, `ρ(h) λ = λ ∘ π(h)` of a representation `π` on a dual space. For subspaces
`A` and `B` stable under these operators, with `A` finite dimensional and `A ⊄ B`, the
subquotient `A / (A ∩ B)` contains a nonzero joint eigenvector of `𝔥` killed by the positive
root vectors. This is the existence of the vector `m` in the proof of
Wallach 1988, Lemma 4.1.3 (printed p. 109), for a right action. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open LieModule

universe u v w

section CommonEigenvector

/-- Commuting operators on a nonzero finite-dimensional complex vector space have a common
eigenvector (induction on the dimension, through an eigenspace of an operator that is not a
scalar). -/
theorem exists_common_eigenvector_of_finrank_eq (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      {ι : Type w} (f : ι → Module.End ℂ V), (∀ i j, Commute (f i) (f j)) →
      Module.finrank ℂ V = n → ∃ x : V, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i x = c • x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ _ ι f hf hn
  by_cases hall : ∀ i, ∃ c : ℂ, ∀ x, f i x = c • x
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact ⟨x, hx, fun i => (hall i).imp fun c hc => hc x⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f i)
    set E := (f i).eigenspace c with hEdef
    have hE : ∀ j, ∀ x ∈ E, f j x ∈ E := fun j x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [← Module.End.mul_apply, (hf i j).eq, Module.End.mul_apply, hx, map_smul]
    have hEtop : E ≠ ⊤ := by
      intro htop
      obtain ⟨x, hx⟩ := hi c
      have hxE : x ∈ E := htop ▸ Submodule.mem_top
      exact hx (Module.End.mem_eigenspace_iff.mp hxE)
    have hEbot : E ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hEbot
    have hlt : Module.finrank ℂ E < n := by
      rw [← hn]
      exact Submodule.finrank_lt hEtop
    let g : ι → Module.End ℂ E := fun j => (f j).restrict (hE j)
    have hg : ∀ j k, Commute (g j) (g k) := fun j k => by
      show g j * g k = g k * g j
      refine LinearMap.ext fun x => Subtype.ext ?_
      change f j (f k x) = f k (f j x)
      rw [← Module.End.mul_apply, (hf j k).eq, Module.End.mul_apply]
    obtain ⟨x, hx, hxc⟩ := ih _ hlt E g hg rfl
    refine ⟨x, fun h0 => hx (Subtype.ext h0), fun j => (hxc j).imp fun c' hc' => ?_⟩
    exact congrArg Subtype.val hc'

end CommonEigenvector

section Induced

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (A B : Submodule ℂ M)

/-- The operator induced by `f` on the subquotient `A / (A ∩ B)`, for `f` preserving `A` and
`B`. -/
def inducedEnd (f : Module.End ℂ M) (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    Module.End ℂ (A ⧸ B.comap A.subtype) :=
  (B.comap A.subtype).mapQ (B.comap A.subtype) (f.restrict hA) fun _ hx => hB _ hx

variable {A B}

theorem inducedEnd_mk (f : Module.End ℂ M) (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B)
    (x : A) :
    inducedEnd A B f hA hB (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x, hA x x.2⟩ :=
  rfl

/-- Equal values on `A` up to `B` give equal values of the induced operators. -/
theorem inducedEnd_mk_eq_mk {f : Module.End ℂ M} (hA : ∀ x ∈ A, f x ∈ A)
    (hB : ∀ x ∈ B, f x ∈ B) (x : A) {y : M} (hy : y ∈ A) (hfy : f x = y) :
    inducedEnd A B f hA hB (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨y, hy⟩ := by
  rw [inducedEnd_mk]
  congr 1
  exact Subtype.ext hfy

end Induced

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- **A joint eigenvector of `𝔥` killed by the positive root vectors, in a subquotient.**
Let `ρ : 𝔥 → End M` be linear with commuting values, `σ : 𝔤 → End M` linear with
`σ(E) ρ(h) - ρ(h) σ(E) = χ(h) σ(E)` for `E` in the weight space of a weight `χ` with
`Re χ(Y) > 0`, and let `A` (finite dimensional) and `B` be subspaces stable under all `ρ(h)`
and under `σ(E)` for `E` in the positive root submodule, with `A ⊄ B`. Then there are `q ∈ A`,
`q ∉ B`, and a linear form `λ` on `𝔥` with `σ(E) q ∈ B` for all positive root vectors `E` and
`ρ(h) q - λ(h) q ∈ B` for all `h ∈ 𝔥`.

Proof: on `Q = A / (A ∩ B)`, the eigenspace of `ρ(Y)` for an eigenvalue `ν` of least real
part is killed by every `σ(E)` with `E` of weight `χ`, because `σ(E)` maps it to the eigenspace
for `ν - χ(Y)`; the commuting operators `ρ(h)` have a common eigenvector in it. -/
theorem exists_rootKernel_eigenvector {M : Type w} [AddCommGroup M] [Module ℂ M]
    (ρ : H →ₗ[ℂ] Module.End ℂ M) (hcomm : ∀ a b : H, Commute (ρ a) (ρ b))
    (σ : L →ₗ[ℂ] Module.End ℂ M) (Y : H)
    (hσ : ∀ χ : H → ℂ, 0 < (χ Y).re → ∀ E ∈ weightSpace L χ, ∀ h : H,
      σ E * ρ h - ρ h * σ E = χ h • σ E)
    {A B : Submodule ℂ M} [FiniteDimensional ℂ A]
    (hρA : ∀ h : H, ∀ x ∈ A, ρ h x ∈ A) (hρB : ∀ h : H, ∀ x ∈ B, ρ h x ∈ B)
    (hσA : ∀ E ∈ positiveRootSubmodule H Y, ∀ x ∈ A, σ E x ∈ A)
    (hσB : ∀ E ∈ positiveRootSubmodule H Y, ∀ x ∈ B, σ E x ∈ B)
    (hAB : ¬ A ≤ B) :
    ∃ q ∈ A, q ∉ B ∧ ∃ lam : H →ₗ[ℂ] ℂ,
      (∀ E ∈ positiveRootSubmodule H Y, σ E q ∈ B) ∧ ∀ h : H, ρ h q - lam h • q ∈ B := by
  classical
  let Q := A ⧸ B.comap A.subtype
  have hQ : Nontrivial Q := by
    obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hAB
    refine nontrivial_of_ne (Submodule.Quotient.mk ⟨x, hxA⟩ : Q) 0 ?_
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact hxB
  have hwsub : ∀ χ : H → ℂ, 0 < (χ Y).re → ∀ E ∈ weightSpace L χ,
      E ∈ positiveRootSubmodule H Y := fun χ hχ E hE =>
    Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ hE)
  -- the induced action of `𝔥`, as a linear map
  let ρQ : H →ₗ[ℂ] Module.End ℂ Q :=
    { toFun := fun h => inducedEnd A B (ρ h) (hρA h) (hρB h)
      map_add' := fun a b => by
        refine LinearMap.ext fun z => ?_
        induction z using Submodule.Quotient.induction_on with
        | H x =>
          rw [LinearMap.add_apply, inducedEnd_mk, inducedEnd_mk, inducedEnd_mk,
            ← Submodule.Quotient.mk_add]
          congr 1
          exact Subtype.ext
            (show ρ (a + b) x = ρ a x + ρ b x by rw [map_add, LinearMap.add_apply])
      map_smul' := fun c a => by
        refine LinearMap.ext fun z => ?_
        induction z using Submodule.Quotient.induction_on with
        | H x =>
          rw [RingHom.id_apply, LinearMap.smul_apply, inducedEnd_mk, inducedEnd_mk,
            ← Submodule.Quotient.mk_smul]
          congr 1
          exact Subtype.ext
            (show ρ (c • a) x = c • ρ a x by rw [map_smul, LinearMap.smul_apply]) }
  have hρQ : ∀ (h : H) (x : A), ρQ h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ρ h x, hρA h x x.2⟩ := fun _ _ => rfl
  have hcommQ : ∀ a b : H, Commute (ρQ a) (ρQ b) := fun a b => by
    show ρQ a * ρQ b = ρQ b * ρQ a
    refine LinearMap.ext fun z => ?_
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      rw [Module.End.mul_apply, Module.End.mul_apply, hρQ, hρQ, hρQ, hρQ]
      congr 1
      refine Subtype.ext ?_
      change ρ a (ρ b x) = ρ b (ρ a x)
      rw [← Module.End.mul_apply, (hcomm a b).eq, Module.End.mul_apply]
  -- an eigenvalue of `ρQ Y` of least real part
  obtain ⟨ν₀, hν₀⟩ := Module.End.exists_eigenvalue (ρQ Y)
  obtain ⟨ν, hν, hνmin⟩ := Set.exists_min_image _ Complex.re
    (Module.End.finite_hasEigenvalue (ρQ Y)) ⟨ν₀, hν₀⟩
  set Eν := (ρQ Y).eigenspace ν with hEν
  -- the positive root vectors kill `Eν`
  have hkill : ∀ χ : H → ℂ, ∀ hχ : 0 < (χ Y).re, ∀ E, ∀ hE : E ∈ weightSpace L χ,
      ∀ y ∈ Eν, inducedEnd A B (σ E) (hσA E (hwsub χ hχ E hE))
        (hσB E (hwsub χ hχ E hE)) y = 0 := by
    intro χ hχ E hE y hy
    set σQ := inducedEnd A B (σ E) (hσA E (hwsub χ hχ E hE)) (hσB E (hwsub χ hχ E hE))
      with hσQ
    have key : ∀ z : Q, ρQ Y (σQ z) = σQ (ρQ Y z) - χ Y • σQ z := by
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        have h1 := congrArg (fun F : Module.End ℂ M => F x) (hσ χ hχ E hE Y)
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h1
        rw [hσQ, inducedEnd_mk, hρQ, hρQ, inducedEnd_mk,
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
        congr 1
        refine Subtype.ext ?_
        change ρ Y (σ E x) = σ E (ρ Y x) - χ Y • σ E x
        rw [← h1]
        abel
    have hrel : ρQ Y (σQ y) = (ν - χ Y) • σQ y := by
      rw [Module.End.mem_eigenspace_iff] at hy
      rw [key, hy, map_smul, sub_smul]
    by_contra hne
    have hev : (ρQ Y).HasEigenvalue (ν - χ Y) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hrel, hne⟩
    have hle := hνmin _ hev
    rw [Complex.sub_re] at hle
    linarith
  -- a common eigenvector of `𝔥` in `Eν`
  have hEνstab : ∀ h : H, ∀ y ∈ Eν, ρQ h y ∈ Eν := fun h y hy => by
    rw [hEν, Module.End.mem_eigenspace_iff] at hy ⊢
    rw [← Module.End.mul_apply, ← (hcommQ h Y).eq, Module.End.mul_apply, hy, map_smul]
  have : Nontrivial Eν := Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hν)
  let g : H → Module.End ℂ Eν := fun h => (ρQ h).restrict (hEνstab h)
  have hg : ∀ a b, Commute (g a) (g b) := fun a b => by
    show g a * g b = g b * g a
    refine LinearMap.ext fun y => Subtype.ext ?_
    change ρQ a (ρQ b y) = ρQ b (ρQ a y)
    rw [← Module.End.mul_apply, (hcommQ a b).eq, Module.End.mul_apply]
  obtain ⟨y, hy0, hyc⟩ := exists_common_eigenvector_of_finrank_eq _ Eν g hg rfl
  have hyc' : ∀ h : H, ∃ c : ℂ, ρQ h (y : Q) = c • (y : Q) := fun h =>
    (hyc h).imp fun c hc => congrArg Subtype.val hc
  have hy0' : (y : Q) ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hy0'
  let lam : H →ₗ[ℂ] ℂ := φ ∘ₗ (LinearMap.applyₗ (y : Q)) ∘ₗ ρQ
  have hlam : ∀ h : H, ρQ h (y : Q) = lam h • (y : Q) := fun h => by
    obtain ⟨c, hc⟩ := hyc' h
    have : lam h = c := by
      change φ (ρQ h (y : Q)) = c
      rw [hc, map_smul, hφ, smul_eq_mul, mul_one]
    rw [this, hc]
  -- lift to `A`
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (y : Q)
  refine ⟨q, q.2, fun hqB => hy0' ?_, lam, ?_, fun h => ?_⟩
  · rw [← hq, Submodule.Quotient.mk_eq_zero]
    exact hqB
  · intro E hE
    refine Submodule.iSup_induction _ (motive := fun E => σ E q ∈ B) hE ?_ ?_ ?_
    · intro χ E' hE'
      refine Submodule.iSup_induction _ (motive := fun E => σ E q ∈ B) hE' ?_ ?_ ?_
      · intro hχ E'' hE''
        have h0 := hkill χ hχ E'' hE'' (y : Q) y.2
        rw [← hq, inducedEnd_mk, Submodule.Quotient.mk_eq_zero] at h0
        exact h0
      · rw [map_zero, LinearMap.zero_apply]
        exact zero_mem _
      · intro a b ha hb
        rw [map_add, LinearMap.add_apply]
        exact add_mem ha hb
    · rw [map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · intro a b ha hb
      rw [map_add, LinearMap.add_apply]
      exact add_mem ha hb
  · have h1 := hlam h
    rw [← hq, hρQ, ← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero] at h1
    exact h1

end Langlands.Algebra.HarishChandra
