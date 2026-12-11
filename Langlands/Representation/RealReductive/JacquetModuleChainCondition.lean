import Langlands.Representation.RealReductive.JacquetModuleWeights

/-! # A chain condition criterion for the Jacquet module

Let `X` be a `(𝔤_ℂ, K)`-module with `X / 𝔫 X` finite dimensional. Suppose that there is a
finite set `S ⊆ ℂ` such that every nonzero subquotient `V'' / V'` of `𝔤_ℂ`-stable subspaces of
the Jacquet module contains a nonzero eigenvector of the transpose of `π(H₀)` with eigenvalue
in `S`. Then the `𝔤_ℂ`-stable subspaces of the Jacquet module satisfy the ascending and the
descending chain conditions. This is the chain argument at the end of the proof of
Wallach 1988, Lemma 4.1.3 (printed pp. 109–110), with the single operator `π(H₀)` in place of
`𝔥`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial

universe u v w

section Lift

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- If `T q ≡ c q` modulo a `T`-stable subspace `B`, then `p(T) q ≡ p(c) q` modulo `B`. -/
theorem aeval_sub_eval_smul_mem (T : Module.End ℂ M) {B : Submodule ℂ M}
    (hB : ∀ x ∈ B, T x ∈ B) {q : M} {c : ℂ} (hc : T q - c • q ∈ B) (p : ℂ[X]) :
    aeval T p q - p.eval c • q ∈ B := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Module.algebraMap_end_apply, eval_C, sub_self]
    exact zero_mem _
  | add p p' hp hp' =>
    rw [map_add, LinearMap.add_apply, eval_add, add_smul]
    convert add_mem hp hp' using 1
    abel
  | monomial n a hn =>
    have h1 : aeval T (C a * X ^ (n + 1)) q =
        aeval T (C a * X ^ n) (T q - c • q) + c • aeval T (C a * X ^ n) q := by
      rw [map_sub, map_smul, sub_add_cancel, pow_succ, ← mul_assoc,
        map_mul (aeval T) (C a * X ^ n) X, aeval_X, Module.End.mul_apply]
    rw [h1, pow_succ, ← mul_assoc, eval_mul, eval_X]
    have h2 : aeval T (C a * X ^ n) (T q - c • q) + c • aeval T (C a * X ^ n) q -
        (eval c (C a * X ^ n) * c) • q =
        aeval T (C a * X ^ n) (T q - c • q) +
          c • (aeval T (C a * X ^ n) q - eval c (C a * X ^ n) • q) := by
      rw [smul_sub, smul_smul, mul_comm c]
      abel
    rw [h2]
    exact add_mem (aeval_mem_of_stable T hB _ _ hc) (B.smul_mem c hn)

/-- **Lifting an eigenvector of a quotient to a generalized eigenvector.** Let `A` be a
finite-dimensional and `B` an arbitrary `T`-stable subspace, and `q ∈ A`, `q ∉ B` with
`T q ≡ c q` modulo `B`. Then some generalized eigenvector of `T` for `c` lies in `A` and not in
`B`: write the characteristic polynomial of `T` on `A` as `(t - c)^a r(t)` with `r(c) ≠ 0` and
take `r(T) q`. -/
theorem exists_maxGenEigenspace_lift (T : Module.End ℂ M) {A B : Submodule ℂ M}
    [FiniteDimensional ℂ A] (hA : ∀ x ∈ A, T x ∈ A) (hB : ∀ x ∈ B, T x ∈ B) {q : M}
    (hqA : q ∈ A) (hqB : q ∉ B) {c : ℂ} (hc : T q - c • q ∈ B) :
    ∃ ξ ∈ A, ξ ∉ B ∧ ξ ∈ T.maxGenEigenspace c := by
  set TA : Module.End ℂ A := T.restrict hA with hTA
  have hp0 : TA.charpoly ≠ 0 := (LinearMap.charpoly_monic TA).ne_zero
  obtain ⟨r, hpr, hr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp0 c
  have hrc : r.eval c ≠ 0 := fun h => hr (dvd_iff_isRoot.mpr h)
  refine ⟨aeval T r q, aeval_mem_of_stable T hA r q hqA, fun hmem => hqB ?_, ?_⟩
  · have h1 := aeval_sub_eval_smul_mem T hB hc r
    have h2 : r.eval c • q ∈ B := by
      have := B.sub_mem hmem h1
      rwa [sub_sub_cancel] at this
    exact (B.smul_mem_iff hrc).mp h2
  · rw [Module.End.mem_maxGenEigenspace]
    refine ⟨TA.charpoly.rootMultiplicity c, ?_⟩
    have hcomm : ∀ x : A, T (A.subtype x) = A.subtype (TA x) := fun x => rfl
    have hCH := aeval_apply_of_intertwine hcomm TA.charpoly ⟨q, hqA⟩
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at hCH
    have hpow : (T - c • (1 : Module.End ℂ M)) ^ TA.charpoly.rootMultiplicity c =
        aeval T ((X - C c) ^ TA.charpoly.rootMultiplicity c) := by
      rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [hpow, ← Module.End.mul_apply, ← map_mul, ← hpr]
    exact hCH

/-- A polynomial in the transpose of `h` is the transpose of the polynomial in `h`. -/
theorem aeval_dualMap_apply (h : Module.End ℂ M) (p : ℂ[X]) (l : Module.Dual ℂ M) :
    aeval h.dualMap p l = l ∘ₗ aeval h p := by
  induction p using Polynomial.induction_on generalizing l with
  | C a =>
    rw [aeval_C, aeval_C, Module.algebraMap_end_apply]
    ext x
    rw [LinearMap.smul_apply, LinearMap.comp_apply, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, map_add, LinearMap.comp_add]
  | monomial n a hn =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval h.dualMap) (C a * X ^ n) X, aeval_X,
      Module.End.mul_apply, hn, LinearMap.dualMap_apply', mul_comm (C a * X ^ n) X,
      map_mul (aeval h) X (C a * X ^ n), aeval_X]
    ext x
    rfl

end Lift

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- **Chain conditions from eigenvalues of `H₀` on subquotients.** Let `X / 𝔫 X` be finite
dimensional and `S ⊆ ℂ` finite. If for all `𝔤_ℂ`-stable subspaces `V' < V''` of the Jacquet
module some `q ∈ V''`, `q ∉ V'` satisfies `q ∘ π(H₀) ≡ c q` modulo `V'` with `c ∈ S`, then the
`𝔤_ℂ`-stable subspaces of the Jacquet module satisfy the ascending and the descending chain
conditions. -/
theorem wellFounded_jacquetSubmodules_of_eigenvalues (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (S : Finset ℂ)
    (hS : ∀ V' V'' : X.JacquetSubmodules P, V'.1 < V''.1 →
      ∃ q ∈ V''.1, q ∉ V'.1 ∧ ∃ c ∈ S,
        q ∘ₗ X.lieAction P.regularComplex - c • q ∈ V'.1) :
    WellFoundedLT (X.JacquetSubmodules P) ∧ WellFoundedGT (X.JacquetSubmodules P) := by
  set h := X.lieAction P.regularComplex with hh
  set T : Module.End ℂ (Module.Dual ℂ X.Space) := h.dualMap with hT
  let Gc : ℂ → Submodule ℂ (Module.Dual ℂ X.Space) := fun c =>
    X.jacquetModule P ⊓ T.maxGenEigenspace c
  have hGc : ∀ c, FiniteDimensional ℂ (Gc c) := fun c => by
    refine finiteDimensional_of_genEigen P X c (Gc c) inf_le_left fun l hl => ?_
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hl.2
    refine ⟨m, fun x => ?_⟩
    have hpow : (T - c • (1 : Module.End ℂ (Module.Dual ℂ X.Space))) ^ m =
        aeval T ((Polynomial.X - C c) ^ m) := by
      rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [hpow, hT, aeval_dualMap_apply] at hm
    exact LinearMap.congr_fun hm x
  let W : Submodule ℂ (Module.Dual ℂ X.Space) := ⨆ c : S, Gc c
  have : FiniteDimensional ℂ W := by
    have := hGc
    infer_instance
  -- stability facts
  have hstabV : ∀ V : X.JacquetSubmodules P, ∀ l ∈ V.1, T l ∈ V.1 := fun V l hl => by
    rw [hT, LinearMap.dualMap_apply']
    exact V.2.2 _ l hl
  let f : X.JacquetSubmodules P → Submodule ℂ W := fun V => V.1.comap W.subtype
  have hf : StrictMono f := by
    intro V' V'' hlt
    have hlt' : V'.1 < V''.1 := hlt
    refine IsConcreteLE.lt_iff_le_and_exists.mpr ⟨fun x hx => hlt'.le hx, ?_⟩
    obtain ⟨q, hq'', hq', c, hcS, hc⟩ := hS V' V'' hlt'
    obtain ⟨k, hk⟩ := (mem_jacquetModule_iff P X q).mp (V''.2.1 hq'')
    let A : Submodule ℂ (Module.Dual ℂ X.Space) :=
      V''.1 ⊓ (X.nilradicalPower P k).dualAnnihilator
    have := finiteDimensional_dualAnnihilator_nilradicalPower P X k
    have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le inf_le_right
    have hA : ∀ x ∈ A, T x ∈ A := fun x hx => by
      refine Submodule.mem_inf.mpr ⟨hstabV V'' x (Submodule.mem_inf.mp hx).1, ?_⟩
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      rw [hT, LinearMap.dualMap_apply', LinearMap.comp_apply]
      exact (Submodule.mem_dualAnnihilator _).mp (Submodule.mem_inf.mp hx).2 _
        (regular_mem_nilradicalPower P X k y hy)
    have hqA : q ∈ A := Submodule.mem_inf.mpr ⟨hq'', (Submodule.mem_dualAnnihilator _).mpr hk⟩
    have hc' : T q - c • q ∈ V'.1 := by
      rw [hT, LinearMap.dualMap_apply']
      exact hc
    obtain ⟨ξ, hξA, hξV', hξc⟩ :=
      exists_maxGenEigenspace_lift T hA (hstabV V') hqA hq' hc'
    have hξW : ξ ∈ W := by
      refine Submodule.mem_iSup_of_mem (⟨c, hcS⟩ : S) ?_
      exact Submodule.mem_inf.mpr ⟨V''.2.1 (Submodule.mem_inf.mp hξA).1, hξc⟩
    exact ⟨⟨ξ, hξW⟩, (Submodule.mem_inf.mp hξA).1, hξV'⟩
  exact ⟨hf.wellFoundedLT, hf.wellFoundedGT⟩

end GKModule

end Langlands.RealReductive
