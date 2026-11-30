import Langlands.Global.Arithmetic.HenniartGlobalizationReduction

/-!
# The transported Brauer span for a prescribed Galois bound

The unitary classes factoring through a finite Galois-group map can be covered,
after exact realization, by checking induced character classes from
subextensions of a given finite Galois bound on the closed Weil kernel. The
transported Brauer span and the Galois correspondence identify the relevant
subgroups, and the finite-index kernel ensures that the characters have
modulus one. This is the Brauer step of Henniart (2000), §3.7.
-/

noncomputable section

set_option autoImplicit false

universe uK uF uV uQ

namespace Langlands.LocalFactor.CommonClosure

open Weil.Local VirtualRepresentation

/-- To cover the transported exact classes factoring through `q`, it suffices to
cover the inductions from subextensions of any given finite Galois bound `B` on
the closed kernel. -/
theorem realizeExact_includeUnitary_mem_of_induced
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
    {Q : Type uQ} [Group Q] [Finite Q] (q : Field.absoluteGaloisGroup K.Carrier →* Q)
    (B : Extension K) [IsGalois K.Carrier B.field]
    (hB : weilSubgroup K B ≤ factoringKernelClosure K q)
    {s : ℕ} [Fact s.Prime] (hs : s = p)
    (F : PadicField.{uF} s) (T : localWeilGroup K ≃ₜ* localWeilGroup F)
    (V : Submodule ℤ (LocalWeil.ContinuousExactGroup.{uK, max uF uV} K))
    (hInd : ∀ (B' : Extension K), B'.field ≤ B.field → ∀ (D : Extension F),
      (∀ y : localWeilGroup K, T y ∈ weilSubgroup F D ↔ y ∈ weilSubgroup K B') →
      ∀ (η : weilSubgroup F D →ₜ* ℂˣ), (∀ a, ‖(η a : ℂ)‖ = 1) →
        haveI := weilSubgroup_finiteIndex F D
        ExactGrothendieckGroup.continuousRestrict (T : localWeilGroup K →ₜ* localWeilGroup F)
          (ExactGrothendieckGroup.continuousInduce (weilSubgroup F D) (weilSubgroup_open F D)
            (ExactGrothendieckGroup.characterClass.{uF, uV} η)) ∈ V)
    (x : LocalWeil.UnitaryLattice.{uK, max uF uV} K)
    (hx : x ∈ LocalWeil.unitaryFiniteFactoringSupported K q) :
    LocalWeil.realizeExact K (LocalWeil.includeUnitary K x) ∈ V := by
  subst s
  have : CharZero K.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) K.Carrier).injective
  have : IsGalois K.Carrier (AlgebraicClosure K.Carrier) := ⟨⟩
  let U : Subgroup (Field.absoluteGaloisGroup K.Carrier) := B.field.fixingSubgroup
  have : U.Normal := IsGalois.fixingSubgroup_normal_of_isGalois B.field
  have hU : IsOpen (U : Set (Field.absoluteGaloisGroup K.Carrier)) :=
    (InfiniteGalois.isOpen_iff_finite B.field).mpr inferInstance
  let R := ExactGrothendieckGroup.continuousRestrict.{uF, uK, max uF uV}
    (T : localWeilGroup K →ₜ* localWeilGroup F)
  let N := (factoringKernelClosure K q).comap (T.symm : localWeilGroup F →* localWeilGroup K)
  have hSpan : Submodule.span ℤ (inducedCharacterClassesAbove.{uF, uV} F N) ≤ V.comap R := by
    rw [Submodule.span_le]
    rintro _ ⟨D, hND, η, hη, rfl⟩
    obtain ⟨B', hB'le, hB'eq⟩ := exists_extension_eq K U hU
      ((weilSubgroup F D).comap (T : localWeilGroup K →* localWeilGroup F)) (fun y hy => by
        apply hND
        change T.symm (T y) ∈ factoringKernelClosure K q
        rw [T.symm_apply_apply]
        exact hB hy)
    have hB' : B'.field ≤ B.field := by
      simpa only [U, InfiniteGalois.fixedField_fixingSubgroup] using hB'le
    have hD (y : localWeilGroup K) : T y ∈ weilSubgroup F D ↔ y ∈ weilSubgroup K B' := by
      rw [hB'eq]
      rfl
    exact hInd B' hB' D hD η (Langlands.Global.norm_eq_one_of_trivial_on_finiteIndex N η.toMonoidHom hη)
  exact Submodule.map_comap_le R V (Submodule.map_mono hSpan
    (realizeExact_includeUnitary_mem_map_span.{uK, uF, uV, uQ} K q F T x hx))

end Langlands.LocalFactor.CommonClosure
