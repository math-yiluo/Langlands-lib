import Langlands.Covering.BrylinskiDeligne.SplitK2CoverKazhdanPatterson

/-! # The Weyl-invariant forms of `GL_r` with value `-1` at the coroots: proof

This module proves `Langlands.Covering.BrylinskiDeligne.KazhdanPattersonFormStatement`
(`kazhdanPattersonFormStatement_holds`): for a split pinning of `GL_r` with diagonal
coordinates `e : Y ≃ ℤ^r`, the forms `y ↦ Dual.kazhdanPattersonForm r c (e y)` are
Weyl-invariant, and they are exactly the Weyl-invariant forms with value `-1` at every coroot
(Gan–Gao, Astérisque 398 (2018), §16.2, p. 267; Kazhdan–Patterson, Publ. Math. IHÉS 59
(1984), §0.1, pp. 39 and 41).

* `GeneralLinear.IsDiagonalCoordinates.coreflection_apply`: in diagonal coordinates the
  coreflection of a root with coroot `e_a − e_b` is the transposition of `a` and `b`.
* `KazhdanPattersonFormProof.quadraticForm_ext_single`: a quadratic form on `ℤ^r` is determined
  by its values at the vectors `e_a` and `e_a − e_b` (`a ≠ b`).
* `isWeylInvariant_kazhdanPattersonForm_comp` and `exists_eq_kazhdanPattersonForm_of_coroot`:
  the two halves of the statement.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

namespace KazhdanPattersonFormProof

variable {r : ℕ}

/-- If `e_a' − e_b' = e_a − e_b` in `ℤ^r` with `a ≠ b`, then `a' = a` and `b' = b`. -/
theorem single_sub_single_injective {a b a' b' : Fin r} (hab : a ≠ b)
    (h : (Pi.single a' 1 - Pi.single b' 1 : Fin r → ℤ) = Pi.single a 1 - Pi.single b 1) :
    a' = a ∧ b' = b := by
  rcases eq_or_ne a' a with rfl | h₁
  · refine ⟨rfl, ?_⟩
    by_contra h₂
    have := congrFun h b
    simp [hab.symm, Ne.symm h₂] at this
  · exfalso
    have := congrFun h a
    simp only [Pi.sub_apply, Pi.single_apply, Ne.symm h₁, hab, ite_false, ite_true] at this
    split_ifs at this <;> omega

/-- The transposition of two coordinates sends `e_a` to `e_b`. -/
theorem single_comp_swap (a b : Fin r) :
    (Pi.single a 1 : Fin r → ℤ) ∘ Equiv.swap a b = Pi.single b 1 := by
  funext i
  rcases eq_or_ne i a with rfl | hia
  · rcases eq_or_ne i b with rfl | hib
    · simp
    · simp [Ne.symm hib, hib]
  · rcases eq_or_ne i b with rfl | hib
    · simp
    · simp [Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib]

/-- A quadratic form on `ℤ^r` is determined by its values at the basis vectors `e_a` and at
the differences `e_a − e_b` with `a ≠ b`: these values determine the polar bilinear form on
the standard basis, and `2 q = (x ↦ polar q x x)` with `ℤ` free of `2`-torsion. -/
theorem quadraticForm_ext_single (q₁ q₂ : QuadraticForm ℤ (Fin r → ℤ))
    (h₁ : ∀ a, q₁ (Pi.single a 1) = q₂ (Pi.single a 1))
    (h₂ : ∀ a b, a ≠ b →
      q₁ (Pi.single a 1 - Pi.single b 1) = q₂ (Pi.single a 1 - Pi.single b 1)) :
    q₁ = q₂ := by
  have hpolar : q₁.polarBilin = q₂.polarBilin := by
    refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ (Fin r)) fun a b => ?_
    simp only [Pi.basisFun_apply, QuadraticMap.polarBilin_apply_apply]
    rcases eq_or_ne a b with rfl | hab
    · rw [QuadraticMap.polar_self, QuadraticMap.polar_self, h₁]
    · have key : ∀ q : QuadraticForm ℤ (Fin r → ℤ),
          QuadraticMap.polar q (Pi.single a 1) (Pi.single b 1) =
            q (Pi.single a 1) + q (Pi.single b 1) - q (Pi.single a 1 - Pi.single b 1) := by
        intro q
        have := QuadraticMap.polar_neg_right (Q := q) (Pi.single a 1) (Pi.single b 1)
        rw [QuadraticMap.polar, ← sub_eq_add_neg, QuadraticMap.map_neg] at this
        linarith
      rw [key, key, h₁, h₁, h₂ a b hab]
  have h2 : (2 : ℕ) • q₁ = (2 : ℕ) • q₂ := by
    rw [← QuadraticMap.toQuadraticMap_polarBilin, ← QuadraticMap.toQuadraticMap_polarBilin,
      hpolar]
  ext z
  have h := congrArg (fun q : QuadraticForm ℤ (Fin r → ℤ) => q z) h2
  change (2 : ℕ) • q₁ z = (2 : ℕ) • q₂ z at h
  rw [two_nsmul, two_nsmul] at h
  omega

/-- The Kazhdan–Patterson form takes the value `c` at every basis vector `e_a`. -/
theorem kazhdanPattersonForm_single (c : ℤ) (a : Fin r) :
    Dual.kazhdanPattersonForm r c (Pi.single a 1) = c := by
  simp [Dual.kazhdanPattersonForm, LinearMap.BilinMap.toQuadraticMap_apply,
    Dual.kazhdanPattersonMatrix]

end KazhdanPattersonFormProof

end Langlands.Covering.BrylinskiDeligne

namespace Langlands.GroupScheme.GeneralLinear.IsDiagonalCoordinates

open Langlands.Covering.BrylinskiDeligne.KazhdanPattersonFormProof

variable {k : Type u} [Field k] {r : ℕ}
  {p : SplitPinning (groupScheme (Fin r) (CommRingCat.of k))}
  {e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)}

/-- **In diagonal coordinates the coreflection of a root is a transposition.** If the coroot
of `j` has coordinates `e_a − e_b`, then the coreflection of `j` acts on coordinates as the
transposition of `a` and `b`. -/
theorem coreflection_apply (hd : IsDiagonalCoordinates p e)
    (j : p.rootIndex) {a b : Fin r} (hab : a ≠ b)
    (hj : e (p.rootDatum.coroot j) = Pi.single a 1 - Pi.single b 1)
    (y : cocharacterLattice p.torus) :
    e (p.rootDatum.coreflection j y) = e y ∘ Equiv.swap a b := by
  obtain ⟨a', b', hab', hcor, hroot⟩ := hd.2.1 j
  obtain ⟨rfl, rfl⟩ := single_sub_single_injective hab (hcor.symm.trans hj)
  rw [RootPairing.coreflection_apply, map_sub, map_zsmul, hroot, hcor]
  funext i
  rcases eq_or_ne i a' with rfl | hia
  · simp [hab']
  · rcases eq_or_ne i b' with rfl | hib
    · simp [hia]
    · simp [Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib]

end Langlands.GroupScheme.GeneralLinear.IsDiagonalCoordinates

namespace Langlands.Covering.BrylinskiDeligne

open KazhdanPattersonFormProof

variable {k : Type u} [Field k] {r : ℕ}
  {p : SplitPinning (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k))}
  {e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)}

/-- **Every Kazhdan–Patterson form is Weyl-invariant.** In diagonal coordinates `e`, the form
`y ↦ Dual.kazhdanPattersonForm r c (e y)` is invariant under the Weyl group: every coreflection
permutes the coordinates, and `Dual.kazhdanPattersonForm_comp_perm` applies. -/
theorem isWeylInvariant_kazhdanPattersonForm_comp
    (hd : GeneralLinear.IsDiagonalCoordinates p e) (c : ℤ) :
    IsWeylInvariant p
      ((Dual.kazhdanPattersonForm r c).comp
        (e.toIntLinearEquiv : cocharacterLattice p.torus →ₗ[ℤ] (Fin r → ℤ))) := by
  rw [isWeylInvariant_iff_coreflection]
  intro j y
  obtain ⟨a, b, hab, hcor, -⟩ := hd.2.1 j
  simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe, AddEquiv.coe_toIntLinearEquiv]
  rw [hd.coreflection_apply j hab hcor y, Dual.kazhdanPattersonForm_comp_perm]

/-- **A Weyl-invariant form with value `-1` at the coroots is a Kazhdan–Patterson form.** In
diagonal coordinates `e`, the transported form `Q ∘ e⁻¹` takes one value `c` at all basis vectors
`e_a` (Weyl invariance under transpositions) and the value `-1` at every `e_a − e_b`, so it is
`Dual.kazhdanPattersonForm r c` by `KazhdanPattersonFormProof.quadraticForm_ext_single`. -/
theorem exists_eq_kazhdanPattersonForm_of_coroot
    (hd : GeneralLinear.IsDiagonalCoordinates p e) (Q : WeylInvariantQuadraticForm p)
    (hQ : ∀ j : p.rootIndex, Q.form (p.rootDatum.coroot j) = -1) :
    ∃ c : ℤ, ∀ y, Q.form y = Dual.kazhdanPattersonForm r c (e y) := by
  let q' : QuadraticForm ℤ (Fin r → ℤ) :=
    Q.form.comp (e.symm.toIntLinearEquiv : (Fin r → ℤ) →ₗ[ℤ] cocharacterLattice p.torus)
  have hq' : ∀ z, q' z = Q.form (e.symm z) := fun z => rfl
  have hdiff : ∀ a b : Fin r, a ≠ b → q' (Pi.single a 1 - Pi.single b 1) = -1 := by
    intro a b hab
    obtain ⟨j, hj⟩ := hd.2.2 a b hab
    rw [hq', ← hj, AddEquiv.symm_apply_apply, hQ j]
  have hswap : ∀ a b : Fin r, q' (Pi.single a 1) = q' (Pi.single b 1) := by
    intro a b
    rcases eq_or_ne a b with rfl | hab
    · rfl
    obtain ⟨j, hj⟩ := hd.2.2 a b hab
    have hw := (isWeylInvariant_iff_coreflection p Q.form).1 Q.weyl_invariant j
      (e.symm (Pi.single a 1))
    have hc := hd.coreflection_apply j hab hj (e.symm (Pi.single a 1))
    rw [AddEquiv.apply_symm_apply, single_comp_swap] at hc
    rw [hq', hq', ← hc, AddEquiv.symm_apply_apply, hw]
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨i₀⟩⟩
  · refine ⟨0, fun y => ?_⟩
    have hy : y = 0 := e.injective (Subsingleton.elim _ _)
    subst hy
    simp
  · refine ⟨q' (Pi.single i₀ 1), fun y => ?_⟩
    have hq'eq : q' = Dual.kazhdanPattersonForm r (q' (Pi.single i₀ 1)) := by
      refine quadraticForm_ext_single _ _ (fun a => ?_) (fun a b hab => ?_)
      · rw [kazhdanPattersonForm_single, hswap a i₀]
      · rw [hdiff a b hab, Dual.kazhdanPattersonForm_single_sub_single hab]
    rw [← hq'eq, hq', AddEquiv.symm_apply_apply]

/-- **`KazhdanPattersonFormStatement` holds.** For a split pinning of `GL_r` in diagonal
coordinates `e`, every `y ↦ Dual.kazhdanPattersonForm r c (e y)` is a Weyl-invariant form, and a
Weyl-invariant form takes the value `-1` at every coroot exactly when it is one of these. -/
theorem kazhdanPattersonFormStatement_holds : KazhdanPattersonFormStatement.{u} := by
  intro k _ r p e hd
  refine ⟨fun c => ⟨⟨_, isWeylInvariant_kazhdanPattersonForm_comp hd c⟩, fun y => rfl⟩,
    fun Q => ⟨exists_eq_kazhdanPattersonForm_of_coroot hd Q, ?_⟩⟩
  rintro ⟨c, hc⟩ j
  obtain ⟨a, b, hab, hcor, -⟩ := hd.2.1 j
  rw [hc, hcor, Dual.kazhdanPattersonForm_single_sub_single hab]

end Langlands.Covering.BrylinskiDeligne
