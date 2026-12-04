import Langlands.AbelianScheme.RegularModel.CartierTwistCohomology
import Langlands.AbelianScheme.RegularModel.IntegralCurveProjectiveLine
import WeilConjectures.AlgebraicGeometry.Modules.VeryAmple
import WeilConjectures.AlgebraicGeometry.Seesaw

/-! # The ample twist used to contract a curve -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- From a very ample bundle over a noetherian affine base one can choose a
very ample power with vanishing first cohomology. -/
theorem exists_isVeryAmple_subsingleton_H_one {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) (A : X.Modules) (hA : IsVeryAmple p A) :
    ∃ B : X.Modules, IsVeryAmple p B ∧ Subsingleton (B.H 1) := by
  obtain ⟨m, i, hfin, hclosed, hi, ⟨e⟩⟩ := hA
  let O : X.Modules := 𝟙_ X.Modules
  have : O.IsInvertible := inferInstance
  have := IsInvertible.isQuasicoherent O
  have := IsInvertible.isFinitePresentation O
  obtain ⟨d, hv⟩ := exists_subsingleton_H_tensor_twist_of_isNoetherianRing R i O
  let n : ℕ := d.toNat + 1
  have hn : 0 < n := Nat.succ_pos _
  have hvn : d ≤ (n : ℤ) := by dsimp [n]; omega
  have := hv (n : ℤ) hvn 1 Nat.one_pos
  have hvan : Subsingleton ((ProjectiveSpace.twistRestrict i (n : ℤ)).H 1) :=
    subsingleton_H_of_iso (λ_ _) 1
  let L := ProjectiveSpace.twist m (Spec (.of R)) 1
  obtain ⟨e₁⟩ := nonempty_pullback_tensorPow_iso i L n
  obtain ⟨e₂⟩ := ProjectiveSpace.nonempty_tensorPow_twist_one_iso m (Spec (.of R)) n
  have epow (t : ℕ) : Nonempty (A.tensorPow t ≅ (ProjectiveSpace.twistRestrict i 1).tensorPow t) := by
    induction t with
    | zero => exact ⟨Iso.refl _⟩
    | succ t ih => exact ⟨e.symm ⊗ᵢ ih.some⟩
  let eB : A.tensorPow n ≅ ProjectiveSpace.twistRestrict i (n : ℤ) :=
    (epow n).some ≪≫ e₁.symm ≪≫ (pullback i).mapIso e₂
  have hA' : IsVeryAmple p A := ⟨m, i, hfin, hclosed, hi, ⟨e⟩⟩
  exact ⟨A.tensorPow n, hA'.tensorPow hn, subsingleton_H_of_iso eB.symm 1⟩

/-- Let \(E\) be the Cartier divisor defined by \(J\). If its normal line has
degree minus one over the constants, a twist of a bundle of degree \(d>0\)
on \(E\) by \(dE\) has trivial restriction to \(E\).
If the initial bundle has vanishing first cohomology, then the ideal twist
of this degree-zero bundle has vanishing first cohomology as well. -/
theorem twist_for_contraction {k : Type u} [Field k] {X : Scheme.{u}}
    (J : X.IdealSheafData) (hJ : J.IsInvertible) [IsIntegral J.subscheme]
    [J.subscheme.Over (Spec (.of k))] [IsProper (J.subscheme ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k J.subscheme]
    (hdim : topologicalKrullDim J.subscheme ≤ 1) (hg : J.subscheme.arithmeticGenus k = 0)
    (hN : ((pullback J.subschemeι).obj J.toModulesᵛ).degree k = -1)
    (A : X.Modules) [A.IsInvertible] [Subsingleton (A.H 1)]
    (d : ℕ) (hd : 0 < d) (hA : ((pullback J.subschemeι).obj A).degree k = d) :
    let M := J.toModulesᵛ.tensorPow d ⊗ A
    Nonempty ((pullback J.subschemeι).obj M ≅ 𝟙_ J.subscheme.Modules) ∧
      Subsingleton ((J.toModules ⊗ M).H 1) := by
  have := hJ.isInvertible_dual_toModules
  let j := J.subschemeι
  let N := (pullback j).obj J.toModulesᵛ
  have hdegree (m : ℕ) :
      ((pullback j).obj (J.toModulesᵛ.tensorPow m ⊗ A)).degree k = (d : ℤ) - m := by
    obtain ⟨e₁⟩ := nonempty_pullback_tensorObj_iso j (J.toModulesᵛ.tensorPow m) A
    obtain ⟨e₂⟩ := nonempty_pullback_tensorPow_iso j J.toModulesᵛ m
    rw [degree_congr k (e₁ ≪≫ whiskerRightIso e₂ _), degree_tensorObj, degree_tensorPow, hN, hA]
    ring
  let M := J.toModulesᵛ.tensorPow d ⊗ A
  have hM : ((pullback j).obj M).degree k = 0 := by
    rw [show ((pullback j).obj M).degree k = (d : ℤ) - d from hdegree d, sub_self]
  refine ⟨nonempty_iso_unit_of_genus_zero_degree_zero hdim hg _ hM, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hstep (i : ℕ) (_ : 0 < i) (hi : i ≤ n) :
      Subsingleton (((pullback J.subschemeι).obj (J.toModulesᵛ.tensorPow i ⊗ A)).H 1) := by
    let G := (pullback J.subschemeι).obj (J.toModulesᵛ.tensorPow i ⊗ A)
    have hdeg : 2 * (J.subscheme.arithmeticGenus k : ℤ) - 1 ≤ G.degree k := by
      rw [hg, show G.degree k = ((n + 1 : ℕ) : ℤ) - i from hdegree i]
      omega
    have := IsInvertible.isFinitePresentation G
    have := finiteDimensional_H_of_isProper (k := k) G 1
    exact Module.finrank_zero_iff.mp (finrankH_one_eq_zero_of_degree G hdeg)
  have := subsingleton_H_one_cartierTwistPowers J hJ A n hstep
  exact subsingleton_H_of_iso (cartierTwistCancel J hJ A n).symm 1

end Langlands.AbelianScheme
