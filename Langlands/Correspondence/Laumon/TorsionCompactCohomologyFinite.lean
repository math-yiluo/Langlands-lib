import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare

/-!
# Finiteness of compactly supported cohomology with finite field coefficients

For a scheme `Y` locally of finite type over a field `k` admitting a compactification, a finite
field `Λ` of characteristic different from that of `k`, and a constructible étale sheaf `G` of
`Λ`-modules on `Y`, the groups `H^i_c(Y_k̄, G)` of `torsionCompactCohomology` are
finite-dimensional and vanish outside a finite range of degrees.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ]

/-- The characteristic of a finite field `Λ` is nonzero in a field `k` of different
characteristic. -/
theorem natCast_ringChar_ne_zero_of_ringChar_ne {k : Type*} [Field k]
    (h : ringChar Λ ≠ ringChar k) : ((ringChar Λ : ℕ) : k) ≠ 0 := by
  have hp : (ringChar Λ).Prime :=
    (CharP.char_is_prime_or_zero Λ (ringChar Λ)).resolve_right
      (CharP.char_ne_zero_of_finite Λ (ringChar Λ))
  intro h0
  rw [ringChar.spec] at h0
  rcases (Nat.dvd_prime hp).1 h0 with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · exact h h1.symm

/-- A finite field `Λ` of characteristic different from that of a field `k` has invertible
exponent on `Spec k`: its characteristic is a unit of `k`. -/
theorem hasInvertibleExponent_spec_of_ringChar_ne {k : Type u} [Field k]
    (h : ringChar Λ ≠ ringChar k) : HasInvertibleExponent Λ (Spec (.of k)) := by
  have hp : (ringChar Λ).Prime :=
    (CharP.char_is_prime_or_zero Λ (ringChar Λ)).resolve_right
      (CharP.char_ne_zero_of_finite Λ (ringChar Λ))
  refine ⟨ringChar Λ, hp.pos, ringChar.Nat.cast_ringChar, ?_⟩
  have hu : IsUnit ((ringChar Λ : ℕ) : k) :=
    (natCast_ringChar_ne_zero_of_ringChar_ne Λ h).isUnit
  simpa using hu.map (Scheme.ΓSpecIso (.of k)).inv.hom

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [HasCompactification f]

omit [Finite Λ] [HasCompactification f] in
/-- The pullback of a constructible sheaf `G` of modules over a finite field to the geometric
fibre, placed in degree `0`, lies in `D^b_{ctf}`. -/
theorem boundedConstructibleFiniteTor_singleFunctor_upperStar_geometricFiberProj
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [Scheme.IsConstructibleSheaf G] :
    Etale.DerivedCategory.boundedConstructibleFiniteTor Λ f.geometricFiber
      ((DerivedCategory.singleFunctor _ 0).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).obj G)) := by
  have : Scheme.IsConstructibleSheaf
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).obj G) :=
    Scheme.IsConstructibleSheaf.upperStar _ _
  have hb := Etale.DerivedCategory.boundedConstructible_singleFunctor_obj
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).obj G) 0
  exact ⟨hb, Etale.DerivedCategory.finiteTorAmplitude_of_boundedConstructible_of_field Λ _ hb⟩

variable [LocallyOfFiniteType f]

/-- **Finiteness of `H^i_c` with finite field coefficients.** For `Y` locally of finite type over
a field `k`, with a compactification, a finite field `Λ` of characteristic different from that
of `k` and a constructible sheaf `G` of `Λ`-modules on `Y`, every `H^i_c(Y_k̄, G)` is
finite-dimensional over `Λ`. -/
theorem finiteDimensional_torsionCompactCohomology (h : ringChar Λ ≠ ringChar k)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [Scheme.IsConstructibleSheaf G] (i : ℤ) :
    FiniteDimensional Λ (torsionCompactCohomology Λ f G i) := by
  have := hasInvertibleExponent_spec_of_ringChar_ne Λ h
  have : HasInvertibleExponent Λ f.geometricFiber :=
    HasInvertibleExponent.of_hom (f.geometricFiberProj ≫ f)
  exact Etale.finite_compactlySupportedCohomology Λ f.geometricFiberToAlgebraicClosure _
    (boundedConstructibleFiniteTor_singleFunctor_upperStar_geometricFiberProj Λ f G) i

/-- **Bounded degrees of `H^i_c` with finite field coefficients.** In the situation of
`finiteDimensional_torsionCompactCohomology`, only finitely many `H^i_c(Y_k̄, G)` are nonzero. -/
theorem finite_support_finrank_torsionCompactCohomology (h : ringChar Λ ≠ ringChar k)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [Scheme.IsConstructibleSheaf G] :
    (Function.support fun i : ℤ ↦ Module.finrank Λ (torsionCompactCohomology Λ f G i)).Finite := by
  have := hasInvertibleExponent_spec_of_ringChar_ne Λ h
  have : HasInvertibleExponent Λ f.geometricFiber :=
    HasInvertibleExponent.of_hom (f.geometricFiberProj ≫ f)
  obtain ⟨a, b, hab⟩ := Etale.isZero_compactlySupportedCohomology_of_lt Λ
    f.geometricFiberToAlgebraicClosure _
    (boundedConstructibleFiniteTor_singleFunctor_upperStar_geometricFiberProj Λ f G)
  refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
  by_contra hni
  apply hi
  have hz : IsZero (torsionCompactCohomology Λ f G i) := by
    refine hab i ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at hni
    exact hni
  have : Subsingleton (torsionCompactCohomology Λ f G i) :=
    ModuleCat.isZero_iff_subsingleton.1 hz
  exact Module.finrank_zero_of_subsingleton

end Langlands.Henniart.Laumon
