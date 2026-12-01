import Langlands.Automorphic.Unramified.IsobaricWeilAssociation
import Langlands.Weil.Representation.DirectSum
import Langlands.LocalFactor.WeilDeligneEulerSum

/-! # Weak association of finite direct sums of relative Weil representations -/

noncomputable section

set_option autoImplicit false

universe u uG uV uP

namespace Langlands.FiniteRepresentation

/-- The Euler polynomial `det(1 - X g)` on a finite direct sum is the product of the Euler
polynomials on the summands. -/
theorem eulerPolynomial_directSum_representation {G : Type uG} [Monoid G] {k : ℕ}
    (A : Fin k → FiniteRepresentation.{0, uG, uV} ℂ G) (g : G) :
    LocalFactor.eulerPolynomial ((directSum A).representation g) =
      ∏ i, LocalFactor.eulerPolynomial ((A i).representation g) := by
  classical
  let e := DirectSum.linearEquivFunOnFintype (R := ℂ) (ι := Fin k)
    (M := fun i => ((A i : FiniteRepresentation.{0, uG, uV} ℂ G) : Type uV))
  have hconj : e.conj ((directSum A).representation g) =
      LinearMap.pi fun i => (A i).representation g ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext
    intro x
    funext i
    have hx : (e.symm x) i = x i := congrFun (e.apply_symm_apply x) i
    change (A i).representation g ((e.symm x) i) = (A i).representation g (x i)
    rw [hx]
  have h := LocalFactor.eulerPolynomial_conj e ((directSum A).representation g)
  rw [hconj, LocalFactor.eulerPolynomial_pi] at h
  exact h.symm

/-- A finite direct sum of continuous representations is continuous. -/
theorem isContinuous_directSum {G : Type uG} [Group G] [TopologicalSpace G] {k : ℕ}
    {A : Fin k → FiniteRepresentation.{0, uG, uV} ℂ G} (hA : ∀ i, (A i).IsContinuous) :
    (directSum A).IsContinuous := by
  classical
  let _ : ∀ i, TopologicalSpace (Module.End ℂ (A i)) := fun i => moduleTopology ℂ _
  have _ : ∀ i, IsModuleTopology ℂ (Module.End ℂ (A i)) := fun i => ⟨rfl⟩
  let _ : TopologicalSpace (Module.End ℂ (directSum A)) := moduleTopology ℂ _
  have _ : IsModuleTopology ℂ (Module.End ℂ (directSum A)) := ⟨rfl⟩
  have _ : ContinuousAdd (Module.End ℂ (directSum A)) := IsModuleTopology.toContinuousAdd ℂ _
  let Φ : (∀ i, Module.End ℂ (A i)) →ₗ[ℂ] Module.End ℂ (directSum A) :=
    { toFun := fun f => DirectSum.lmap f
      map_add' := fun f f' => by
        apply LinearMap.ext
        intro x
        apply DFinsupp.ext
        intro i
        simp only [DirectSum.lmap_apply]
        rfl
      map_smul' := fun a f => by
        apply LinearMap.ext
        intro x
        apply DFinsupp.ext
        intro i
        simp only [DirectSum.lmap_apply]
        rfl }
  have hΦ : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ
  have hpi : Continuous fun g : G => fun i => (A i).representation g := continuous_pi hA
  change Continuous fun g => (directSum A).representation g
  exact hΦ.comp hpi

end Langlands.FiniteRepresentation

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global Langlands.Automorphic Langlands.Unramified

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E] {c : FundamentalClass.ClassFamily.{u}}

/-- Weak association is preserved by transporting the spectral system along an equality of
ranks. -/
theorem IsWeaklyAssociated.cast {n m : ℕ} (h : n = m)
    {S : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)}
    {s : SpectralSystem (FinitePlace F) n} (hS : IsWeaklyAssociated S s) :
    IsWeaklyAssociated S (h ▸ s) := by
  subst h
  exact hS

/-- If each summand of a nonempty finite family is weakly associated with a spectral system,
the direct sum is weakly associated with their numerical direct sum. -/
theorem IsWeaklyAssociated.directSum {k : ℕ} [NeZero k] {n : Fin k → ℕ}
    {A : Fin k → FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)}
    {s : ∀ i, SpectralSystem (FinitePlace F) (n i)}
    (hA : ∀ i, IsWeaklyAssociated (A i) (s i)) :
    IsWeaklyAssociated (FiniteRepresentation.directSum A) (SpectralSystem.finiteSum s) := by
  classical
  refine ⟨FiniteRepresentation.isContinuous_directSum fun i => (hA i).1, ?_, ?_⟩
  · rw [FiniteRepresentation.rank_directSum]
    exact Finset.sum_congr rfl fun i _ => (hA i).2.1
  · have hall : ∀ᶠ v in Filter.cofinite, ∀ i, ∃ hs : v ∉ (s i).exceptional,
        IsUnramifiedMatchAt (A i) v ((s i).eulerPolynomial v hs) :=
      Filter.eventually_all.mpr fun i => (hA i).2.2
    filter_upwards [hall] with v hv
    choose hs hm using hv
    have hv : v ∉ (SpectralSystem.finiteSum s).exceptional := by
      intro hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hmem
      exact hs i hi
    refine ⟨hv, fun w => ⟨((hm 0) w).1, fun e ι hι => ⟨?_, ?_⟩⟩⟩
    · intro x
      change (FiniteRepresentation.directSum A).representation (ι x) = 1
      rw [FiniteRepresentation.directSum_representation]
      have h1 : ∀ i, (A i).representation (ι x) = 1 := fun i => ((hm i) w).2 e ι hι |>.1 x
      simp only [h1]
      exact DirectSum.lmap_id
    · rw [localEulerPolynomial, SpectralSystem.finiteSum_eulerPolynomial s v hv]
      change LocalFactor.eulerPolynomial ((FiniteRepresentation.directSum A).representation
        (ι (Weil.Local.localGeometricFrobenius _))) = _
      rw [FiniteRepresentation.eulerPolynomial_directSum_representation]
      exact Finset.prod_congr rfl fun i _ => ((hm i) w).2 e ι hι |>.2

variable [CompactSpace (AdeleQuotient F)]

/-- If each summand of a nonempty finite family is weakly associated with a cuspidal class,
the direct sum is weakly associated with the isobaric data of these classes. -/
theorem isWeaklyAssociatedIsobaric_directSum {k : ℕ} [NeZero k]
    (π : Fin k → PositiveRankCuspidalClass F)
    (A : Fin k → FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E))
    (hA : ∀ i, IsWeaklyAssociatedClass.{u, uV, uP} (A i) (π i).2) :
    IsWeaklyAssociatedIsobaric.{u, uV, uP} (FiniteRepresentation.directSum A)
      (Finset.univ.val.map π) := by
  classical
  choose s hs hAs using hA
  have hrank : (∑ i, (π i).rank) = IsobaricData.rank (Finset.univ.val.map π) := by
    rw [IsobaricData.rank, Multiset.map_map]
    rfl
  have hsame : ∀ {m : ℕ} (h : (∑ i, (π i).rank) = m),
      (SpectralSystem.finiteSum s).SameEulerPolynomials (h ▸ SpectralSystem.finiteSum s) := by
    intro m h
    subst h
    exact SpectralSystem.sameEulerPolynomials_refl _
  exact ⟨hrank ▸ SpectralSystem.finiteSum s, ⟨k, π, rfl, s, hs, hsame hrank⟩,
    (IsWeaklyAssociated.directSum hAs).cast hrank⟩

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
