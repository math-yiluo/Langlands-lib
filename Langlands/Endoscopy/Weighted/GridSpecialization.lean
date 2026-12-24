import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! # Uniform specialization of constructible conditions -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open MvPolynomial PrimeSpectrum Topology

universe u v w a b

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

/-- The spectrum point determined by a map into a domain. -/
def kernelPoint [IsDomain B] (φ : A →+* B) : PrimeSpectrum A :=
  ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩

namespace GridSpecialization

variable {ι : Type v} {ξ : Type w}

theorem constructible [Finite ι] {S : Set (PrimeSpectrum (MvPolynomial ι A))} (hS : IsConstructible S) :
    ∃ q : ℕ, ∀ {K : Type u} [Field K] (φ : A →+* K) (T : Finset K), q < T.card →
      kernelPoint (MvPolynomial.map (σ := ι) φ) ∈ S →
      ∃ y : ι → K, (∀ i, y i ∈ T) ∧ kernelPoint (eval₂Hom φ y) ∈ S := by
  classical
  obtain ⟨D, rfl⟩ := exists_constructibleSetData_iff.mpr hS
  refine ⟨D.sup fun c => c.f.totalDegree, ?_⟩
  intro K _ φ T hq h
  obtain ⟨c, hc, hz, hn⟩ := Set.mem_iUnion₂.mp h
  rw [mem_zeroLocus] at hz hn
  rw [Set.singleton_subset_iff] at hn
  have hp : MvPolynomial.map φ c.f ≠ 0 := hn
  have hd (i : ι) : (MvPolynomial.map φ c.f).degreeOf i < T.card := by
    apply lt_of_le_of_lt (degreeOf_le_totalDegree _ _) _
    apply lt_of_le_of_lt (b := c.f.totalDegree) _ ((Finset.le_sup
      (f := fun c : BasicConstructibleSetData (MvPolynomial ι A) => c.f.totalDegree) hc).trans_lt hq)
    exact Finset.sup_mono (support_map_subset _ _)
  have he : ∃ y : ι → K, (∀ i, y i ∈ T) ∧ eval y (MvPolynomial.map φ c.f) ≠ 0 := by
    by_contra! h
    exact hp (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => T) hd h)
  obtain ⟨y, hy, hne⟩ := he
  refine ⟨y, hy, Set.mem_iUnion₂.mpr ⟨c, hc, ?_, ?_⟩⟩
  · rw [mem_zeroLocus]
    intro g hg
    have hgz : MvPolynomial.map φ g = 0 := hz hg
    change eval₂ φ y g = 0
    rw [eval₂_eq_eval_map, hgz, map_zero]
  · rw [mem_zeroLocus, Set.singleton_subset_iff]
    change eval₂ φ y c.f ≠ 0
    rwa [eval₂_eq_eval_map]

/-- The locus of parameters for which some prime in the auxiliary variables
contains the equations and avoids the inequation. -/
def badLocus (g : Set (MvPolynomial ξ (MvPolynomial ι A)))
    (f : MvPolynomial ξ (MvPolynomial ι A)) : Set (PrimeSpectrum (MvPolynomial ι A)) :=
  comap C '' (zeroLocus g \ zeroLocus {f})

theorem constructible_badLocus [Finite ξ] {g : Set (MvPolynomial ξ (MvPolynomial ι A))}
    (hg : g.Finite) (f : MvPolynomial ξ (MvPolynomial ι A)) :
    IsConstructible (badLocus g f) := by
  have hC : (C : MvPolynomial ι A →+* MvPolynomial ξ (MvPolynomial ι A)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  apply isConstructible_comap_image hC
  apply IsConstructible.sdiff
  · rw [← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl hg).isConstructible (isClosed_zeroLocus _).isOpen_compl
  · rw [← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl (Set.finite_singleton _)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl

/-- On the zero set of `g` after specialization by `η`, the polynomial `f` vanishes. -/
def Excludes (g : Set (MvPolynomial ξ B)) (f : MvPolynomial ξ B) (η : B →+* K) : Prop :=
  ∀ z : ξ → K, (∀ p ∈ g, eval₂Hom η z p = 0) → eval₂Hom η z f = 0

variable {R : Type a} [CommRing R]
  {g : Set (MvPolynomial ξ (MvPolynomial ι R))} {f : MvPolynomial ξ (MvPolynomial ι R)}

theorem excludes_of_good {η : MvPolynomial ι R →+* K}
    (h : kernelPoint η ∉ badLocus g f) {Ω : Type*} [Field Ω] (j : K →+* Ω) :
    Excludes g f (j.comp η) := by
  intro z hz
  by_contra hn
  apply h
  refine ⟨kernelPoint (eval₂Hom (j.comp η) z), ⟨?_, ?_⟩, ?_⟩
  · exact fun p hp => hz p hp
  · rw [mem_zeroLocus, Set.singleton_subset_iff]
    exact hn
  · apply PrimeSpectrum.ext
    apply Ideal.ext
    intro p
    change eval₂Hom (j.comp η) z (C p) = 0 ↔ η p = 0
    rw [eval₂Hom_C, RingHom.comp_apply, map_eq_zero_iff _ j.injective]

theorem good_of_generic (φ : R →+* K) (hφ : Function.Surjective φ)
    (h : ∀ (Ω : Type (max a v w)) [Field Ω] [Algebra K Ω] (Y : ι → Ω),
      AlgebraicIndependent K Y → Excludes g f ((aeval Y).toRingHom.comp (MvPolynomial.map φ))) :
    kernelPoint (MvPolynomial.map (σ := ι) φ) ∉ badLocus g f := by
  rintro ⟨P, ⟨hg, hf⟩, he⟩
  let Ω := P.asIdeal.ResidueField
  let ψ := algebraMap (MvPolynomial ξ (MvPolynomial ι R)) Ω
  let ρ : MvPolynomial ι R →+* Ω := ψ.comp C
  let m := MvPolynomial.map (σ := ι) φ
  have hm := MvPolynomial.map_surjective (σ := ι) φ hφ
  have hker : RingHom.ker m = RingHom.ker ρ := by
    apply Ideal.ext
    intro p
    change p ∈ (kernelPoint m).asIdeal ↔ ψ (C p) = 0
    rw [show kernelPoint m = comap C P from he.symm]
    exact (Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal) (x := C p)).symm
  let θ := m.liftOfSurjective hm ⟨ρ, hker.le⟩
  have hθ : θ.comp m = ρ := RingHom.liftOfSurjective_comp _ _ _
  have hi : Function.Injective θ := by
    apply (injective_iff_map_eq_zero θ).mpr
    intro p
    obtain ⟨p, rfl⟩ := hm p
    change θ (m p) = 0 → m p = 0
    rw [← RingHom.comp_apply, hθ]
    exact fun hp => (show p ∈ RingHom.ker m from hker.symm ▸ (show p ∈ RingHom.ker ρ from hp))
  let _ : Algebra K Ω := (θ.comp C).toAlgebra
  let Y : ι → Ω := fun i => θ (X i)
  have hY : (aeval (R := K) Y).toRingHom = θ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      rfl
    · intro i
      exact aeval_X Y i
  have hind : AlgebraicIndependent K Y := by
    change Function.Injective (aeval (R := K) Y).toRingHom
    rwa [hY]
  specialize h Ω Y hind
  rw [hY, hθ] at h
  let z : ξ → Ω := fun i => ψ (X i)
  have hz : eval₂Hom ρ z = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      exact eval₂Hom_C ρ z p
    · intro i
      exact eval₂Hom_X' ρ z i
  rw [mem_zeroLocus] at hg hf
  apply hf
  rw [Set.singleton_subset_iff]
  apply (Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal)).mp
  change ψ f = 0
  rw [← hz]
  apply h z
  intro p hp
  rw [hz]
  exact (Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal)).mpr (hg hp)

theorem specialize [Finite ι] [Finite ξ] (hg : g.Finite) (f : MvPolynomial ξ (MvPolynomial ι R)) :
    ∃ q : ℕ, ∀ {K : Type u} [Field K] (φ : R →+* K), Function.Surjective φ →
      ∀ T : Finset K, q < T.card →
      (∀ (Ω : Type (max a v w)) [Field Ω] [Algebra K Ω] (Y : ι → Ω),
        AlgebraicIndependent K Y → Excludes g f ((aeval Y).toRingHom.comp (MvPolynomial.map φ))) →
      ∃ y : ι → K, (∀ i, y i ∈ T) ∧
        ∀ (Ω : Type b) [Field Ω] (j : K →+* Ω), Excludes g f (j.comp (eval₂Hom φ y)) := by
  obtain ⟨q, hq⟩ := constructible.{u} (constructible_badLocus hg f).compl
  refine ⟨q, ?_⟩
  intro K _ φ hφ T hT h
  obtain ⟨y, hy, hn⟩ := hq φ T hT (good_of_generic φ hφ h)
  exact ⟨y, hy, fun _ _ j => excludes_of_good hn j⟩

end GridSpecialization
end Langlands.Endoscopy.Weighted
