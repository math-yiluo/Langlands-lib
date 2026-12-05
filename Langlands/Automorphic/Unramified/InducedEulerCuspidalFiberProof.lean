import Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.WeakInductionOrbitRestriction

/-! # Cuspidal classes with the same induced Euler polynomials are Galois conjugate

Proof of `InducedEulerCuspidalFiberStatement` (Henniart–Herb 1995, Lemma 8.11, for an
arbitrary finite Galois extension `E/F`). The two Galois orbits `{T^g}` and `{T'^g}` are
compared as finite families of cuspidal classes over `E`: at a place `w` of `E` above a good
place `v` of `F`, the Euler polynomial of the orbit sum is the `N`th power of the product of the
Euler polynomials at the places above `v`, where `N` is the order of the stabilizer of `w`, and
that product is recovered from the induced Euler polynomial by undoing the substitution
`X ↦ X ^ f(w|v)`. Euler constituent recovery (`cuspidalSpectralRigidity`) then matches the two
orbits, and the term of the identity element gives the conjugating automorphism.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uW

namespace Langlands.Automorphic.Unramified

open Langlands.Unramified Langlands.Global Langlands.Global.AdelicFunctoriality
open Polynomial NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField Pointwise

section Places

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E]

omit [NumberField F] [IsGalois F E] in
private theorem placeOrbit_mul_eq {v : Global.FinitePlace F} (w : FinitePlacesAbove E v)
    (σ τ : E ≃ₐ[F] E) : placeOrbit w (σ * τ) = placeOrbit (placeOrbit w σ) τ := by
  apply Subtype.ext
  change finitePlaceEquiv (τ.toRingEquiv.trans σ.toRingEquiv) w.1 =
    finitePlaceEquiv τ.toRingEquiv (finitePlaceEquiv σ.toRingEquiv w.1)
  rw [finitePlaceEquiv_trans]
  rfl

omit [NumberField F] [IsGalois F E] in
private theorem placeOrbit_one_eq {v : Global.FinitePlace F} (w : FinitePlacesAbove E v) :
    placeOrbit w (1 : E ≃ₐ[F] E) = w := by
  apply Subtype.ext
  change finitePlaceEquiv (RingEquiv.refl E) w.1 = w.1
  rw [finitePlaceEquiv_refl]
  rfl

/-- `Gal(E/F)` acts transitively on the places of `E` above `v`. -/
private theorem placeOrbit_surjective_of_isGalois {v : Global.FinitePlace F}
    (w : FinitePlacesAbove E v) : Function.Surjective (placeOrbit w) := by
  intro q
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 E) (E ≃ₐ[F] E)
    q.1.asIdeal w.1.asIdeal
    ((Ideal.LiesOver.over (P := q.1.asIdeal) (p := v.asIdeal)).symm.trans
      (Ideal.LiesOver.over (P := w.1.asIdeal) (p := v.asIdeal)))
  refine ⟨σ, Subtype.ext (HeightOneSpectrum.ext ?_)⟩
  change (finitePlaceEquiv σ.toRingEquiv w.1).asIdeal = q.1.asIdeal
  rw [finitePlaceEquiv_asIdeal, hσ]
  ext x
  rw [Ideal.mem_comap]
  exact Ideal.smul_mem_pointwise_smul_iff

/-- All places of `E` above `v` have the same residue degree. -/
private theorem inertiaDeg_eq_of_isGalois {v : Global.FinitePlace F} (w q : FinitePlacesAbove E v) :
    q.1.asIdeal.inertiaDeg (𝓞 F) = w.1.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨σ, rfl⟩ := placeOrbit_surjective_of_isGalois w q
  exact HeckeCharacter.inertiaDeg_finitePlaceEquiv_algEquiv σ v w.1

open Classical in
/-- The orbit map `σ ↦ σ⁻¹ w` meets every place above `v` equally often, namely as often as
the stabilizer of `w` has elements. -/
private theorem prod_placeOrbit {M : Type*} [CommMonoid M] {v : Global.FinitePlace F}
    (w : FinitePlacesAbove E v) (a : FinitePlacesAbove E v → M) :
    ∏ σ : E ≃ₐ[F] E, a (placeOrbit w σ) =
      (∏ q, a q) ^ (Finset.univ.filter fun σ : E ≃ₐ[F] E => placeOrbit w σ = w).card := by
  classical
  have hcard (q : FinitePlacesAbove E v) :
      (Finset.univ.filter fun σ : E ≃ₐ[F] E => placeOrbit w σ = q).card =
        (Finset.univ.filter fun σ : E ≃ₐ[F] E => placeOrbit w σ = w).card := by
    obtain ⟨g, hg⟩ := placeOrbit_surjective_of_isGalois w q
    refine Finset.card_nbij' (fun σ => σ * g⁻¹) (fun σ => σ * g) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hσ ⊢
      rw [placeOrbit_mul_eq, hσ, ← hg, ← placeOrbit_mul_eq, mul_inv_cancel]
      exact placeOrbit_one_eq w
    · intro σ hσ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hσ ⊢
      rw [placeOrbit_mul_eq, hσ]
      exact hg
    · intro σ _
      simp
    · intro σ _
      simp
  rw [← Finset.prod_pow]
  calc
    ∏ σ : E ≃ₐ[F] E, a (placeOrbit w σ) =
        ∏ q : FinitePlacesAbove E v,
          ∏ σ ∈ Finset.univ.filter (fun σ => placeOrbit w σ = q), a (placeOrbit w σ) :=
      (Finset.prod_fiberwise_of_maps_to (g := placeOrbit w)
        (fun _ _ => Finset.mem_univ _) (fun σ => a (placeOrbit w σ))).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [Finset.prod_congr rfl fun σ hσ => congrArg a (Finset.mem_filter.mp hσ).2,
        Finset.prod_const, hcard q]

/-- Equal induced Euler polynomials at `v` give equal products of the Euler polynomials at
the places above `v`: all residue degrees above `v` are equal, and substituting `X ^ f` for
`X` is injective. -/
private theorem prod_eulerPolynomial_eq_of_inducedEulerPolynomial_eq {m m' : ℕ}
    (t : SpectralSystem (Global.FinitePlace E) m) (t' : SpectralSystem (Global.FinitePlace E) m')
    {v : Global.FinitePlace F} (w : FinitePlacesAbove E v)
    (h : ∀ q : FinitePlacesAbove E v, q.1 ∉ t.exceptional)
    (h' : ∀ q : FinitePlacesAbove E v, q.1 ∉ t'.exceptional)
    (heq : SpectralSystem.inducedEulerPolynomial t v h =
      SpectralSystem.inducedEulerPolynomial t' v h') :
    ∏ q : FinitePlacesAbove E v, t.eulerPolynomial q.1 (h q) =
      ∏ q : FinitePlacesAbove E v, t'.eulerPolynomial q.1 (h' q) := by
  apply expand_injective (R := ℂ) (w.1.asIdeal.inertiaDeg_pos (𝓞 F))
  rw [map_prod, map_prod]
  unfold SpectralSystem.inducedEulerPolynomial at heq
  simp only [inertiaDeg_eq_of_isGalois w, ← expand_eq_comp_X_pow] at heq
  exact heq

end Places

/-- **Henniart–Herb 1995, Lemma 8.11**, for an arbitrary finite Galois extension `E/F`:
cuspidal classes over `E` whose induced Euler polynomials agree at almost every finite place
of `F` are conjugate under `Gal(E/F)`. -/
theorem inducedEulerCuspidalFiber : InducedEulerCuspidalFiberStatement.{uF, uE, uW} := by
  intro F E _ _ _ _ _ _ _ q T T' P P' hEuler
  classical
  let k := Fintype.card (E ≃ₐ[F] E)
  let e : Fin k ≃ (E ≃ₐ[F] E) := (Fintype.equivFin _).symm
  -- The two Galois orbits, with the pulled-back spectral systems.
  let c : Fin k → PositiveRankCuspidalClass E := fun i =>
    PositiveRankCuspidalClass.ofFixedRank
      (CuspidalOperatorRealization.IsoClass.galoisConj (e i) T.isoClass)
  let d : Fin k → PositiveRankCuspidalClass E := fun i =>
    PositiveRankCuspidalClass.ofFixedRank
      (CuspidalOperatorRealization.IsoClass.galoisConj (e i) T'.isoClass)
  let s : ∀ i, SpectralSystem (Global.FinitePlace E) (c i).rank := fun i =>
    (P.arithmeticComap (e i).toRingEquiv.symm).spectralSystem
  let t : ∀ i, SpectralSystem (Global.FinitePlace E) (d i).rank := fun i =>
    (P'.arithmeticComap (e i).toRingEquiv.symm).spectralSystem
  have hs : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{uE, uW} (c i) (s i) := fun i =>
    ⟨_, P.arithmeticComap (e i).toRingEquiv.symm, rfl, rfl⟩
  have ht : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{uE, uW} (d i) (t i) := fun i =>
    ⟨_, P'.arithmeticComap (e i).toRingEquiv.symm, rfl, rfl⟩
  -- The orbit sums have the same Euler polynomials at almost every place of `E`.
  have hsame :
      (SpectralSystem.finiteSum s).SameEulerPolynomials (SpectralSystem.finiteSum t) := by
    rw [SpectralSystem.finiteSum_sameEulerPolynomials_iff]
    filter_upwards [(tendsto_under_cofinite (K := F) (L := E)).eventually hEuler] with w hw
    intro hs₀ ht₀
    obtain ⟨h, h', heq⟩ := hw
    let w₀ : FinitePlacesAbove E (w.under (𝓞 F)) := ⟨w, inferInstance⟩
    have hprod := prod_eulerPolynomial_eq_of_inducedEulerPolynomial_eq
      P.spectralSystem P'.spectralSystem w₀ h h' heq
    calc
      ∏ i, (s i).eulerPolynomial w (SpectralSystem.not_mem_exceptional s w hs₀ i) =
          ∏ i, P.spectralSystem.eulerPolynomial (placeOrbit w₀ (e i)).1
            (h (placeOrbit w₀ (e i))) :=
        Finset.prod_congr rfl fun i _ => rfl
      _ = ∏ σ : E ≃ₐ[F] E, P.spectralSystem.eulerPolynomial (placeOrbit w₀ σ).1
            (h (placeOrbit w₀ σ)) :=
        e.prod_comp fun σ => P.spectralSystem.eulerPolynomial (placeOrbit w₀ σ).1
          (h (placeOrbit w₀ σ))
      _ = (∏ x, P.spectralSystem.eulerPolynomial x.1 (h x)) ^
            (Finset.univ.filter fun σ : E ≃ₐ[F] E => placeOrbit w₀ σ = w₀).card :=
        prod_placeOrbit w₀ fun x => P.spectralSystem.eulerPolynomial x.1 (h x)
      _ = (∏ x, P'.spectralSystem.eulerPolynomial x.1 (h' x)) ^
            (Finset.univ.filter fun σ : E ≃ₐ[F] E => placeOrbit w₀ σ = w₀).card := by
        rw [hprod]
      _ = ∏ σ : E ≃ₐ[F] E, P'.spectralSystem.eulerPolynomial (placeOrbit w₀ σ).1
            (h' (placeOrbit w₀ σ)) :=
        (prod_placeOrbit w₀ fun x => P'.spectralSystem.eulerPolynomial x.1 (h' x)).symm
      _ = ∏ i, P'.spectralSystem.eulerPolynomial (placeOrbit w₀ (e i)).1
            (h' (placeOrbit w₀ (e i))) :=
        (e.prod_comp fun σ => P'.spectralSystem.eulerPolynomial (placeOrbit w₀ σ).1
          (h' (placeOrbit w₀ σ))).symm
      _ = ∏ i, (t i).eulerPolynomial w (SpectralSystem.not_mem_exceptional t w ht₀ i) :=
        Finset.prod_congr rfl fun i _ => rfl
  -- Euler constituent recovery matches the two orbits.
  obtain ⟨π, hπ⟩ := (cuspidalSpectralRigidity.{uE, uW}).2.2 E k k c d s t hs ht hsame
  let i₀ : Fin k := e.symm 1
  have h₀ : CuspidalOperatorRealization.IsoClass.galoisConj (e i₀) T.isoClass =
      CuspidalOperatorRealization.IsoClass.galoisConj (e (π i₀)) T'.isoClass :=
    PositiveRankCuspidalClass.ofFixedRank_injective q (hπ i₀)
  rw [show e i₀ = 1 from e.apply_symm_apply 1,
    CuspidalOperatorRealization.IsoClass.galoisConj_one] at h₀
  refine ⟨(e (π i₀))⁻¹, ?_⟩
  rw [CuspidalOperatorRealization.IsoClass.isGaloisConjugate_iff, h₀,
    ← CuspidalOperatorRealization.IsoClass.galoisConj_mul, inv_mul_cancel,
    CuspidalOperatorRealization.IsoClass.galoisConj_one]

end Langlands.Automorphic.Unramified
