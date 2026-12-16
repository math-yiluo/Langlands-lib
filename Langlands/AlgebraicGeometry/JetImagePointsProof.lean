import Langlands.AlgebraicGeometry.JetLoci
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Geometric points in polynomial images of finite jet spaces -/

open MvPolynomial Topology
open scoped TensorProduct

namespace Langlands.AffineJet

variable {k K J σ : Type*} [Field k] [Field K]

/-- The universal jet and hence the polynomial coordinates commute with base change. -/
private lemma map_jetPolynomials (N : ℕ) (f : J → MvPolynomial J (PowerSeries k))
    (φ : k →+* K) (a : J × Fin N) :
    MvPolynomial.map φ (jetPolynomials N f a) =
      jetPolynomials N (fun j => MvPolynomial.map (PowerSeries.map φ) (f j)) a := by
  have hu : (PowerSeries.map (MvPolynomial.map φ)) ∘
      (lift (N := N) (X : J × Fin N → MvPolynomial (J × Fin N) k)) = lift X := by
    funext j
    ext n
    simp only [Function.comp_apply, lift, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split <;> simp
  have hC : (MvPolynomial.map (σ := J × Fin N) φ).comp C = C.comp φ := by
    ext x
    simp
  unfold jetPolynomials truncate evalArc
  dsimp only
  rw [← PowerSeries.coeff_map, map_eval, hu, map_map, map_map,
    ← PowerSeries.map_comp, ← PowerSeries.map_comp, hC]

private lemma eval₂Hom_comp_jet (N : ℕ) (f : J → MvPolynomial J (PowerSeries k))
    (φ : k →+* K) (z : J × Fin N → K) :
    (eval₂Hom φ z).comp (aeval (jetPolynomials N f)).toRingHom =
      eval₂Hom φ (evalJet N (fun j => MvPolynomial.map (PowerSeries.map φ) (f j)) z) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro a
    simp [evalJet, ← map_jetPolynomials, eval_map]

universe u v

/-- Two field-valued points with the same kernel agree in a common extension. -/
private lemma common_field {A : Type*} [CommRing A] {E : Type u} {L : Type v}
    [Field E] [Field L] (a : A →+* E) (b : A →+* L) (h : RingHom.ker a = RingHom.ker b) :
    ∃ (D : Type (max u v)) (_ : Field D) (i : E →+* D) (j : L →+* D),
      i.comp a = j.comp b := by
  let p := RingHom.ker a
  have hp : p.IsPrime := RingHom.ker_isPrime a
  have ha : p.primeCompl ≤ (IsUnit.submonoid E).comap a := by
    intro x hx
    exact isUnit_iff_ne_zero.mpr fun hx' => hx (RingHom.mem_ker.mpr hx')
  have hb : p.primeCompl ≤ (IsUnit.submonoid L).comap b := by
    intro x hx
    exact isUnit_iff_ne_zero.mpr fun hx' => hx (h.ge (RingHom.mem_ker.mpr hx'))
  let : Algebra p.ResidueField E := (Ideal.ResidueField.lift p a le_rfl ha).toAlgebra
  let : Algebra p.ResidueField L := (Ideal.ResidueField.lift p b h.le hb).toAlgebra
  let i : E →ₐ[p.ResidueField] E ⊗[p.ResidueField] L := Algebra.TensorProduct.includeLeft
  let j : L →ₐ[p.ResidueField] E ⊗[p.ResidueField] L := Algebra.TensorProduct.includeRight
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (E ⊗[p.ResidueField] L)
  let π := Ideal.Quotient.mk m
  refine ⟨_, Ideal.Quotient.field m, π.comp i.toRingHom, π.comp j.toRingHom, ?_⟩
  apply RingHom.ext
  intro x
  change π (i (a x)) = π (j (b x))
  have e := (i.commutes (algebraMap A p.ResidueField x)).trans
    (j.commutes (algebraMap A p.ResidueField x)).symm
  change i (Ideal.ResidueField.lift p a le_rfl ha _) =
    j (Ideal.ResidueField.lift p b h.le hb _) at e
  rw [Ideal.ResidueField.lift_algebraMap, Ideal.ResidueField.lift_algebraMap] at e
  exact congrArg π e

/-- Specialize within a locally closed locus, retaining all polynomial equations. -/
private lemma specialize [Finite σ] [IsAlgClosed K] (W : Set (PrimeSpectrum (MvPolynomial σ K)))
    (hW : IsLocallyClosed W) (q : PrimeSpectrum (MvPolynomial σ K)) (hq : q ∈ W) :
    ∃ z : σ → K, (⟨RingHom.ker (eval z), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ W ∧
      q.asIdeal ≤ RingHom.ker (eval z) := by
  obtain ⟨m, ⟨hm, hqm⟩, hmc⟩ := nonempty_inter_closedPoints
    (Z := W ∩ PrimeSpectrum.zeroLocus q.asIdeal) ⟨q, hq, Set.Subset.rfl⟩
    (hW.inter (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed)
  obtain ⟨z, hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal K
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mp hmc)
  have he : m.asIdeal = RingHom.ker (eval z) := by
    rw [hz]
    ext p
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, RingHom.mem_ker]
  refine ⟨z, ?_, he ▸ (show q.asIdeal ≤ m.asIdeal from hqm)⟩
  rwa [← show m = ⟨RingHom.ker (eval z), RingHom.ker_isPrime _⟩ from PrimeSpectrum.ext he]

/-- Lift a specified target tuple through a polynomial image by specializing
an extension-valued lift in the inverse image of the locally closed locus. -/
private lemma lift_tuple [Finite σ] [IsAlgClosed K] (φ : k →+* K)
    (g : σ → MvPolynomial σ k) (Z : Set (PrimeSpectrum (MvPolynomial σ k)))
    (hZ : IsLocallyClosed Z) (y : σ → K) (q : PrimeSpectrum (MvPolynomial σ k))
    (hq : q ∈ Z) (he : q.asIdeal.comap (aeval g).toRingHom = RingHom.ker (eval₂Hom φ y)) :
    ∃ z : σ → K,
      (⟨RingHom.ker (eval₂Hom φ z), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ Z ∧
      ∀ a, eval₂Hom φ z (g a) = y a := by
  let r := algebraMap (MvPolynomial σ k) q.asIdeal.ResidueField
  have hr : RingHom.ker r = q.asIdeal := Ideal.ker_algebraMap_residueField _
  have hk : RingHom.ker (eval₂Hom φ y) = RingHom.ker (r.comp (aeval g).toRingHom) := by
    exact he.symm.trans (congrArg (Ideal.comap (aeval g).toRingHom) hr.symm)
  obtain ⟨D, _, i, j, hij⟩ := common_field _ _ hk
  -- Evaluate the source variables in the common extension, using the specified map on K.
  let ψ := j.comp r
  let e := eval₂Hom i (fun a : σ => ψ (X a))
  have hc : e.comp (MvPolynomial.map φ) = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h := DFunLike.congr_fun hij (C c)
      simpa [e, ψ] using h
    · intro a
      simp [e]
  let p : PrimeSpectrum (MvPolynomial σ K) := ⟨RingHom.ker e, RingHom.ker_isPrime _⟩
  have hp : PrimeSpectrum.comap (MvPolynomial.map φ) p = q := by
    apply PrimeSpectrum.ext
    change RingHom.ker (e.comp (MvPolynomial.map φ)) = q.asIdeal
    rw [hc, RingHom.ker_comp_of_injective r j.injective, hr]
  obtain ⟨z, hz, hz'⟩ := specialize _
    (hZ.preimage (PrimeSpectrum.continuous_comap (MvPolynomial.map φ))) p (by
      change PrimeSpectrum.comap (MvPolynomial.map φ) p ∈ Z
      rwa [hp])
  refine ⟨z, ?_, ?_⟩
  · have hzmap : (eval z).comp (MvPolynomial.map φ) = eval₂Hom φ z := by
      exact RingHom.ext (eval_map φ z)
    rw [← hzmap]
    exact hz
  · intro a
    -- The fibre equations over K survive the specialization.
    have h : MvPolynomial.map φ (g a) - C (y a) ∈ p.asIdeal := by
      change e (_ - _) = 0
      rw [map_sub, sub_eq_zero, ← RingHom.comp_apply, hc]
      simpa [ψ, e] using (DFunLike.congr_fun hij (X a)).symm
    have h' := RingHom.mem_ker.mp (hz' h)
    rwa [map_sub, eval_C, eval_map, sub_eq_zero] at h'

/-- Evaluation and the exact tuple lifting criterion for locally closed jet images. -/
theorem jetImagePoints : JetImagePointsStatement := by
  intro k J _ _ N f K _ φ F
  have hpoint : ∀ z : J × Fin N → K, jetMorphism N f (point φ z) = point φ (F z) := by
    intro z
    apply PrimeSpectrum.ext
    change RingHom.ker ((eval₂Hom φ z).comp (aeval (jetPolynomials N f)).toRingHom) =
      RingHom.ker (eval₂Hom φ (F z))
    rw [eval₂Hom_comp_jet]
  refine ⟨hpoint, ?_⟩
  intro _ Z hZ y
  constructor
  · rintro ⟨q, hq, hqy⟩
    obtain ⟨z, hz, hzy⟩ := lift_tuple φ (jetPolynomials N f) Z hZ y q hq
      (congrArg PrimeSpectrum.asIdeal hqy)
    refine ⟨z, hz, ?_⟩
    funext a
    simpa [F, evalJet, ← map_jetPolynomials, eval_map] using hzy a
  · rintro ⟨z, hz, rfl⟩
    exact ⟨point φ z, hz, hpoint z⟩

end Langlands.AffineJet
