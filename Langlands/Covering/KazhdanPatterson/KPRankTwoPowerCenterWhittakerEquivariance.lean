import Langlands.Covering.KazhdanPatterson.KPRankTwoRadicalWhittakerInvariance
import Langlands.Covering.KazhdanPatterson.KPRegionalTorusEquivariance
import Langlands.Covering.KazhdanPatterson.KPLocalPowerCenterGeneration
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning

/-! # Power-centre equivariance of rank-two Whittaker coefficients near a wall -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain NumberField
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

/-- Right multiplication by a diagonal `2 × 2` matrix preserves diagonal matrices. -/
theorem entries_eq_zero_of_eq_mul_diagonal {R : Type*} [CommRing R]
    {M D P : Matrix (Fin 2) (Fin 2) R} (hP : P = M * D) (hD01 : D 0 1 = 0) (hD10 : D 1 0 = 0)
    (hM01 : M 0 1 = 0) (hM10 : M 1 0 = 0) : P 0 1 = 0 ∧ P 1 0 = 0 := by
  subst hP
  simp [Matrix.mul_apply, Fin.sum_univ_two, hD01, hD10, hM01, hM10]

/-- For a diagonal `2 × 2` adelic matrix `D` and any `M`, the absolute value at a finite place `v`
of the ratio of the diagonal entries of `M D` is the product of the corresponding absolute values
for `M` and for `D`. -/
theorem norm_rootRatio_eq_mul_of_eq_mul_diagonal {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {M D P : Matrix (Fin 2) (Fin 2) (Adeles K)} (hP : P = M * D)
    (hD01 : D 0 1 = 0) (hD10 : D 1 0 = 0) :
    ‖finitePlaceCompletionRingEquiv v (kpAdeleEval (.inl v) (P 0 0) / kpAdeleEval (.inl v) (P 1 1))‖ =
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) (M 0 0) / kpAdeleEval (.inl v) (M 1 1))‖ *
        ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) (D 0 0) / kpAdeleEval (.inl v) (D 1 1))‖ := by
  subst hP
  have h00 : (M * D) 0 0 = M 0 0 * D 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hD10]
  have h11 : (M * D) 1 1 = M 1 1 * D 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hD01]
  let e : KTheory.placeCompletion K (.inl v) ≃+* FiniteCompletion K v :=
    finitePlaceCompletionRingEquiv v
  change ‖e _‖ = ‖e _‖ * ‖e _‖
  rw [h00, h11, map_mul, map_mul, mul_div_mul_comm, map_mul, norm_mul]

section PowerCenter

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {E : Type u} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K 2}
  {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent 2 (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent 2 K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK in
/-- **Power-centre equivariance near a wall, with one constant.** In the setting of
`exists_pos_borelWhittakerCoefficient_mul_center`, assume moreover that `j` carries the covered
torus to elements with diagonal projection. Then for every `x` there is one `c > 0` such that
`W(T x)(h j(z)) = ω(z) δ_B^{1/2}(z) W(T x)(h)` for every central element `z` of the covered torus
lying over a diagonal matrix of `m`-th powers and every `h` with diagonal projection, whenever
the ratio of the diagonal entries at `v` has absolute value at most `c` both at `h` and at
`h j(z)`. -/
theorem exists_pos_borelWhittakerCoefficient_mul_powerCenter
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {N : ℕ} (hN : 0 < N)
    (hker : ∀ x, p x = 1 → x ^ N = 1) (v : HeightOneSpectrum (𝓞 K))
    {Fv : Type u} [Field Fv] [ValuativeRel Fv] [TopologicalSpace Fv]
    [IsNonarchimedeanLocalField Fv]
    {m : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 Fv) (rootsOfUnity m Fv)}
    {D : LocalSplitData (projection σ)} (hm : (m : Fv) ≠ 0)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity m Fv)}
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε) (P : KPPrincipalSeriesCharacter σ D ε)
    (e : (kpNormalizedJacquet σ D hm ε (BlockShape.singletons 2)).obj V ≅ P.torusRepresentation)
    (j : σ.Extension →* E)
    (hj : ∀ a ∈ kpBorelRadical D hm, ∃ t : (HeightOneSpectrum.adicAbv K v).Completion,
      j a = U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))
    (hjd : ∀ g : leviPreimage (BlockShape.singletons 2) σ,
      (p (j g) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 ∧
        (p (j g) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (T : (letI := D.topology; V.obj) →ₗ[ℂ] (E → ℂ))
    (hT : letI := D.topology; ∀ g x,
      T (V.obj.representation g x) = Whittaker.rightTranslation ℂ E (j g) (T x))
    (hTs : ∀ x, T x ∈ continuousRationalInvariantFunctions s)
    (x : letI := D.topology; V.obj) :
    ∃ c > 0, ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons 2) σ))
      (t : Fin 2 → Fvˣ), t ^ m = torusUnits σ z.val → ∀ h : E,
      (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 →
      (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0 →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((p (h * j z.val) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v)
              ((p (h * j z.val) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c →
      borelWhittakerCoefficient U ψ (T x) (h * j z.val) =
        ((P.centralCharacter z : ℂ) * (kpBorelHalfModulus D hm z.val : ℂ)) *
          borelWhittakerCoefficient U ψ (T x) h := by
  classical
  let _ : TopologicalSpace σ.Extension := D.topology
  let L := leviPreimage (BlockShape.singletons 2) σ
  let ι : Subgroup.center L →* σ.Extension := L.subtype.comp (Subgroup.center L).subtype
  let jz : Subgroup.center L →* E := j.comp ι
  let κ : Subgroup.center L →* ℂˣ :=
    P.centralCharacter * (kpBorelHalfModulus D hm).comp (Subgroup.center L).subtype
  let f : E → ℂ := borelWhittakerCoefficient U ψ (T x)
  let Nv : E → ℝ := fun h => ‖finitePlaceCompletionRingEquiv v
    (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
      kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖
  let A : E → Prop := fun h => (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 ∧
    (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0
  have hpmul : ∀ h g : E, (p (h * g) : Matrix (Fin 2) (Fin 2) (Adeles K)) =
      (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) * (p g : Matrix (Fin 2) (Fin 2) (Adeles K)) :=
    fun h g => (congrArg Units.val (map_mul p h g)).trans (Units.val_mul _ _)
  have hAfwd : ∀ h z, A h → A (h * jz z) := fun h z hh =>
    entries_eq_zero_of_eq_mul_diagonal (hpmul h (jz z)) (hjd z.val).1 (hjd z.val).2 hh.1 hh.2
  have hA : ∀ h z, A (h * jz z) ↔ A h := by
    intro h z
    refine ⟨fun hh => ?_, hAfwd h z⟩
    have h' := hAfwd _ z⁻¹ hh
    rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h'
  have hNν : ∀ h z, Nv (h * jz z) = Nv h * Nv (jz z) := fun h z =>
    norm_rootRatio_eq_mul_of_eq_mul_diagonal v (hpmul h (jz z)) (hjd z.val).1 (hjd z.val).2
  -- The stabilizer of `x` in the centre is open.
  obtain ⟨K₀, hK₀⟩ := V.obj.isSmooth x
  let Z₀ : Subgroup (Subgroup.center L) := K₀.toSubgroup.comap ι
  have hZ₀ : IsOpen (Z₀ : Set (Subgroup.center L)) :=
    K₀.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have h₀ : ∀ z ∈ Z₀, ∀ h, f (h * jz z) = f h := by
    intro z hz h
    have hfix : V.obj.representation (ι z) x = x :=
      (Representation.mem_invariants _ x).mp hK₀ ⟨ι z, hz⟩
    have hT' := hT (ι z) x
    rw [hfix] at hT'
    calc f (h * jz z) = borelWhittakerCoefficient U ψ (fun y => T x (y * j (ι z))) h :=
          (borelWhittakerCoefficient_mul_right U ψ (T x) (j (ι z)) h).symm
      _ = borelWhittakerCoefficient U ψ (Whittaker.rightTranslation ℂ E (j (ι z)) (T x)) h := rfl
      _ = f h := by rw [← hT']
  have hloc : ∀ z, ∃ c > 0, ∀ h, A h → Nv h ≤ c → f (h * jz z) = (κ z : ℂ) * f h := by
    intro z
    obtain ⟨c, hc0, hcz⟩ := exists_pos_borelWhittakerCoefficient_mul_center U l hc hl hlrat ψ hψ
      hψK hcent hN hker v hm V P e j hj T hT hTs z x
    exact ⟨c, hc0, fun h hAh hh => (hcz h hAh.1 hAh.2 hh).trans (by simp [κ, f])⟩
  obtain ⟨G, hG⟩ := exists_finset_mem_closure_sup_of_pow_eq_torusUnits σ D hm Z₀ hZ₀
  have hcomm : ∀ a b : Subgroup.center L, a * b = b * a :=
    fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a)
  obtain ⟨c, hc0, hcG⟩ := exists_pos_forall_mul_eq_of_sup_closure hcomm jz κ f Nv
    (fun _ => norm_nonneg _) (fun z => Nv (jz z)) hNν A hA Z₀ G h₀ hloc
  refine ⟨c, hc0, fun z t ht h h01 h10 hh hhz => ?_⟩
  exact (hcG z (hG z t ht) h ⟨h01, h10⟩ hh hhz).trans (by simp [κ, f])

end PowerCenter

end Langlands.KazhdanPatterson
