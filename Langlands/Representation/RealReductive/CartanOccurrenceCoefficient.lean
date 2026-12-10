import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-!
# A coefficient in an alternating Weyl expansion

An expansion with seed `η` and nonzero scalar has a nonzero coefficient at `η` whenever
every Weyl element fixing `η` has imaginary signature `1`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- Sum the weights of the Weyl terms whose character is `χ`. -/
def rhoCoverWeylFibreSum {P : Finset (𝔥 →ₗ[ℝ] ℂ)} [Fintype (R.cartanWeylGroup 𝔥)]
    (ψ : R.cartanWeylGroup 𝔥 → R.rhoCover 𝔥 P →* ℂˣ)
    (ε : R.cartanWeylGroup 𝔥 → ℂ) (χ : R.rhoCover 𝔥 P →* ℂˣ) : ℂ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w => ψ w = χ), ε w

/-- Collect the finite Weyl sum by its distinct continuous characters. If the character in
the identity term has no stabilizer of imaginary signature `−1`, its coefficient is the
scalar of the expansion times the cardinality of its fibre. -/
theorem exists_rhoCoverCoefficient_of_weylAlternatingExpansion
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {Θ : R.zeroGroup → ℂ} {η : R.rhoCover 𝔥 P →* ℂˣ} {c : ℂ}
    [Finite (R.cartanWeylGroup 𝔥)]
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hη : Continuous η)
    (hExpansion : R.IsWeylAlternatingExpansion 𝔥 P Θ η c) (hc : c ≠ 0)
    (hNoNegativeStabilizer : ¬ ∃
        (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
        (P' : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P P' ∧
      R.imaginarySignature 𝔥 P P' = -1 ∧
      ∀ x, ((η x : ℂˣ) : ℂ) =
        R.rhoCoverWeylTranslate 𝔥 (n : R.zeroGroup) P P' (fun y => ((η y : ℂˣ) : ℂ)) x) :
    ∃ a : ℂ, a ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 P Θ η a := by
  classical
  let : Fintype (R.cartanWeylGroup 𝔥) := Fintype.ofFinite _
  obtain ⟨ηW, ε, hWeyl, hSum⟩ := hExpansion
  have hCharacters (w : R.cartanWeylGroup 𝔥) :
      ∃ ψ : R.rhoCover 𝔥 P →* ℂˣ, Continuous ψ ∧ (fun x => ((ψ x : ℂˣ) : ℂ)) = ηW w := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    let P' := P.image (R.normalizerTransport hI hh.1 n)
    have hP' :=
      (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh.1 n P P').2 rfl
    rw [(hWeyl n P' hP').2]
    refine ⟨η.comp (rhoCoverWeylHom hI hh.1 hP n),
      hη.comp (continuous_rhoCoverWeylHom hI hh.1 hP n), ?_⟩
    funext x
    exact (rhoCoverWeylTranslate_eq hI hh.1 hP n hP' (fun y => (η y : ℂ)) x).symm
  choose ψ hψContinuous hψ using hCharacters
  have hPIdentity :=
    (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh.1 1 P P).2
      (image_normalizerTransport_one hI hh.1 P).symm
  have hIdentity : ψ 1 = η := by
    ext x
    refine (congrFun ((hψ 1).trans (hWeyl 1 P hPIdentity).2) x).trans ?_
    rw [rhoCoverWeylTranslate_eq hI hh.1 hP 1 hPIdentity, rhoCoverWeylHom_one]
  have hPositive (w : R.cartanWeylGroup 𝔥) (hw : ψ w = η) : ε w = 1 := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    let P' := P.image (R.normalizerTransport hI hh.1 n)
    have hP' :=
      (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh.1 n P P').2 rfl
    obtain ⟨hε, hTrans⟩ := hWeyl n P' hP'
    rw [hε]
    rcases (by simpa only [imaginarySignature] using
      neg_one_pow_eq_or ℂ ((P' \ P).filter (R.IsImaginaryCartanRoot 𝔥)).card :
      R.imaginarySignature 𝔥 P P' = 1 ∨ R.imaginarySignature 𝔥 P P' = -1) with h | h
    · exact h
    · have hFixed := (hψ (n : R.cartanWeylGroup 𝔥)).trans hTrans
      rw [hw] at hFixed
      exact (hNoNegativeStabilizer ⟨n, P', hP', h, congrFun hFixed⟩).elim
  let characters := Finset.univ.image ψ
  let fibre (χ : R.rhoCover 𝔥 P →* ℂˣ) := Finset.univ.filter (fun w => ψ w = χ)
  let coefficient (χ : R.rhoCover 𝔥 P →* ℂˣ) := c * R.rhoCoverWeylFibreSum 𝔥 ψ ε χ
  have hMem : η ∈ characters := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hIdentity⟩
  have hFibreNonempty : (fibre η).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIdentity⟩⟩
  have hCoefficient : coefficient η = c * ((fibre η).card : ℂ) := by
    change c * (∑ w ∈ fibre η, ε w) = _
    congr 1
    calc
      ∑ w ∈ fibre η, ε w = ∑ _w ∈ fibre η, (1 : ℂ) :=
        Finset.sum_congr rfl fun w hw => hPositive w (Finset.mem_filter.mp hw).2
      _ = _ := by simp
  refine ⟨coefficient η, ?_, characters.erase η, coefficient, Finset.notMem_erase _ _, ?_, ?_⟩
  · rw [hCoefficient]
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hFibreNonempty.card_pos.ne')
  · intro χ hχ
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hχ)
    exact hψContinuous w
  · intro x hx
    rw [hSum x hx, finsum_eq_sum_of_fintype]
    have hGroup :
        c * (∑ w, ε w * ηW w x) = ∑ χ ∈ characters, coefficient χ * ((χ x : ℂˣ) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun w (_ : w ∈ Finset.univ) =>
        Finset.mem_image_of_mem ψ (Finset.mem_univ w) : ∀ w ∈ Finset.univ, ψ w ∈ characters)
        (fun w => ε w * ηW w x), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      simp only [coefficient, rhoCoverWeylFibreSum, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← congrFun (hψ w) x, (Finset.mem_filter.mp hw).2]
    rw [hGroup, ← Finset.sum_erase_add _ _ hMem, add_comm]

end Langlands.RealReductive.RealReductiveGroup
