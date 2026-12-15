import Langlands.Representation.RealReductive.FullSliceFundamentalSeries
import Langlands.Representation.RealReductive.RankOneTranslationSigns

/-! # Weak inequalities for translation to the closed chamber -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.Archimedean UniversalEnvelopingAlgebra
open JacquetTranslation HarishChandraPair
open private exists_tensor_weight from Langlands.Representation.RealReductive.WeakCoinvariantTranslation
open private complexCartanForm_sum from Langlands.Representation.RealReductive.FullSliceFundamentalSeries
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w s
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G} {t : LieSubalgebra ℝ R.lieAlgebra}
    {Δ : Set (t →ₗ[ℝ] ℂ)} {lam mu : t →ₗ[ℝ] ℂ}

local notation "K" => R.complexCartanSubalgebra t
local notation "L" => R.complexLieAlgebra

/-- The direction estimate depends only on the underlying module up to equivalence. -/
theorem HasDominantJacquetDirections.of_equivalent {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,s} R}
    (h : R.HasDominantJacquetDirections t lam X) (he : X.IsEquivalent Y) :
    R.HasDominantJacquetDirections t lam Y := by
  obtain ⟨e, _, he⟩ := he
  intro P hp a ha ha0 H hH B Y₀ x Λ q hY hn hx hnorm hrho hK hc hq hpos hact
  have hw : IsCoinvariantWeight Y.lieAction Y₀ (Λ + B.rho Y₀) q := ⟨hq, hpos, hact⟩
  have hw' := hw.pullback (dF := X.lieAction) e.toLinearMap e.surjective he
  exact h P hp a ha ha0 H hH B Y₀ x Λ _ hY hn hx hnorm hrho hK hc hw'.ne hw'.pos hw'.cartan

/-- The integral cone estimate also applies to dominant shifted integral forms. -/
theorem nonneg_of_dominant_integral_cone (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hd : R.IsDominant t Δ lam) (hint : R.IsAnalyticallyIntegral t (lam - rho Δ))
    (y : K) (h : ∀ ν, R.IsDominant t Δ ν → R.IsAnalyticallyIntegral t ν →
      0 ≤ (R.complexCartanForm ν y).re) : 0 ≤ (R.complexCartanForm lam y).re := by
  have hi : R.IsAnalyticallyIntegral t (lam + lam) := by
    let I := R.analyticallyIntegralForms t
    have hi := I.add_mem (I.add_mem hint hint) (R.isAnalyticallyIntegral_two_rho ht hΔ)
    rw [two_nsmul, sub_add_sub_comm, sub_add_cancel] at hi
    exact hi
  have hd' : R.IsDominant t Δ (lam + lam) := fun α ha => add_nonneg (hd α ha) (hd α ha)
  have hh := h _ hd' hi
  rw [complexCartanForm_sum, LinearMap.add_apply, Complex.add_re] at hh
  linarith

section Basis

variable {H : LieSubalgebra ℂ R.complexLieAlgebra} {V : Type w} [AddCommGroup V] [Module ℂ V]
    {I : Type} [Fintype I] (b : Module.Basis I ℂ V)

/-- A fixed transport of finite weight bases can be used on any carrier universe. -/
private theorem lift_basis_transport (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : (K →ₗ[ℂ] ℂ) →ₗ[ℂ] (H →ₗ[ℂ] ℂ))
    (hbasis : ∀ (W : Type (max u v)) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (d : L →ₗ⁅ℂ⁆ Module.End ℂ W) (I : Type) [Fintype I]
      (b : Module.Basis I ℂ W) (η : I → K →ₗ[ℂ] ℂ), (∀ i (y : K), d y (b i) = η i y • b i) →
      ∃ b' : Module.Basis I ℂ W, ∀ i (y : H), d y (b' i) = τ (η i) y • b' i)
    (η : I → K →ₗ[ℂ] ℂ) (hb : ∀ i (y : K), d y (b i) = η i y • b i) :
    ∃ b' : Module.Basis I ℂ V, ∀ i (y : H), d y (b' i) = τ (η i) y • b' i := by
  have : Small.{max u v} V := small_of_injective b.repr.injective
  let e : V ≃ₗ[ℂ] Shrink.{max u v} V := (Shrink.linearEquiv ℂ V).symm
  have : FiniteDimensional ℂ (Shrink.{max u v} V) := Module.Finite.of_basis (b.map e)
  obtain ⟨b', hb'⟩ := hbasis _ (transportLie e d) I (b.map e) η (by
    intro i y
    rw [Module.Basis.map_apply, transportLie_apply, LinearEquiv.symm_apply_apply, hb, map_smul])
  refine ⟨b'.map e.symm, fun i y => ?_⟩
  rw [Module.Basis.map_apply]
  apply e.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact hb' i y

private theorem weight_index (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (η : I → H →ₗ[ℂ] ℂ) (hb : ∀ i (y : H), d y (b i) = η i y • b i)
    (ξ : H →ₗ[ℂ] ℂ) (z : V) (hz : z ≠ 0) (he : ∀ y : H, d y z = ξ y • z) :
    ∃ i, η i = ξ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, b.coord i z ≠ 0 := by
    by_contra! h
    apply hz
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext h
  refine ⟨i, LinearMap.ext fun y => ?_⟩
  have hcoord : (b.coord i).comp (d y) = η i y • b.coord i := by
    apply b.ext
    intro k
    rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply]
    by_cases hk : k = i
    · subst k; rfl
    · simp [Module.Basis.coord_apply, hk]
  have h := LinearMap.congr_fun hcoord z
  rw [LinearMap.comp_apply, he, map_smul, LinearMap.smul_apply] at h
  exact mul_right_cancel₀ hi h.symm

end Basis

namespace FiniteDimensionalCartanTraceData
variable [ConnectedSpace G]

variable {F : HilbertRepresentation.{v,w} G} [FiniteDimensional ℂ F.Space]
  (D : R.FiniteDimensionalCartanTraceData t F Δ (-mu))
  (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
  (hI : R.IsInnerType) (hd : R.IsDominant t Δ lam)
  (hint : R.IsAnalyticallyIntegral t (lam - rho Δ))
  (hch : R.positiveRootsOfForm t (lam + mu) = Δ)
  (X : GKModule.{u,v,s} R) (hadm : X.IsAdmissible) (hfg : X.IsFinitelyGenerated)
  (hdir : R.HasDominantJacquetDirections t (lam + mu) X)
  (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction
    (R.compactCartanCentralCharacter ht hΔ (lam + mu)))

local notation "E" => hilbertGKModule R F
local notation "χ" => R.compactCartanCentralCharacter ht hΔ lam
local notation "M" => X.translation E χ hI
local notation "ι" => Fin (Module.finrank ℂ F.Space)
local notation "ef" => R.finiteDimensionalHarishChandraEquiv F

include D hd hint hch hadm hfg hdir hX in
/-- On a translated module with the target central character the normalized
coinvariant exponents are nonnegative on the closed positive chamber. -/
theorem hasWeakCoinvariantsAt_of_dominantJacquetDirections
    (hM : HasSpecifiedInfinitesimalCharacter R (M).lieAction χ)
    (P : ParabolicPair R) (hp : P.IsMinimal) : (M).HasWeakCoinvariantsAt P := by
  have : FiniteDimensional ℂ (E).Space :=
    FiniteDimensional.of_injective (ef).toLinearMap (ef).injective
  have hadmU : (X.tensor E).IsAdmissible := isAdmissibleGKModule_tensor hadm (E).compatible.2.1
  have hadmM : (M).IsAdmissible := isAdmissibleGKModule_generalizedEigenspace R χ hI
    (X.tensor E).compatible hadmU
  have hfd := GKModule.finiteDimensional_quotient_nilradicalPower_one P M
    (GKModule.isNilradicalFinitelyGenerated hI P hp M hadmM (X.isFinitelyGenerated_translation E χ hI hfg))
  have hscalar (z : R.envelopingCenter) (v : (M).Space) : lift ℂ (M).lieAction z.val v = χ z • v :=
    (LinearMap.congr_fun (hM z) v).trans (Module.algebraMap_end_apply _ _ _ _ _)
  have hK := R.isSplitCartan_complexified splitCartanOfReductive t ht.1
  have hchar := highestWeightParameterCharacter_complexCartanForm ht hΔ hK
  intro f hf hk ν hν a ha ha0
  obtain ⟨H, hH, B, Y, x, Λ, q, hY, hn, hx, hnorm, hrho, heval, hc, hq, hpos, hact⟩ :=
    exists_parameter P M a (ν a) f hf hk (hν a) _ hscalar
  obtain ⟨e, hm, _, _, hbasis⟩ := exists_jacquet_identification.{w} hH hK Λ
    (R.complexCartanForm lam) (hc.trans (hchar lam).symm)
  let σ := (e.ofSubalgebras H K hm).toLinearEquiv.dualMap
  let b := D.basis.map (ef).symm
  have hb (i : ι) (y : K) : (E).lieAction y (b i) = D.complexWeight i y • b i := D.weight_complex i y
  obtain ⟨b₁, hb₁⟩ := hbasis (E).Space (E).lieAction ι b D.complexWeight hb
  obtain ⟨p, hp'⟩ := exists_tensor_weight hI X hadm E χ
    (show IsCoinvariantWeight (M).lieAction Y (Λ + B.rho Y) q from ⟨hq,hpos,hact⟩)
  obtain ⟨i, g, hg⟩ := hp'.exists_sub_weight b₁ (fun i => σ (D.complexWeight i)) hb₁
  let ξ := σ (D.complexWeight i)
  let Γ := Λ - ξ
  change IsCoinvariantWeight X.lieAction Y (Λ + B.rho Y - ξ) g at hg
  rw [← sub_add_eq_add_sub] at hg
  have hsource : highestWeightParameterCharacter hH Γ =
      highestWeightParameterCharacter hK (R.complexCartanForm (lam + mu)) := by
    have hgen : ∀ z, z ∈ generalizedEigenspace X.lieAction
        (R.compactCartanCentralCharacter ht hΔ (lam + mu)) := by
      intro z
      apply mem_generalizedEigenspace.mpr
      intro c
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, hX c, Module.algebraMap_end_apply,
        LinearMap.smul_apply, Module.End.one_apply, sub_self]
    have he := MirrorTensor.central_eq hH hY B X.lieAction _ hgen _ g hg.ne hg.pos hg.cartan
    rw [add_sub_cancel_right] at he
    exact he.trans (hchar _).symm
  obtain ⟨e', hm', hΓ, hτ, hbasis', hcone, _⟩ := hdir P hp a ha ha0 H hH B Y x Γ g hY hn hx
    hnorm hrho hK hsource hg.ne hg.pos hg.cartan
  let j := e'.ofSubalgebras H K hm'
  let τ := j.toLinearEquiv.dualMap
  obtain ⟨b₂, hb₂⟩ := lift_basis_transport (H := H) (t := t) b (E).lieAction τ.toLinearMap hbasis' D.complexWeight hb
  obtain ⟨k, hk'⟩ := weight_index b₂ (E).lieAction (fun l => τ (D.complexWeight l)) hb₂
    ξ (b₁ i) (b₁.ne_zero i) (hb₁ i)
  have htarget : τ (R.complexCartanForm (D.tensorParameter lam k)) = Λ := by
    change τ (R.complexCartanForm (lam + mu + D.weight k)) = Λ
    rw [complexCartanForm_sum, map_add]
    change τ (R.complexCartanForm (lam + mu)) + τ (D.complexWeight k) = Λ
    rw [hk', show τ (R.complexCartanForm (lam + mu)) = Γ from hΓ, sub_add_cancel]
  have hlow : k = D.lowest := by
    apply D.eq_lowest_of_tensorCentralCharacter_eq ht hΔ
      (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hint) hd
    rw [← hchar]
    exact (hτ _).symm.trans ((congrArg (highestWeightParameterCharacter hH) htarget).trans hc)
  rw [hlow, D.tensorParameter_lowest] at htarget
  have hnonneg : 0 ≤ (Λ x).re := by
    rw [← htarget]
    apply nonneg_of_dominant_integral_cone ht hΔ hd hint (j x)
    intro β hdβ hβ
    exact hcone β (hch.symm ▸ hdβ) hβ
  rw [← heval, LinearMap.add_apply, Complex.add_re, hrho, Complex.ofReal_re]
  exact le_add_of_nonneg_left hnonneg

include D hd hint hch hadm hfg hdir hX in
/-- An irreducible translation to the closed chamber has an invariant
positive form under the dominant direction condition and the lowest weight conditions. -/
theorem isUnitarizable_translation_of_dominantJacquetDirections (h₀ : R.zeroGroup = ⊤)
    (hF : R.HasPositiveRootShiftWeights Δ (-mu) (E).lieAction)
    {f : (E).Space} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace (E).lieAction (-mu) = ℂ ∙ f)
    (hirr : (M).IsIrreducible) :
    R.harishChandraPair.IsUnitarizable (M).compactAction (M).lieAction := by
  have : FiniteDimensional ℂ (E).Space :=
    FiniteDimensional.of_injective (ef).toLinearMap (ef).injective
  have hM : HasSpecifiedInfinitesimalCharacter R (M).lieAction χ :=
    R.hasSpecifiedInfinitesimalCharacter_compactCartanTranslation ht hΔ
      (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hint) hd
      X.lieAction (E).lieAction hX hF hf hline
  have hadmU : (X.tensor E).IsAdmissible := isAdmissibleGKModule_tensor hadm (E).compatible.2.1
  have hadmM : (M).IsAdmissible := isAdmissibleGKModule_generalizedEigenspace R χ hI
    (X.tensor E).compatible hadmU
  obtain ⟨P, hp⟩ := exists_minimalParabolicPair R
  exact (M).isUnitarizable_of_weakCoinvariantsAt P hI h₀ hirr hadmM hp
    (D.hasWeakCoinvariantsAt_of_dominantJacquetDirections ht hΔ hI hd hint hch X hadm hfg hdir hX hM P hp)

end FiniteDimensionalCartanTraceData
end Langlands.RealReductive.RealReductiveGroup
