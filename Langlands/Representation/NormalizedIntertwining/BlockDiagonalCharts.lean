import Langlands.Representation.NormalizedIntertwining.BlockDiagonalFlat
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalTransport
import Langlands.Representation.Plancherel.RationalTensorOperators
import Langlands.Representation.NormalizedIntertwining.UnnormalizedParameters

/-!
# Compact charts of induction in stages

Polynomiality of tensor products of polynomial operator families, the parameter characters of
the inner blocks inside the flattened parameter characters, and the compact chart of induction
in stages, which does not depend on the inner parameters. See the paired Markdown.
-/

noncomputable section

open scoped NNReal

namespace Langlands.Plancherel.UnramifiedOperatorFamily

universe uG uI uK uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} {ν : I → (G →* ℝ≥0ˣ)} {Ω : Set (unramifiedCharacters ν)}
  {κ : Type uK} [Fintype κ] [DecidableEq κ]
  {V : κ → Type uV} {W : κ → Type uW} [∀ g, AddCommGroup (V g)] [∀ g, Module ℂ (V g)]
  [∀ g, AddCommGroup (W g)] [∀ g, Module ℂ (W g)]

/-- The pure tensor of polynomial vector families is a polynomial vector family. -/
theorem IsPolynomialOn.tprod {f : ∀ g, Ω → W g} (hf : ∀ g, IsPolynomialOn Ω (f g)) :
    IsPolynomialOn Ω (fun χ => PiTensorProduct.tprod ℂ (fun g => f g χ)) := by
  choose n b w hb using hf
  have hsum := IsPolynomialOn.sum (Ω := Ω)
    (Fintype.piFinset (fun g => (Finset.univ : Finset (Fin (n g)))))
    (f := fun r χ => (∏ g, (b g (r g)).val χ.val) • PiTensorProduct.tprod ℂ (fun g => w g (r g)))
    (fun r _ => by
      refine ⟨1, fun _ => ∏ g, b g (r g), fun _ => PiTensorProduct.tprod ℂ (fun g => w g (r g)),
        fun χ => ?_⟩
      simp only [Fin.sum_univ_one]
      congr 1
      rw [SubmonoidClass.coe_finsetProd, Finset.prod_apply])
  convert hsum using 1
  funext χ
  rw [show (fun g => f g χ) = fun g => ∑ l : Fin (n g), (b g l).val χ.val • w g l from
    funext fun g => hb g χ]
  rw [MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact MultilinearMap.map_smul_univ _ _ _

/-- The tensor product of finitely many polynomial operator families is polynomial. -/
theorem IsPolynomialOperatorOn.piTensorMap {A : ∀ g, Ω → V g →ₗ[ℂ] W g}
    (hA : ∀ g, IsPolynomialOperatorOn Ω (A g)) :
    IsPolynomialOperatorOn Ω (fun χ => PiTensorProduct.map (fun g => A g χ)) := by
  intro t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    have h := IsPolynomialOn.tprod (Ω := Ω) (f := fun g χ => A g χ (v g)) (fun g => hA g (v g))
    have h' := h.linearMap (c • LinearMap.id)
    convert h' using 1
    funext χ
    rw [map_smul, PiTensorProduct.map_tprod]
    rfl
  | add t s ht hs =>
    simpa only [map_add] using ht.add hs

/-- A polynomial operator family applied pointwise to a finite-valued function. -/
theorem IsPolynomialOn.comp_finiteRange {X : Type*} {V' W' : Type*} [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] {Z : X → V'} (hZ : (Set.range Z).Finite)
    {A : Ω → V' →ₗ[ℂ] W'} (hA : IsPolynomialOperatorOn Ω A) :
    IsPolynomialOn Ω (fun χ => fun x => A χ (Z x)) := by
  classical
  let s := hZ.toFinset
  let L (z : V') : W' →ₗ[ℂ] (X → W') :=
    LinearMap.pi (fun x => if Z x = z then LinearMap.id else 0)
  have hsum := IsPolynomialOn.sum (Ω := Ω) s (f := fun z χ => L z (A χ z))
    (fun z _ => (hA z).linearMap (L z))
  convert hsum using 1
  funext χ x
  simp only [Finset.sum_apply, L, LinearMap.pi_apply]
  rw [Finset.sum_eq_single (Z x)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h
    exact absurd (hZ.mem_toFinset.mpr (Set.mem_range_self x)) h

end Langlands.Plancherel.UnramifiedOperatorFamily

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV'

section Parameters

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)

/-- The parameters of the inner blocks of `g` inside the flattened parameters, extended by `1`. -/
def blockParameterInclusion (g : Fin B.length) :
    letI := T.topology
    (Fin (S g).length → F.Carrierˣ) →ₜ* (Fin (B.flatten S).length → F.Carrierˣ) :=
  letI := T.topology
  { toFun := fun x k =>
      if h : ((B.flattenBlockEquiv S).symm k).1 = g then x (h ▸ ((B.flattenBlockEquiv S).symm k).2)
      else 1
    map_one' := by
      funext k
      by_cases h : ((B.flattenBlockEquiv S).symm k).1 = g
      · simp only [h, ↓reduceDIte, Pi.one_apply]
      · simp only [h, ↓reduceDIte, Pi.one_apply]
    map_mul' := fun x y => by
      funext k
      by_cases h : ((B.flattenBlockEquiv S).symm k).1 = g
      · simp only [h, ↓reduceDIte, Pi.mul_apply]
      · simp only [h, ↓reduceDIte, Pi.mul_apply, mul_one]
    continuous_toFun := by
      refine continuous_pi fun k => ?_
      by_cases h : ((B.flattenBlockEquiv S).symm k).1 = g
      · simp only [h, ↓reduceDIte]
        exact continuous_apply _
      · simp only [h, ↓reduceDIte]
        exact continuous_const }

theorem blockParameterInclusion_apply_self (g : Fin B.length) (x : Fin (S g).length → F.Carrierˣ)
    (j : Fin (S g).length) :
    blockParameterInclusion T B S g x (B.flattenBlockEquiv S ⟨g, j⟩) = x j := by
  change (if h : ((B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨g, j⟩)).1 = g then
    x (h ▸ ((B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨g, j⟩)).2) else 1) = x j
  have hq : (B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨g, j⟩) = ⟨g, j⟩ :=
    Equiv.symm_apply_apply _ _
  generalize (B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨g, j⟩) = q at hq ⊢
  subst hq
  simp

theorem blockParameterInclusion_apply_ne (g : Fin B.length) (x : Fin (S g).length → F.Carrierˣ)
    (q : (i : Fin B.length) × Fin (S i).length) (hq : q.1 ≠ g) :
    blockParameterInclusion T B S g x (B.flattenBlockEquiv S q) = 1 := by
  change (if h : ((B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S q)).1 = g then
    x (h ▸ ((B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S q)).2) else 1) = 1
  rw [Equiv.symm_apply_apply]
  simp only [hq, ↓reduceDIte]

theorem blockParameterInclusion_mem_kernel (g : Fin B.length) :
    letI := T.topology
    ∀ x ∈ Plancherel.commonNormKernel (parameterNorms T (Fin (S g).length)),
      blockParameterInclusion T B S g x ∈
        Plancherel.commonNormKernel (parameterNorms T (Fin (B.flatten S).length)) := by
  let := T.topology
  intro x hx
  rw [Plancherel.mem_commonNormKernel] at hx ⊢
  intro k
  obtain ⟨⟨g', j⟩, rfl⟩ := (B.flattenBlockEquiv S).surjective k
  by_cases hq : g' = g
  · subst hq
    have h := hx j
    change T.normalizedAbsUnits (blockParameterInclusion T B S g' x (B.flattenBlockEquiv S ⟨g', j⟩)) = 1
    rw [blockParameterInclusion_apply_self]
    exact h
  · change T.normalizedAbsUnits (blockParameterInclusion T B S g x (B.flattenBlockEquiv S ⟨g', j⟩)) = 1
    rw [blockParameterInclusion_apply_ne T B S g x ⟨g', j⟩ hq, map_one]

/-- The parameter character of the inner blocks of `g`. -/
def projectCharacter (g : Fin B.length) :
    ParameterCharacter T (Fin (B.flatten S).length) →* ParameterCharacter T (Fin (S g).length) :=
  letI := T.topology
  Unnormalized.characterPullback (parameterNorms T (Fin (S g).length))
    (parameterNorms T (Fin (B.flatten S).length)) (blockParameterInclusion T B S g)
    (blockParameterInclusion_mem_kernel T B S g)

theorem projectCharacter_parameterPoint (g : Fin B.length) (u' : Fin (B.flatten S).length → ℂ) :
    projectCharacter T B S g (parameterPoint T u') =
      parameterPoint T (fun j => u' (B.flattenBlockEquiv S ⟨g, j⟩)) := by
  let := T.topology
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  change ∏ k, T.unramifiedCharacter
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (u' k))
      (blockParameterInclusion T B S g x k) =
    ∏ j, T.unramifiedCharacter
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos
        (u' (B.flattenBlockEquiv S ⟨g, j⟩))) (x j)
  rw [← (B.flattenBlockEquiv S).prod_comp, Fintype.prod_sigma, Finset.prod_eq_single g]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [blockParameterInclusion_apply_self]
  · intro g' _ hg'
    refine Finset.prod_eq_one fun j _ => ?_
    rw [blockParameterInclusion_apply_ne T B S g x ⟨g', j⟩ hg', map_one]
  · intro h
    exact absurd (Finset.mem_univ g) h

end Parameters

section FiniteRange

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV'} T B} {s : Fin B.length → ℂ}

/-- The compact restriction of a section takes finitely many values. -/
theorem compactRestriction_range_finite (f : induced T B π s) :
    (Set.range (compactRestriction f)).Finite := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let := isTopologicalRing T
  let := T.fieldT2
  let : CompactSpace (maximalCompact T N) :=
    isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _ T.isCompact_integers)
  obtain ⟨J, hJ⟩ := exists_openSubgroup_inducedEval_mul f
  have hlc : IsLocallyConstant (compactRestriction f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro k
    have ho : IsOpen {l : maximalCompact T N | (k : GeneralLinear N F.Carrier)⁻¹ * l.val ∈ J} :=
      J.isOpen.preimage (continuous_const.mul continuous_subtype_val)
    filter_upwards [ho.mem_nhds (by simp)] with l hl
    exact (congrArg (inducedEval f) (mul_inv_cancel_left (k : GeneralLinear N F.Carrier) l.val)).symm.trans
      (hJ k ((k : GeneralLinear N F.Carrier)⁻¹ * l.val) hl)
  exact hlc.range_finite

end FiniteRange

section ForwardChart

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV'} T (S g))

/-- Restrict every inner function of an outer tensor to its maximal compact subgroup. -/
def innerChartTensor (u : ∀ g, Fin (S g).length → ℂ) :
    BlockTensor T B (innerBlocks T B S δ u) →ₗ[ℂ]
      PiTensorProduct ℂ (fun g => CompactChart T (S g) (δ g)) :=
  PiTensorProduct.map (fun g => compactRestriction (T := T) (B := S g) (π := δ g) (s := u g))

/-- The double chart of an outer section: on the maximal compact subgroup, the restrictions of
its inner functions. -/
def doubleChart (u : ∀ g, Fin (S g).length → ℂ) (F' : induced T B (innerBlocks T B S δ u) 0) :
    maximalCompact T N → PiTensorProduct ℂ (fun g => CompactChart T (S g) (δ g)) :=
  fun k => innerChartTensor T B S δ u (inducedEval F' k)

/-- The parameter-independent forward chart of induction in stages, computed at the
parameter `0`. -/
def stagesForwardChart :
    CompactChart T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) →ₗ[ℂ]
      (maximalCompact T N → PiTensorProduct ℂ (fun g => CompactChart T (S g) (δ g))) :=
  letI := T.topology
  let r : induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S (fun _ _ => 0)) →ₗ[ℂ]
      CompactChart T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) := compactRestriction
  (LinearMap.compLeft (innerChartTensor T B S δ (fun _ _ => 0)) (maximalCompact T N)).comp
    ((compactRestriction (T := T) (B := B) (π := innerBlocks T B S δ (fun _ _ => 0)) (s := 0)).comp
      ((coarseStagesEquiv T B S δ (fun _ _ => 0)).symm.toLinearMap.comp r.leftInverse))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- The double chart of a section in stages is the forward chart of its compact restriction,
at every parameter. -/
theorem doubleChart_stages (u : ∀ g, Fin (S g).length → ℂ)
    (f : induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) (flatParameter B S u)) :
    doubleChart T B S δ u ((coarseStagesEquiv T B S δ u).symm f) =
      stagesForwardChart T B S δ (compactRestriction f) := by
  let := T.topology
  let u₀ : ∀ g, Fin (S g).length → ℂ := fun _ _ => 0
  let r : induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S u₀) →ₗ[ℂ]
      CompactChart T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) := compactRestriction
  have hrinj : Function.Injective r := compactRestriction_injective (flatParameter B S u₀)
  have hl : r.leftInverse (compactRestriction f) = extendParameter f (flatParameter B S u₀) := by
    rw [← compactRestriction_extendParameter f (flatParameter B S u₀)]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hrinj) _
  funext k
  change innerChartTensor T B S δ u (inducedEval ((coarseStagesEquiv T B S δ u).symm f) k) =
    innerChartTensor T B S δ u₀
      (inducedEval ((coarseStagesEquiv T B S δ u₀).symm (r.leftInverse (compactRestriction f))) k)
  rw [hl, coarseStages_symm_extendParameter T B S δ u u₀ f k]
  change innerChartTensor T B S δ u _ =
    (PiTensorProduct.map (fun g => compactRestriction (T := T) (B := S g) (π := δ g) (s := u₀ g)))
      (PiTensorProduct.map (fun g => innerFlat T B S δ u u₀ g) _)
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  congr 1
  change PiTensorProduct.map _ = PiTensorProduct.map _
  congr 1
  funext g
  apply LinearMap.ext
  intro φ
  exact (compactRestriction_extendParameter φ (u₀ g)).symm

end ForwardChart

end Langlands.NormalizedIntertwining
