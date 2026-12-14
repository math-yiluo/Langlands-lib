import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.Unitary.SimilitudeSphericalEmbedding
import Langlands.BaseChange.Unitary.SimilitudeSphericalLabels
import Langlands.BaseChange.TwistedCharacter.EquivariantLine
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel

/-! # Cyclic extension with the hyperspecial normalization -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency.types false
set_option genSizeOf false
set_option maxRecDepth 3000

namespace Langlands.BaseChange.Unitary

open HarmonicAnalysis MeasureTheory Module

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- An irreducible upper local term with irreducible restriction, normalized on
hyperspecial vectors. -/
structure SimilitudeCyclicTerm where
  π : Rep.{0} ℂ E.UpperCyclicGroup
  admissible : IsAdmissible (π.ρ.comp SemidirectProduct.inl)
  irreducible : π.ρ.IsIrreducible
  simple : Representation.IsIrreducible (π.ρ.comp SemidirectProduct.inl)
  normalized : ∀ x ∈ fixedVectors (π.ρ.comp SemidirectProduct.inl) E.upper.K.subgroup,
    π.ρ (SemidirectProduct.inr (cyclicGenerator E.degree)) x = x

variable {E}

/-- The twisted character used in the upper finite spectrum. -/
def SimilitudeCyclicTerm.distribution (t : SimilitudeCyclicTerm E) :=
  twistedDistribution E.upper.normalizedHaar (t.π.ρ.comp SemidirectProduct.inl) t.admissible
    (t.π.ρ (SemidirectProduct.inr (cyclicGenerator E.degree)))

variable (E) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E.upper.G V)

/-- A nonzero upper hyperspecial fixed space of an irreducible admissible
representation is a line. -/
theorem finrank_upper_fixed_one (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hv : Nontrivial (fixedVectors ρ E.upper.K.subgroup)) :
    finrank ℂ (fixedVectors ρ E.upper.K.subgroup) = 1 := by
  have hw : fixedVectors ρ E.upper.iwahori ≠ ⊥ := by
    apply ne_bot_of_le_ne_bot (Submodule.nontrivial_iff_ne_bot.mp hv)
    intro x hx k
    exact hx ⟨k.val, E.upper.iwahori_le_K k.property⟩
  obtain ⟨χ, W, h⟩ := E.upper.exists_principalSeriesModel_of_iwahori ρ ha hi hw
  have hc := (h.isSphericalConstituent_iff
    ((E.upper.principalSeriesBorel_isIwasawa E.extension.isUnit_two).finrank_fixedVectors_principalSeries χ)).mpr hv
  obtain ⟨e⟩ := h.2.2
  exact (fixedVectorsEquiv e E.upper.K.subgroup).finrank_eq.trans hc.2.2

private theorem normalize_on_line (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (B : ρ.Equiv (ρ.comp E.action.toMonoidHom)) (hp : B.toLinearMap ^ E.degree = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • B.toLinearMap) ^ E.degree = 1 ∧
      ∀ x ∈ fixedVectors ρ E.upper.K.subgroup, (c • B.toLinearMap) x = x := by
  let W := fixedVectors ρ E.upper.K.subgroup
  by_cases hv : Nontrivial W
  · obtain ⟨v, hn⟩ := exists_ne (0 : W)
    have he : B.symm v.val ∈ W := by
      intro k
      have hk := v.property ⟨E.action k, E.action_mem_K k k.property⟩
      change ρ (E.action k) v.val = v.val at hk
      apply B.injective
      change B (ρ k (B.symm v.val)) = B (B.symm v.val)
      refine (B.toIntertwiningMap.isIntertwining ρ _ k (B.symm v.val)).trans ?_
      change ρ (E.action k) (B (B.symm v.val)) = B (B.symm v.val)
      rw [B.apply_symm_apply, hk]
    have hline := (finrank_eq_one_iff_of_nonzero' _ hn).mp (finrank_upper_fixed_one E ρ ha hi hv)
    obtain ⟨c, hc⟩ := hline ⟨_, he⟩
    have hcv : (c • B.toLinearMap) v.val = v.val := by
      change c • B v.val = v.val
      refine (map_smul B.toLinearEquiv c v.val).symm.trans ?_
      exact (congrArg B (congrArg Subtype.val hc)).trans (B.apply_symm_apply _)
    have hpow (d : ℕ) : ((c • B.toLinearMap) ^ d) v.val = v.val := by
      induction d with
      | zero => rw [pow_zero]; rfl
      | succ d ih => rw [pow_succ, Module.End.mul_apply, hcv, ih]
    have hc1 : c ^ E.degree = 1 := by
      have hh := hpow E.degree
      rw [smul_pow, hp, LinearMap.smul_apply, Module.End.one_apply] at hh
      exact smul_left_injective ℂ (show v.val ≠ 0 from fun h => hn (Subtype.ext h))
        (hh.trans (one_smul ℂ v.val).symm)
    refine ⟨c, fun h => ?_, by rw [smul_pow, hp, hc1, one_smul], ?_⟩
    · rw [h, zero_pow E.cyclic.pos.ne'] at hc1
      exact zero_ne_one hc1
    · intro x hx
      obtain ⟨a, hax⟩ := hline ⟨x, hx⟩
      have hx' : a • v.val = x := congrArg Subtype.val hax
      rw [← hx', map_smul, hcv]
  · have := not_nontrivial_iff_subsingleton.mp hv
    refine ⟨1, one_ne_zero, by rw [one_smul, hp], fun x hx => ?_⟩
    have hx' : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
    rw [hx', map_zero]

private theorem distribution_congr {ρ₁ ρ₂ : Representation ℂ E.upper.G V}
    {T₁ T₂ : Module.End ℂ V} (hr : ρ₁ = ρ₂) (ht : T₁ = T₂)
    (ha : IsAdmissible ρ₁) (hb : IsAdmissible ρ₂) :
    twistedDistribution E.upper.normalizedHaar ρ₁ ha T₁ =
      twistedDistribution E.upper.normalizedHaar ρ₂ hb T₂ := by
  subst ρ₂ T₂
  rfl

/-- Realize a twisting isomorphism as a normalized cyclic term, absorbing the
scalar into the coefficient of its distribution. -/
theorem exists_similitudeCyclicTerm (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (A : ρ.Equiv (ρ.comp E.action.toMonoidHom)) :
    ∃ (t : SimilitudeCyclicTerm E) (z : ℂ), z ≠ 0 ∧
      twistedDistribution E.upper.normalizedHaar ρ ha A.toLinearMap = z • t.distribution := by
  let : NeZero E.degree := ⟨E.cyclic.pos.ne'⟩
  obtain ⟨a, ha₀, B, hp, he⟩ := exists_normalizedCyclicIntertwiner E.cyclic.pos E.action
    E.action_period ρ ha hi A
  obtain ⟨c, hc, hc₁, hfix⟩ := normalize_on_line E ρ ha hi B hp
  let T := c • B.toLinearMap
  have hcov (g : E.upper.G) : T * ρ g = ρ (E.action g) * T := by
    rw [show T = c • B.toLinearMap from rfl, smul_mul_assoc, mul_smul_comm]
    exact congrArg (c • ·) (B.isIntertwining' g)
  let π := Rep.of (cyclicExtension E.action E.action_period ρ T hc₁ hcov)
  have hr : π.ρ.comp SemidirectProduct.inl = ρ := by
    apply MonoidHom.ext
    exact cyclicExtension_inl E.action E.action_period ρ T hc₁ hcov
  have hg : π.ρ (SemidirectProduct.inr (cyclicGenerator E.degree)) = T := by
    change ρ 1 * cyclicPowerHom T hc₁ (cyclicGenerator E.degree) = T
    rw [map_one, one_mul, cyclicPowerHom_generator]
  let t : SimilitudeCyclicTerm E := ⟨π, by rw [hr]; exact ha,
    cyclicExtension_irreducible E.action E.action_period ρ T hc₁ hcov hi,
    by rw [hr]; exact hi, by rw [hr, hg]; exact hfix⟩
  have hd : t.distribution = twistedDistribution E.upper.normalizedHaar ρ ha T := by
    exact distribution_congr E hr hg t.admissible ha
  refine ⟨t, a / c, div_ne_zero ha₀ hc, ?_⟩
  rw [hd, he, twistedDistribution_smul, show T = c • B.toLinearMap from rfl,
    twistedDistribution_smul, smul_smul, div_mul_cancel₀ _ hc]

end Langlands.BaseChange.Unitary
