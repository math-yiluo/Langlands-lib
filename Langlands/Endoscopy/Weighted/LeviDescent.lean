import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! # Levi descent of a weighted Lie integral through a parabolic -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration ActionOrbital
open scoped ENNReal

universe u v w z y i j k l

section Coset

variable {G : Type*} [Group G] {M : Type*} [Group M] (f : M →* G)
  (H : Subgroup G) (HM : Subgroup M)

/-- The coset `H f(m) g` attached to the coset `HM m` and to `g`, when `f(HM) ≤ H`. -/
def leviCoset (hf : HM.map f ≤ H) (g : G) : LeftQuotient HM → LeftQuotient H :=
  Quotient.map' (fun m => f m * g) (by
    intro a b hab
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    have hmem : f (b * a⁻¹) ∈ H := hf ⟨_, hab, rfl⟩
    simpa [mul_assoc] using hmem)

@[simp] theorem leviCoset_mk (hf : HM.map f ≤ H) (g : G) (m : M) :
    leviCoset f H HM hf g (Quotient.mk _ m) = Quotient.mk _ (f m * g) := rfl

/-- The quotient form of the Iwasawa formula `dg = dm du dk` for `G = f(M) U K`:
integration over `H \ G` is integration of `H f(m) u k` over `HM \ M`, `U` and `K`. -/
def IwasawaQuotientFormula [MeasurableSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient HM)] (hf : HM.map f ≤ H) (U K : Subgroup G)
    [MeasurableSpace U] [MeasurableSpace K] (ν : Measure (LeftQuotient H))
    (νM : Measure (LeftQuotient HM)) (du : Measure U) (dk : Measure K) : Prop :=
  ∀ Φ : LeftQuotient H → ℝ≥0∞, Measurable Φ →
    ∫⁻ q, Φ q ∂ν = ∫⁻ p, ∫⁻ n, ∫⁻ c, Φ (leviCoset f H HM hf ((n : G) * c) p) ∂dk ∂du ∂νM

end Coset

/-- Equivariance carries the stabilizer in the Levi into the ambient stabilizer. -/
theorem stabilizer_map_le {G : Type*} [Group G] {M : Type*} [Group M] {𝔤 : Type*}
    {𝔩 : Type*} [MulAction G 𝔤] [MulAction M 𝔩] (f : M →* G) (e : 𝔩 → 𝔤)
    (he : ∀ m y, f m • e y = e (m • y)) (x : 𝔩) :
    (MulAction.stabilizer M x).map f ≤ MulAction.stabilizer G (e x) := by
  rintro _ ⟨m, hm, rfl⟩
  change f m • e x = e x
  rw [he, MulAction.mem_stabilizer_iff.mp hm]

/-- Descent of the weighted Lie integral of the unit test of a lattice from `G` to a Levi
`M` through a parabolic `f(M) U` (Waldspurger 2009, §4.4, p. 146 after (4) to p. 147).

The element `x` of the Levi Lie algebra has nonzero ambient discriminant. The data are:
the quotient Iwasawa formula for `G = f(M) U K` with compact `K` of total mass one;
the weight of `H f(m) u k` equal to the Levi weight of `HM m`; for each Levi point `m`,
the change of variables `u ↦ u⁻¹ Z - Z` from `U` to the unipotent Lie algebra `n`,
`Z = e(m⁻¹ x)`, with factor `|D^M(x)|^{1/2} |D^G(x)|^{-1/2}`; invariance of the lattice
`k` under `K`; the splitting `Z + N ∈ k ↔ Z ∈ k ∧ N ∈ k` for `Z` in the Levi Lie algebra
and `N ∈ n`; and volume one of `k ∩ n`. Then the two normalized weighted Lie
integrals of the unit tests of `k` and of its Levi part agree. -/
def LeviDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤]
    [MeasurableSpace 𝔤] [MeasurableAdd 𝔤]
    {𝔩 : Type w} [LieRing 𝔩] [LieAlgebra F 𝔩] [FiniteDimensional F 𝔩]
    (e : 𝔩 →ₗ⁅F⁆ 𝔤)
    {G : Type z} [Group G] [MulAction G 𝔤] {M : Type y} [Group M] [MulAction M 𝔩]
    (f : M →* G) (he : ∀ m y, f m • e y = e (m • y)) (x : 𝔩),
    lieDiscriminant F (e x) ≠ 0 →
    ∀ [MeasurableSpace (LeftQuotient (MulAction.stabilizer G (e x)))]
      [MeasurableSpace (LeftQuotient (MulAction.stabilizer M x))]
      (ν : Measure (LeftQuotient (MulAction.stabilizer G (e x))))
      (νM : Measure (LeftQuotient (MulAction.stabilizer M x)))
      (U K : Subgroup G) [MeasurableSpace U] [MeasurableSpace K]
      (du : Measure U) (dk : Measure K) [IsProbabilityMeasure dk],
      IwasawaQuotientFormula f _ _ (stabilizer_map_le f e he x) U K ν νM du dk →
    ∀ (n : Submodule F 𝔤) (dn : Measure n) (lat : Set 𝔤), MeasurableSet lat →
      (∀ c ∈ K, ∀ y : 𝔤, c • y ∈ lat ↔ y ∈ lat) →
      (∀ (z : 𝔩) (N : 𝔤), N ∈ n → (e z + N ∈ lat ↔ e z ∈ lat ∧ N ∈ lat)) →
      dn {N | (N : 𝔤) ∈ lat} = 1 →
      (∀ (m : M) (φ : 𝔤 → ℝ≥0∞), Measurable φ →
        ∫⁻ t, φ ((t : G)⁻¹ • e (m⁻¹ • x) - e (m⁻¹ • x)) ∂du =
          ENNReal.ofReal (lieDiscriminantFactor F x / lieDiscriminantFactor F (e x)) *
            ∫⁻ N, φ N ∂dn) →
    ∀ {I : Type i} [Finite I] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      (μ : Measure V) [μ.IsAddHaarMeasure]
      {IM : Type k} [Finite IM] {VM : Type l} [NormedAddCommGroup VM] [NormedSpace ℝ VM]
      [FiniteDimensional ℝ VM] [MeasurableSpace VM] [BorelSpace VM]
      (μM : Measure VM) [μM.IsAddHaarMeasure]
      (Y : LeftQuotient (MulAction.stabilizer G (e x)) → I → V)
      (YM : LeftQuotient (MulAction.stabilizer M x) → IM → VM),
      (∀ (m : M) (t : U) (c : K), arthurWeight μ (Y (leviCoset f _ _
          (stabilizer_map_le f e he x) ((t : G) * c) (Quotient.mk _ m))) =
        arthurWeight μM (YM (Quotient.mk _ m))) →
      Measurable (fun q => arthurWeight μ (Y q)) →
      Measurable (fun p => arthurWeight μM (YM p)) →
      Measurable (orbitFunction G (e x) (unitTest lat)) →
      Measurable (orbitFunction M x (unitTest (e ⁻¹' lat))) →
      weightedLieIntegral F G (e x) ν μ Y (unitTest lat) =
        weightedLieIntegral F M x νM μM YM (unitTest (e ⁻¹' lat))

end Langlands.Endoscopy.Weighted
