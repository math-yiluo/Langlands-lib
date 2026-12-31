import Langlands.Endoscopy.LieTrace.ConicRestriction
import Langlands.Endoscopy.LieTrace.ConicIsometry
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality

/-! # Passing from local symmetry to global Fourier distributions -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicGerm
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  Hecke.TestFunction LieAlgebra
open scoped _root_.Topology

section Tests
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : Type} [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
  [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]

variable (ψ : UnitaryAdditiveCharacter F) {β : LinearMap.BilinForm F Y}
  (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)

private theorem inversion :
    let A := pairingFourierSB ψ hs hn dY
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (f : SchwartzBruhat Y) (y : Y), A (A f) y = C * f (-y) := by
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨C, hC, hi⟩ := exists_pos_bicharacterFourier_bicharacterFourier dY.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs hn)
  exact ⟨C, Complex.ofReal_ne_zero.mpr hC.ne', fun f y => hi f f.2 y⟩

theorem onto : Function.Surjective (pairingFourierSB ψ hs hn dY) := by
  let A := pairingFourierSB ψ hs hn dY
  obtain ⟨C, hC, h2⟩ := inversion ψ hs hn dY
  intro f
  have h4 : A (A (A (A f))) = (C * C) • f := by
    refine Subtype.ext (funext fun y => ?_)
    change A (A (A (A f))) y = C * C * f y
    rw [h2, h2, neg_neg, mul_assoc]
  refine ⟨(C * C)⁻¹ • A (A (A f)), ?_⟩
  change A _ = f
  rw [map_smul, h4, inv_smul_smul₀ (mul_ne_zero hC hC)]

/-- Every test supported in the annihilator belongs to the Fourier image of the level. -/
theorem localRange (L : AddSubgroup Y) (hc : IsCompact (L : Set Y)) :
    ∃ U : Set Y, IsOpen U ∧ 0 ∈ U ∧ ∀ f : SchwartzBruhat Y, Function.support f ⊆ U →
      f ∈ LinearMap.range ((pairingFourierSB ψ hs hn dY).comp (latticeInvariantTests L).subtype) := by
  let B := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let U := B.annihilator (L : Set Y)
  refine ⟨U, B.isOpen_annihilator hc, U.zero_mem, ?_⟩
  intro f hf
  obtain ⟨b, rfl⟩ := onto ψ hs hn dY f
  refine ⟨⟨b, ?_⟩, rfl⟩
  obtain ⟨C, hC, h2⟩ := inversion ψ hs hn dY
  intro z hz y
  apply mul_left_cancel₀ hC
  have hz' : -z ∈ B.annihilator (U : Set Y) := by
    apply AddSubgroup.neg_mem
    exact B.mem_annihilator.mpr fun x hx => (B.symm x z).trans (B.mem_annihilator.mp hx z hz)
  have hi := Tempered.HoweGerm.onLattice ψ hs hn dY (1 : Fˣ) (U : Set Y)
    (pairingFourierSB ψ hs hn dY b) (fun x hx => by rw [inv_one, one_smul]; exact hf hx)
    (-z) hz' (-y)
  rw [scalarDilation_apply, scalarDilation_apply, inv_one, one_smul, one_smul,
    h2, h2, neg_add, neg_neg, neg_neg] at hi
  exact hi

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F Y]
  [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]

variable (p : Fˣ)

def dilates (p : Fˣ) (D : Distribution Y) (n : ℕ) : Distribution Y :=
  D.comp (scalarDilation (p ^ n)).toLinearMap

theorem dilates_shift (D : Distribution Y) (n : ℕ) (f : SchwartzBruhat Y) :
    dilates p D n (scalarDilation p f) = dilates p D (n + 1) f := by
  change D (scalarDilation (p ^ n) (scalarDilation p f)) = D (scalarDilation (p ^ (n + 1)) f)
  congr 1
  ext y
  rw [scalarDilation_apply, scalarDilation_apply, scalarDilation_apply, pow_succ, mul_inv_rev, mul_smul]

theorem pow_dilate (n : ℕ) (f : SchwartzBruhat Y) :
    ((scalarDilation p).toLinearMap ^ n) f = scalarDilation (p ^ n) f := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext y
    simp only [LinearEquiv.coe_coe, scalarDilation_apply, pow_succ' p, mul_inv_rev, mul_smul]

theorem shrink (hp : Tendsto (fun n : ℕ => (p : F) ^ n) atTop (𝓝 0))
    {U : Set Y} (hu : U ∈ 𝓝 (0 : Y)) {K : Set Y} (hk : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ f : SchwartzBruhat Y, Function.support f ⊆ K →
      Function.support (scalarDilation (p ^ n) f) ⊆ U := by
  obtain ⟨V, hv, ho, h0⟩ := mem_nhds_iff.mp hu
  have hop : IsOpen {z : F × Y | z.1 • z.2 ∈ V} := ho.preimage (continuous_fst.smul continuous_snd)
  have hs : ({0} : Set F) ×ˢ K ⊆ {z : F × Y | z.1 • z.2 ∈ V} := by
    rintro ⟨x, y⟩ ⟨(rfl : x = 0), _⟩
    simpa using h0
  obtain ⟨A, B, ha, _, ha0, hb, hab⟩ := generalized_tube_lemma isCompact_singleton hk hop hs
  filter_upwards [hp.eventually (ha.mem_nhds (ha0 (Set.mem_singleton 0)))] with n hn f hf y hy
  have hmem := hab (a := ((p : F) ^ n, (p ^ n)⁻¹ • y)) ⟨hn, hb (hf hy)⟩
  change (p : F) ^ n • ((p ^ n)⁻¹ • y) ∈ V at hmem
  rw [← Units.val_pow_eq_pow_val, ← Units.smul_def, smul_inv_smul] at hmem
  exact hv hmem

end Tests

section Actions
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
  [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
  [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]
  (ψ : UnitaryAdditiveCharacter F) {β : LinearMap.BilinForm F Y}
  (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)
  {p : Fˣ} (hp : Tendsto (fun n : ℕ => (p : F) ^ n) atTop (𝓝 0))
  {D : Distribution Y}

include hp in
private theorem level_covariance (U : Set Y) (hu : U ∈ 𝓝 (0 : Y))
    (G : Set ((Y → Y) × ℂ))
    (hG : ∀ u ∈ G, ∃ g : Y ≃ₗ⁅F⁆ Y, u.1 = ⇑g ∧
      (∀ y z, β (g y) (g z) = β y z) ∧ ScalesOn D U g u.2) :
    LevelCovariance (fun n => (dilates p D n).comp (pairingFourierSB ψ hs hn dY)) G := by
  intro L ho hc
  let B := isSelfDualBicharacter_pairingCharacter ψ hs hn
  filter_upwards [shrink p hp hu (B.isCompact_annihilator_compactOpen L ho hc)] with n h
  intro u hu' f hf b hb he
  obtain ⟨g, hg, hi, hscl⟩ := hG u hu'
  rw [hg] at he
  let A := pairingFourierSB ψ hs hn dY
  have hsupport (φ : SchwartzBruhat Y) (hφ : φ ∈ latticeInvariantTests L) :
      Function.support (scalarDilation (p ^ n) (A φ)) ⊆ U := by
    apply h
    intro y hy
    by_contra hnot
    exact hy (BicharacterFourier.Internal.bicharacterFourier_eq_zero dY.measure B
      (M := (L : Set Y)) (f := φ) hφ hnot)
  refine hscl _ _ (hsupport f hf) (hsupport b hb) ?_
  intro y
  simp only [LinearEquiv.coe_coe, scalarDilation_apply, Units.smul_def, ← map_smul g]
  exact fourier_action ψ hs hn dY g hi f b he _

variable [CharZero F] (hβ : β.lieInvariant Y) (hD : InnerGerm F D)
include hp hβ hD

theorem levels :
    InnerLevels F (fun n => (dilates p D n).comp (pairingFourierSB ψ hs hn dY)) := by
  obtain ⟨⟨U, hu, he⟩, ht⟩ := hD
  let G : Set ((Y → Y) × ℂ) := {u | ∃ g : Y ≃ₗ⁅F⁆ Y, u.1 = ⇑g ∧
      (∀ y z, β (g y) (g z) = β y z) ∧ ScalesOn D U g u.2}
  refine ⟨G, level_covariance ψ hs hn dY hp U hu G (fun _ h => h), ?_, ?_⟩
  · filter_upwards [he, inner_preserves hβ] with x hx hi
    obtain ⟨g, hg, hscl⟩ := hx
    exact ⟨g, hg, g, rfl, hi g hg, hscl⟩
  · intro h z w tr t
    obtain ⟨g, hg, V, hv, c, hc, hscl⟩ := ht h z w tr t
    refine ⟨g, hg, c, hc, level_covariance ψ hs hn dY hp V hv _ ?_⟩
    rintro _ (rfl : _ = (⇑g, c))
    exact ⟨g, rfl, triple_preserves hβ tr t g hg, hscl⟩

omit hβ hD [CharZero F] [MeasurableSpace Y] [BorelSpace Y] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [FiniteDimensional F Y] [IsTopologicalAddGroup Y] in
private theorem scales_tail {d : Distribution Y}
    (hd : d ∈ (tailKernel (dilates p D)).dualAnnihilator)
    {U : Set Y} (hu : U ∈ 𝓝 (0 : Y)) {g : Y ≃ₗ⁅F⁆ Y} {c : ℂ} (h : ScalesOn D U g c) :
    ScalesOn d Set.univ g c := by
  intro f b _ _ he
  have hmem : b - c • f ∈ tailKernel (dilates p D) := by
    change ∀ᶠ n in atTop, dilates p D n (b - c • f) = 0
    filter_upwards [shrink p hp hu (isCompact_support f), shrink p hp hu (isCompact_support b)]
      with n hf hb
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    refine h _ _ (hf f Set.Subset.rfl) (hb b Set.Subset.rfl) ?_
    intro y
    simp only [LinearEquiv.coe_coe, scalarDilation_apply, he, Units.smul_def, map_smul g]
  have hz := (Submodule.mem_dualAnnihilator _).mp hd _ hmem
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz

omit [IsTopologicalAddGroup Y] in
theorem symmetries {d : Distribution Y} (hd : d ∈ (tailKernel (dilates p D)).dualAnnihilator) :
    InnerActions F (ScalesOn d Set.univ) ∧
      InnerActions F (ScalesOn (d.comp (pairingFourierSB ψ hs hn dY)) Set.univ) := by
  have both (g : Y ≃ₗ⁅F⁆ Y) (hg : ∀ x y, β (g x) (g y) = β x y) {U : Set Y}
      (hu : U ∈ 𝓝 (0 : Y)) {c : ℂ} (h : ScalesOn D U g c) :
      ScalesOn d Set.univ g c ∧
      ScalesOn (d.comp (pairingFourierSB ψ hs hn dY)) Set.univ g c := by
    have h' := scales_tail hp hd hu h
    exact ⟨h', fun f b _ _ he => h' _ _ (Set.subset_univ _) (Set.subset_univ _)
      (fourier_action ψ hs hn dY g hg f b he)⟩
  obtain ⟨⟨U, hu, he⟩, ht⟩ := hD
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · filter_upwards [he, inner_preserves hβ] with x hx hi
    obtain ⟨g, hg, hscl⟩ := hx
    exact ⟨g, hg, (both g (hi g hg) hu hscl).1⟩
  · intro h z w tr t
    obtain ⟨g, hg, V, hv, c, hc, hscl⟩ := ht h z w tr t
    exact ⟨g, hg, c, hc, (both g (triple_preserves hβ tr t g hg) hv hscl).1⟩
  · filter_upwards [he, inner_preserves hβ] with x hx hi
    obtain ⟨g, hg, hscl⟩ := hx
    exact ⟨g, hg, (both g (hi g hg) hu hscl).2⟩
  · intro h z w tr t
    obtain ⟨g, hg, V, hv, c, hc, hscl⟩ := ht h z w tr t
    exact ⟨g, hg, c, hc, (both g (triple_preserves hβ tr t g hg) hv hscl).2⟩

end Actions
end Langlands.Endoscopy.LieTrace.ConicGerm
