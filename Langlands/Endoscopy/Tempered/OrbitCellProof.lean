import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality

/-! # The orbital integral of the dual cell -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
  QuotientIntegration MulAction ActionOrbital

universe f y g

namespace OrbitCell

/-- Eventually every test equal to the indicator of `P n` has `D`-value `a n ^ d`:
the pulled-back indicator is the indicator of the image of `K n` in the stabilizer
quotient, whose volume is computed by
`measureReal_conjugateIntersection_mul_cosetImage`. -/
private theorem volume {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {Y : Type y} [TopologicalSpace Y]
    [MulAction G Y] {x : Y} {D : Distribution Y} {d : ℕ} {a : ℕ → ℂ}
    {P : ℕ → Set Y} (hp : OrbitPatch G x D d a P) (ha : ∀ n, a n ≠ 0) :
    ∀ᶠ n in atTop, ∀ φ : SchwartzBruhat Y, (∀ y, φ y = unitTest (P n) y) →
      D φ = a n ^ d := by
  let H := stabilizer G x
  obtain ⟨_, _, _, _, _, dg, _, dh, _, _, ν, m, hν, hD, hk⟩ := hp
  filter_upwards [hk] with n hn
  obtain ⟨K, ho, hc, hK, hg, hh⟩ := hn
  intro φ hφ
  have hs (g : G) : g⁻¹ • x ∈ P n ↔
      (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K 1 := by
    rw [hK]
    constructor
    · rintro ⟨k, h, he⟩
      refine ⟨k, by simpa [cosetSet] using h, Quotient.sound ?_⟩
      change QuotientGroup.rightRel H k g
      rw [QuotientGroup.rightRel_apply]
      change (g * k⁻¹) • x = x
      rw [mul_smul, he, smul_inv_smul]
    · rintro ⟨k, hk, he⟩
      have he' : QuotientGroup.rightRel H k g := Quotient.exact he
      rw [QuotientGroup.rightRel_apply] at he'
      change (g * k⁻¹) • x = x at he'
      rw [mul_smul] at he'
      refine ⟨k, by simpa [cosetSet] using hk, ?_⟩
      exact (inv_smul_smul g (k⁻¹ • x)).symm.trans (congrArg (g⁻¹ • ·) he')
  have he : orbitFunction G x φ =
      (cosetImage H K 1).indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change φ (g⁻¹ • x) = _
      rw [hφ, unitTest]
      by_cases h : g⁻¹ • x ∈ P n
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hs g).mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hs g).mpr h)]
  rw [hD, orbitalIntegral, he, integral_indicator_const (1 : ℂ)
    (isOpen_cosetImage H ho 1).measurableSet, Complex.real_smul, mul_one]
  have hvol := congrArg Complex.ofReal
    (measureReal_conjugateIntersection_mul_cosetImage H dg dh hν ho hc 1)
  have hc₁ : conjugateIntersection H K 1 = {h : H | (h : G) ∈ K} := by
    ext h
    simp [conjugateIntersection]
  have hc₂ : cosetSet K 1 = (K : Set G) := by ext g; simp [cosetSet]
  rw [hc₁, hc₂, Complex.ofReal_mul, hg, hh, pow_add] at hvol
  exact mul_left_cancel₀ (pow_ne_zero m (ha n)) hvol

variable {F : Type f} [Field F] [TopologicalSpace F]
    {Y : Type y} [AddCommGroup Y] [Module F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y]

/-- Multiplying a compact additive subgroup by scalars tending to zero eventually
places it inside any given neighborhood of zero (tube lemma). -/
private theorem shrink [IsTopologicalRing F] {t : ℕ → Fˣ}
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0))
    {L : AddSubgroup Y} (hc : IsCompact (L : Set Y)) {U : Set Y} (hu : U ∈ 𝓝 (0 : Y)) :
    ∀ᶠ n in atTop, (scaledSubgroup L (t n) : Set Y) ⊆ U := by
  obtain ⟨V, hv, hvo, hv0⟩ := mem_nhds_iff.mp hu
  let W := (fun p : F × Y => p.1 • p.2) ⁻¹' V
  have hw : IsOpen W := hvo.preimage (continuous_fst.smul continuous_snd)
  have hs : ({0} : Set F) ×ˢ (L : Set Y) ⊆ W := by
    rintro ⟨a, y⟩ ⟨ha, -⟩
    change a = 0 at ha
    change a • y ∈ V
    rwa [ha, zero_smul]
  obtain ⟨A, B, ho, -, ha, hb, hab⟩ := generalized_tube_lemma isCompact_singleton hc hw hs
  filter_upwards [ht.eventually (ho.mem_nhds (ha (Set.mem_singleton 0)))] with n hn
  intro y hy
  have hp : (t n : F) • ((t n)⁻¹ • y) ∈ V :=
    hab (a := ((t n : F), (t n)⁻¹ • y)) ⟨hn, hb hy⟩
  rw [← Units.smul_def, smul_inv_smul] at hp
  exact hv hp

/-- `scaledSubgroup L t` is the image of `L` under the homeomorphism `y ↦ t • y`. -/
private theorem image_eq [IsTopologicalRing F] (L : AddSubgroup Y) (t : Fˣ) :
    (scaledSubgroup L t : Set Y) = Homeomorph.smul t '' (L : Set Y) := by
  ext y
  change t⁻¹ • y ∈ L ↔ ∃ z ∈ L, t • z = y
  constructor
  · exact fun h => ⟨_, h, smul_inv_smul _ _⟩
  · rintro ⟨z, hz, rfl⟩
    rwa [inv_smul_smul]

/-- A difference `y - x` lies in `t` times the annihilator of `L` exactly when
`(t ^ 2)⁻¹ • (y - x)` lies in the annihilator of `t L`. -/
private theorem duality [IsTopologicalRing F] (ψ : UnitaryAdditiveCharacter F)
    {β : LinearMap.BilinForm F Y}
    (hB : IsSelfDualBicharacter (pairingCharacter ψ β))
    (L : AddSubgroup Y) (t : Fˣ) (x y : Y) :
    (t ^ 2)⁻¹ • y - (t ^ 2)⁻¹ • x ∈ hB.annihilator (scaledSubgroup L t : Set Y) ↔
      y - x ∈ scaledSubgroup (hB.annihilator (L : Set Y)) t := by
  rw [← smul_sub, hB.mem_annihilator, image_eq, Set.forall_mem_image]
  change (∀ u ∈ L, pairingCharacter ψ β (t • u) ((t ^ 2)⁻¹ • (y - x)) = 1) ↔
    ∀ u ∈ L, pairingCharacter ψ β u (t⁻¹ • (y - x)) = 1
  have h : t⁻¹ • (y - x) = t • ((t ^ 2)⁻¹ • (y - x)) := by
    rw [← mul_smul, show t * (t ^ 2)⁻¹ = t⁻¹ by group]
  have hb (u v : Y) : pairingCharacter ψ β (t • u) v = pairingCharacter ψ β u (t • v) := by
    rw [pairingCharacter, pairingCharacter, Units.smul_def, Units.smul_def,
      LinearMap.map_smul₂, LinearMap.map_smul]
  simp_rw [h, hb]

/-- The absolute value of a unit of a nonarchimedean local field is nonzero. -/
private theorem radius_ne [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (t : Fˣ) : dilationRadius t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne')

end OrbitCell
open OrbitCell

/-- Proof of `OrbitCellStatement`: the scaled lattices shrink to zero, tests equal
to the indicator of the dual cell `S n` have `D`-value one, and they eventually
have value zero for every square-homogeneous distribution whose support avoids `x`. -/
theorem orbitCell : OrbitCellStatement.{f,y,g} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ β hs hn G _ _ _ _ _ _ x D d L t hB A P S ho hc ht hd hp
  have := t2Space_of_finiteDimensional F Y
  have hscaled (n : ℕ) (φ : SchwartzBruhat Y) (hφ : ∀ y, φ y = unitTest (S n) y)
      (y : Y) : scalarDilation (t n ^ 2) φ y = unitTest (P n) y := by
    have h : (t n ^ 2)⁻¹ • y ∈ S n ↔ y ∈ P n := duality ψ hB L (t n) x y
    rw [scalarDilation_apply, hφ, unitTest, unitTest]
    by_cases hy : y ∈ P n
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h.mpr hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt h.mp hy)]
  refine ⟨?_, ?_, ?_⟩
  · intro U hu
    filter_upwards [shrink ht hc hu] with n h
    refine ⟨?_, ?_, h⟩
    · rw [image_eq]
      exact (Homeomorph.smul (t n)).isOpenMap _ ho
    · rw [image_eq]
      exact hc.image (Homeomorph.smul (t n)).continuous
  · filter_upwards [volume hp (fun n => radius_ne (t n))] with n h
    intro φ hφ
    have h' := h _ (hscaled n φ hφ)
    rw [hd] at h'
    exact mul_left_cancel₀ (pow_ne_zero d (radius_ne (t n))) (h'.trans (mul_one _).symm)
  · intro E m he hx
    have := locallyCompactSpace_of_finiteDimensional F Y
    have := IsModuleTopology.isTopologicalAddGroup F Y
    have : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
    have : TotallyDisconnectedSpace Y :=
      (finiteDimensionalCoordinates F Y).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
        (isTotallyDisconnected_of_totallyDisconnectedSpace _)
    have hA : IsCompact (A : Set Y) := hB.isCompact_annihilator_compactOpen L ho hc
    have hu : (fun y => y + x) ⁻¹' E.supportᶜ ∈ 𝓝 (0 : Y) :=
      ((E.isClosed_support.isOpen_compl).preimage (continuous_id.add continuous_const)).mem_nhds
        (by simpa using hx)
    filter_upwards [shrink ht hA hu] with n h
    intro φ hφ
    have hz : E (scalarDilation (t n ^ 2) φ) = 0 := by
      apply E.mem_supportedOn_support
      intro y hy
      rw [hscaled n φ hφ, unitTest]
      apply Set.indicator_of_notMem
      intro hmem
      have h' : y - x + x ∉ E.support := h hmem
      exact h' (by rwa [sub_add_cancel])
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero m (radius_ne (t n)))

end Langlands.Endoscopy.Tempered
