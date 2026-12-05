import Langlands.TraceFormula.CompactOpenOrbitalIntegral
import Langlands.TraceFormula.AbstractSimpleWeightedStatement
import Langlands.BaseChange.OrbitalIntegral

/-! # Orbital integrals of the conjugates of a class-separating set -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Set Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {G : Type u} [Group G]

/-- The conjugates `k⁻¹ s k` of the points `s ∈ B` by the elements `k ∈ K`. -/
def conjugationBox (K : Subgroup G) (B : Set G) : Set G :=
  {x | ∃ k ∈ K, ∃ s ∈ B, k⁻¹ * s * k = x}

theorem mem_conjugationBox_of_mem {K : Subgroup G} {B : Set G} {s : G} (hs : s ∈ B) :
    s ∈ conjugationBox K B :=
  ⟨1, K.one_mem, s, hs, by group⟩

theorem conjugationBox_mono (K : Subgroup G) {B B' : Set G} (h : B ⊆ B') :
    conjugationBox K B ⊆ conjugationBox K B' := by
  rintro x ⟨k, hk, s, hs, rfl⟩
  exact ⟨k, hk, s, h hs, rfl⟩

/-- Every point of the conjugation box is conjugate to a point of `B`. -/
theorem exists_isConj_of_mem_conjugationBox {K : Subgroup G} {B : Set G} {x : G}
    (hx : x ∈ conjugationBox K B) : ∃ s ∈ B, IsConj s x := by
  obtain ⟨k, -, s, hs, rfl⟩ := hx
  exact ⟨s, hs, isConj_iff.mpr ⟨k⁻¹, by group⟩⟩

/-- If a conjugate of `z` lies in the conjugation box, then `z` is conjugate to a point of
`B`. -/
theorem exists_isConj_of_conj_mem_conjugationBox {K : Subgroup G} {B : Set G} {z x : G}
    (hx : x⁻¹ * z * x ∈ conjugationBox K B) : ∃ s ∈ B, IsConj s z := by
  obtain ⟨s, hs, hsz⟩ := exists_isConj_of_mem_conjugationBox hx
  exact ⟨s, hs, hsz.trans (isConj_iff.mpr ⟨x, by group⟩)⟩

theorem conjugationBox_eq_image_prod (K : Subgroup G) (B : Set G) :
    conjugationBox K B = (fun p : G × G => p.1⁻¹ * p.2 * p.1) '' ((K : Set G) ×ˢ B) := by
  ext x
  constructor
  · rintro ⟨k, hk, s, hs, rfl⟩
    exact ⟨(k, s), ⟨hk, hs⟩, rfl⟩
  · rintro ⟨⟨k, s⟩, ⟨hk, hs⟩, rfl⟩
    exact ⟨k, hk, s, hs, rfl⟩

/-- The conjugation box of a compact set by a compact subgroup is compact. -/
theorem isCompact_conjugationBox [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {B : Set G} (hB : IsCompact B) :
    IsCompact (conjugationBox K B) := by
  rw [conjugationBox_eq_image_prod]
  exact (hK.prod hB).image ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)

/-- If `B` meets each conjugacy class at most once and `r ∈ B`, then `g⁻¹ r g` lies
in the conjugation box exactly when `g` is the product of an element of the
centralizer of `r` and an element of `K`. -/
theorem conj_mem_conjugationBox_iff {K : Subgroup G} {B : Set G}
    (hB : ∀ a ∈ B, ∀ b ∈ B, IsConj a b → a = b) {r : G} (hr : r ∈ B) (g : G) :
    g⁻¹ * r * g ∈ conjugationBox K B ↔
      ∃ c ∈ twistedCentralizer (MonoidHom.id G) r, ∃ k ∈ K, c * k = g := by
  constructor
  · rintro ⟨k, hk, s, hs, he⟩
    have hconj : (g * k⁻¹)⁻¹ * r * (g * k⁻¹) = s := by
      calc (g * k⁻¹)⁻¹ * r * (g * k⁻¹) = k * (g⁻¹ * r * g) * k⁻¹ := by group
        _ = k * (k⁻¹ * s * k) * k⁻¹ := by rw [he]
        _ = s := by group
    have hrs : r = s := hB r hr s hs (isConj_iff.mpr ⟨(g * k⁻¹)⁻¹, by
      rw [inv_inv]
      exact hconj⟩)
    refine ⟨g * k⁻¹, ?_, k, hk, by group⟩
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    exact hconj.trans hrs.symm
  · rintro ⟨c, hc, k, hk, rfl⟩
    rw [mem_twistedCentralizer, MonoidHom.id_apply] at hc
    refine ⟨k, hk, r, hr, ?_⟩
    calc k⁻¹ * r * k = k⁻¹ * (c⁻¹ * r * c) * k := by rw [hc]
      _ = (c * k)⁻¹ * r * (c * k) := by group

section Orbit

variable [TopologicalSpace G]

/-- With the trivial character the weighted orbital integral is the orbital integral. -/
theorem weightedOrbitalIntegral_one (r : G)
    (h : ∀ c ∈ twistedCentralizer (MonoidHom.id G) r, (1 : G →* Circle) c = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) r))) (f : G → ℂ) :
    weightedOrbitalIntegral 1 r h ν f = orbitalIntegral r ν f := by
  unfold weightedOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [twistedOrbitFunction_mk, weightedOrbitFunction_mk, MonoidHom.id_apply,
      MonoidHom.one_apply, Circle.coe_one, one_mul]

/-- The orbital integral depends only on the values of the test on the orbit. -/
theorem orbitalIntegral_congr_orbit (r : G)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) r))) {f g : G → ℂ}
    (h : ∀ x : G, f (x⁻¹ * r * x) = g (x⁻¹ * r * x)) :
    orbitalIntegral r ν f = orbitalIntegral r ν g := by
  unfold orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x => simpa only [twistedOrbitFunction_mk, MonoidHom.id_apply] using h x

/-- A test vanishing on the orbit has orbital integral zero. -/
theorem orbitalIntegral_eq_zero_of_orbit (r : G)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) r))) {f : G → ℂ}
    (h : ∀ x : G, f (x⁻¹ * r * x) = 0) :
    orbitalIntegral r ν f = 0 := by
  rw [orbitalIntegral_congr_orbit r ν (g := fun _ => 0) h]
  unfold orbitalIntegral twistedOrbitalIntegral
  have hz : twistedOrbitFunction (MonoidHom.id G) r (fun _ : G => (0 : ℂ)) = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  rw [hz, integral_zero]

end Orbit

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The points of the left quotient whose conjugates of `r` lie in the box form
the image of `K`. -/
theorem leftQuotientMap_mem_conjugationBox_iff {K : OpenSubgroup G} {B : Set G}
    (hB : ∀ a ∈ B, ∀ b ∈ B, IsConj a b → a = b) {r : G} (hr : r ∈ B) (x : G) :
    leftQuotientMap (twistedCentralizer (MonoidHom.id G) r) x ∈
        compactOpenDoubleCoset (twistedCentralizer (MonoidHom.id G) r) K
          (DoubleCoset.mk _ K.toSubgroup 1) ↔
      x⁻¹ * r * x ∈ conjugationBox K.toSubgroup B := by
  rw [leftQuotientMap_mem_compactOpenDoubleCoset, conj_mem_conjugationBox_iff hB hr]
  constructor
  · intro h
    obtain ⟨c, hc, k, hk, hx⟩ := DoubleCoset.eq.mp h.symm
    exact ⟨c, hc, k, hk, by rw [hx, mul_one]⟩
  · rintro ⟨c, hc, k, hk, rfl⟩
    exact (DoubleCoset.eq.mpr ⟨c, hc, k, hk, by rw [mul_one]⟩).symm

/-- When the character is trivial on `K` and on the centralizer of `r`, the
weighted orbit integrand of a constant on the box is that constant on the image
of `K` in the quotient. -/
theorem weightedOrbitFunction_conjugationBox (ω : G →* Circle) {K : OpenSubgroup G}
    (hωK : ∀ k ∈ K, ω k = 1) {B : Set G} (hB : ∀ a ∈ B, ∀ b ∈ B, IsConj a b → a = b)
    {r : G} (hr : r ∈ B) (hrω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) r, ω c = 1)
    (a : ℂ) :
    weightedOrbitFunction ω r hrω ((conjugationBox K.toSubgroup B).indicator fun _ => a) =
      (compactOpenDoubleCoset (twistedCentralizer (MonoidHom.id G) r) K
        (DoubleCoset.mk _ K.toSubgroup 1)).indicator fun _ => a := by
  classical
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbitFunction_mk]
    have hmem := leftQuotientMap_mem_conjugationBox_iff (K := K) hB hr x
    rw [leftQuotientMap_apply] at hmem
    by_cases hx : x⁻¹ * r * x ∈ conjugationBox K.toSubgroup B
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
      obtain ⟨c, hc, k, hk, rfl⟩ := (conj_mem_conjugationBox_iff hB hr x).mp hx
      have hk' : ω k = 1 := hωK k hk
      simp only [map_mul, hrω c hc, hk', mul_one, Circle.coe_one, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hmem.mp h)), mul_zero]

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The weighted orbital integral of a constant on the conjugation box, at a point
of the class-separating set, is the constant times the mass of `K` divided by the
mass of its intersection with the centralizer. -/
theorem weightedOrbitalIntegral_conjugationBox (ω : G →* Circle) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (hωK : ∀ k ∈ K, ω k = 1) {B : Set G}
    (hB : ∀ a ∈ B, ∀ b ∈ B, IsConj a b → a = b) {r : G} (hr : r ∈ B)
    (hrω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) r, ω c = 1)
    (hC : IsClosed (twistedCentralizer (MonoidHom.id G) r : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (τ : Measure (twistedCentralizer (MonoidHom.id G) r)) [τ.IsHaarMeasure] [τ.Regular]
    [τ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) r)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id G) r) μG τ ν) (a : ℂ) :
    weightedOrbitalIntegral ω r hrω ν ((conjugationBox K.toSubgroup B).indicator fun _ => a) =
      (μG (K : Set G) / τ {h | (h : G) ∈ K}).toReal • a := by
  rw [weightedOrbitalIntegral, weightedOrbitFunction_conjugationBox ω hωK hB hr hrω a,
    integral_indicator_const a (isOpen_compactOpenDoubleCoset _ K _).measurableSet,
    measureReal_def,
    IsCompatible.measure_compactOpenDoubleCoset (twistedCentralizer (MonoidHom.id G) r) μG τ
      hC K hK ν hν 1]
  simp only [inv_one, one_mul, mul_one]

/-- The unweighted orbital integral of a constant on the conjugation box. -/
theorem orbitalIntegral_conjugationBox {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    {B : Set G} (hB : ∀ a ∈ B, ∀ b ∈ B, IsConj a b → a = b) {r : G} (hr : r ∈ B)
    (hC : IsClosed (twistedCentralizer (MonoidHom.id G) r : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (τ : Measure (twistedCentralizer (MonoidHom.id G) r)) [τ.IsHaarMeasure] [τ.Regular]
    [τ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) r)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id G) r) μG τ ν) (a : ℂ) :
    orbitalIntegral r ν ((conjugationBox K.toSubgroup B).indicator fun _ => a) =
      (μG (K : Set G) / τ {h | (h : G) ∈ K}).toReal • a := by
  have h := weightedOrbitalIntegral_conjugationBox (1 : G →* Circle) hK
    (fun k _ => MonoidHom.one_apply k) hB hr (fun c _ => MonoidHom.one_apply c) hC μG τ ν hν a
  rwa [weightedOrbitalIntegral_one] at h

end Langlands.BaseChange
