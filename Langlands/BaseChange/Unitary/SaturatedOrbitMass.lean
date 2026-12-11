import Langlands.BaseChange.Unitary.KottwitzUnitOrbitFormula
import Langlands.BaseChange.Unitary.KottwitzFixedPointStatement

/-! # Orbit mass sums and orbital integrals of saturated indicators -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open Langlands.QuotientIntegration Langlands.TraceFormula
open Function MeasureTheory MeasureTheory.Measure Set
open TopologicalSpace
open scoped ENNReal

section OrbitMass

variable {P : Type*} [Group P] (X : Type*) [MulAction P X]

/-- The sum over the orbits of the inverse masses of the stabilizers of chosen points. -/
def orbitMassSum [MeasurableSpace P] (m : Measure P) : ℝ≥0∞ :=
  ∑' o : Quotient (MulAction.orbitRel P X), (m (MulAction.stabilizer P o.out : Set P))⁻¹

variable {X}

/-- A two-sided invariant measure gives conjugate stabilizers the same mass. -/
theorem measure_stabilizer_smul [MeasurableSpace P] [MeasurableMul P] (m : Measure P)
    [m.IsMulLeftInvariant] [m.IsMulRightInvariant] (p : P) (x : X) :
    m (MulAction.stabilizer P (p • x) : Set P) = m (MulAction.stabilizer P x : Set P) := by
  have hs : (MulAction.stabilizer P (p • x) : Set P) =
      (fun h => p⁻¹ * h * p) ⁻¹' (MulAction.stabilizer P x : Set P) := by
    ext h
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mem_preimage, mul_smul,
      inv_smul_eq_iff]
  rw [hs, show (fun h => p⁻¹ * h * p) = (fun h => h * p) ∘ (fun h => p⁻¹ * h) from rfl,
    preimage_comp, measure_preimage_mul, measure_preimage_mul_right]

/-- Orbit mass sums agree along an equivariant bijection whose group isomorphism
transports the measures. -/
theorem orbitMassSum_congr {Q : Type*} [Group Q] {Y : Type*} [MulAction Q Y]
    [MeasurableSpace P] [MeasurableSpace Q] [MeasurableMul Q]
    (m : Measure P) (m' : Measure Q) [m'.IsMulLeftInvariant] [m'.IsMulRightInvariant]
    (e : X ≃ Y) (f : P ≃* Q) (he : ∀ p x, e (p • x) = f p • e x)
    (hm : ∀ A : Set Q, m' A = m (f ⁻¹' A)) :
    orbitMassSum X m = orbitMassSum Y m' := by
  let E := equivOrbitQuotients e f he
  unfold orbitMassSum
  rw [← E.tsum_eq]
  refine tsum_congr fun o => ?_
  congr 1
  have hrel : MulAction.orbitRel Q Y (E o).out (e o.out) := by
    apply Quotient.exact
    rw [Quotient.out_eq]
    conv_lhs => rw [← Quotient.out_eq o]
    rfl
  obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
  rw [← hq, measure_stabilizer_smul, hm]
  congr 1
  ext p
  simp only [mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← he]
  exact e.injective.eq_iff.symm

end OrbitMass

section Saturated

variable {G : Type*} [Group G] (θ : G →* G) (δ : G)

/-- The cosets `xK` with a representative whose twisted conjugate lies in `S`, with the left
action of the twisted centralizer. For `S = K` these are the fixed cosets. -/
def saturatedFixedCosets (K : Subgroup G) (S : Set G) :
    SubMulAction (twistedCentralizer θ δ) (G ⧸ K) where
  carrier := {q | ∃ x : G, QuotientGroup.mk x = q ∧ twistedConj θ x δ ∈ S}
  smul_mem' h q := by
    rintro ⟨x, rfl, hx⟩
    exact ⟨(h : G) * x, rfl, by simpa only [twistedConj_apply, twistedConj_left_mul] using hx⟩

/-- The saturated coset represented by an element whose twisted conjugate lies in `S`. -/
def saturatedCosetOfRep (K : Subgroup G) (S : Set G) (x : G) (hx : twistedConj θ x δ ∈ S) :
    saturatedFixedCosets θ δ K S := ⟨QuotientGroup.mk x, ⟨x, rfl, hx⟩⟩

theorem smul_fixes_saturatedCosetOfRep_iff (K : Subgroup G) (S : Set G) (x : G)
    (hx : twistedConj θ x δ ∈ S) (h : twistedCentralizer θ δ) :
    h • saturatedCosetOfRep θ δ K S x hx = saturatedCosetOfRep θ δ K S x hx ↔
      x⁻¹ * (h : G) * x ∈ K := by
  rw [Subtype.ext_iff]
  change (QuotientGroup.mk ((h : G) * x) : G ⧸ K) = QuotientGroup.mk x ↔ _
  rw [eq_comm, QuotientGroup.eq, ← mul_assoc]

theorem orbitRel_saturatedCosetOfRep_iff (K : Subgroup G) (S : Set G) (x y : G)
    (hx : twistedConj θ x δ ∈ S) (hy : twistedConj θ y δ ∈ S) :
    MulAction.orbitRel (twistedCentralizer θ δ) (saturatedFixedCosets θ δ K S)
      (saturatedCosetOfRep θ δ K S x hx) (saturatedCosetOfRep θ δ K S y hy) ↔
    DoubleCoset.mk (twistedCentralizer θ δ) K x = DoubleCoset.mk (twistedCentralizer θ δ) K y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h, hh⟩
    have he : (QuotientGroup.mk ((h : G) * y) : G ⧸ K) = QuotientGroup.mk x :=
      congrArg Subtype.val hh
    symm
    exact DoubleCoset.eq.mpr ⟨h, h.property, ((h : G) * y)⁻¹ * x,
      QuotientGroup.eq.mp he, by group⟩
  · intro h
    obtain ⟨c, hc, k, hk, rfl⟩ := DoubleCoset.eq.mp h.symm
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    exact (QuotientGroup.mk_mul_of_mem (c * y) hk).symm

variable {θ δ} in
/-- Twisted conjugation by the level preserves a saturated set in both directions. -/
theorem twistedConj_mem_saturated_iff {K : Subgroup G} {S : Set G}
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S) {x y : G}
    (hxy : DoubleCoset.mk (twistedCentralizer θ δ) K x =
      DoubleCoset.mk (twistedCentralizer θ δ) K y) :
    twistedConj θ y δ ∈ S ↔ twistedConj θ x δ ∈ S := by
  obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.eq.mp hxy
  have hconj : twistedConj θ (h * x * k) δ = k⁻¹ * twistedConj θ x δ * θ k := by
    rw [mul_assoc, ← twistedConj_mul, twistedConj_apply θ h δ, hh, ← twistedConj_mul]
    rfl
  rw [hconj]
  constructor
  · intro hs
    have := hS k⁻¹ (K.inv_mem hk) _ hs
    have hk' : k⁻¹⁻¹ * (k⁻¹ * twistedConj θ x δ * θ k) * θ k⁻¹ = twistedConj θ x δ := by
      rw [map_inv]; group
    rwa [hk'] at this
  · exact hS k hk _

/-- Double cosets whose twisted conjugates lie in `S`. -/
def saturatedDoubleCosets [TopologicalSpace G] (K : OpenSubgroup G) (S : Set G) :=
  {d : DoubleCoset.Quotient (twistedCentralizer θ δ : Set G) (K : Set G) //
    twistedConj θ d.out δ ∈ S}

/-- The contributing double cosets are the orbits on the saturated cosets. -/
def saturatedDoubleCosetsEquiv [TopologicalSpace G] (K : OpenSubgroup G) (S : Set G)
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S) :
    saturatedDoubleCosets θ δ K S ≃
      Quotient (MulAction.orbitRel (twistedCentralizer θ δ)
        (saturatedFixedCosets θ δ K.toSubgroup S)) := by
  let f (d : saturatedDoubleCosets θ δ K S) :=
    Quotient.mk (MulAction.orbitRel (twistedCentralizer θ δ)
      (saturatedFixedCosets θ δ K.toSubgroup S))
      (saturatedCosetOfRep θ δ K.toSubgroup S d.val.out d.property)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    have he := (orbitRel_saturatedCosetOfRep_iff θ δ K.toSubgroup S _ _ x.property
      y.property).mp (Quotient.exact h)
    simpa only [DoubleCoset.out_eq'] using he
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    obtain ⟨y, hy, hy'⟩ := x.property
    let d := DoubleCoset.mk (twistedCentralizer θ δ) K.toSubgroup y
    have hd : twistedConj θ d.out δ ∈ S :=
      (twistedConj_mem_saturated_iff hS (DoubleCoset.out_eq' d).symm).mpr hy'
    refine ⟨⟨d, hd⟩, ?_⟩
    have he : saturatedCosetOfRep θ δ K.toSubgroup S y hy' = x := Subtype.ext hy
    rw [← he]
    apply Quotient.sound
    exact (orbitRel_saturatedCosetOfRep_iff θ δ K.toSubgroup S _ _ hd hy').mpr
      (DoubleCoset.out_eq' d)

theorem saturatedDoubleCosetsEquiv_apply [TopologicalSpace G] (K : OpenSubgroup G) (S : Set G)
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S)
    (d : saturatedDoubleCosets θ δ K S) :
    saturatedDoubleCosetsEquiv θ δ K S hS d =
      Quotient.mk _ (saturatedCosetOfRep θ δ K.toSubgroup S d.val.out d.property) := rfl

theorem stabilizer_saturatedCosetOfRep (K : Subgroup G) (S : Set G) (x : G)
    (hx : twistedConj θ x δ ∈ S) :
    (MulAction.stabilizer (twistedCentralizer θ δ) (saturatedCosetOfRep θ δ K S x hx) :
      Set (twistedCentralizer θ δ)) = {h : twistedCentralizer θ δ | x⁻¹ * (h : G) * x ∈ K} := by
  ext h
  exact smul_fixes_saturatedCosetOfRep_iff θ δ K S x hx h

end Saturated

section OrbitMassReps

variable {P : Type*} [Group P] {X : Type*} [MulAction P X]

/-- An orbit mass sum may be computed with any choice of orbit representatives. -/
theorem orbitMassSum_eq_tsum_reps [MeasurableSpace P] [MeasurableMul P] (m : Measure P)
    [m.IsMulLeftInvariant] [m.IsMulRightInvariant]
    (r : Quotient (MulAction.orbitRel P X) → X)
    (hr : ∀ o, Quotient.mk (MulAction.orbitRel P X) (r o) = o) :
    orbitMassSum X m = ∑' o, (m (MulAction.stabilizer P (r o) : Set P))⁻¹ := by
  refine tsum_congr fun o => ?_
  have hrel : MulAction.orbitRel P X (r o) o.out := by
    apply Quotient.exact
    rw [hr, Quotient.out_eq]
  obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
  rw [← hp, measure_stabilizer_smul]

end OrbitMassReps

section SaturatedIntegral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (θ : G →* G) (δ : G)

/-- The union of the double coset pieces of the quotient that contribute to a saturated set. -/
def saturatedPiece (K : OpenSubgroup G) (S : Set G) : Set (LeftQuotient (twistedCentralizer θ δ)) :=
  ⋃ d : saturatedDoubleCosets θ δ K S, compactOpenDoubleCoset (twistedCentralizer θ δ) K d.val

omit [IsTopologicalGroup G] in
theorem leftQuotientMap_mem_saturatedPiece_iff (K : OpenSubgroup G) (S : Set G)
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S) (x : G) :
    leftQuotientMap (twistedCentralizer θ δ) x ∈ saturatedPiece θ δ K S ↔
      twistedConj θ x δ ∈ S := by
  simp only [saturatedPiece, mem_iUnion, leftQuotientMap_mem_compactOpenDoubleCoset]
  constructor
  · rintro ⟨d, hd⟩
    exact (twistedConj_mem_saturated_iff hS
      (hd.trans (DoubleCoset.out_eq' d.val).symm)).mp d.property
  · intro hx
    exact ⟨⟨DoubleCoset.mk (twistedCentralizer θ δ) K.toSubgroup x,
      (twistedConj_mem_saturated_iff hS (DoubleCoset.out_eq' _).symm).mpr hx⟩, rfl⟩

omit [IsTopologicalGroup G] in
theorem twistedOrbitFunction_saturated_indicator (K : OpenSubgroup G) (S : Set G)
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S) :
    twistedOrbitFunction θ δ (S.indicator (fun _ => (1 : ℂ))) =
      (saturatedPiece θ δ K S).indicator (fun _ => (1 : ℂ)) := by
  classical
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [twistedOrbitFunction_mk]
    have hmem := leftQuotientMap_mem_saturatedPiece_iff θ δ K S hS x
    change (if twistedConj θ x δ ∈ S then (1 : ℂ) else 0) =
      (if leftQuotientMap (twistedCentralizer θ δ) x ∈ saturatedPiece θ δ K S then 1 else 0)
    rw [hmem]

variable [SeparableSpace G]
variable [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
variable [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]

theorem measurableSet_saturatedPiece (K : OpenSubgroup G) (S : Set G) :
    MeasurableSet (saturatedPiece θ δ K S) := by
  let : Countable (DoubleCoset.Quotient (twistedCentralizer θ δ : Set G) (K : Set G)) :=
    countable_compactOpenDoubleCosets _ K
  let : Countable (saturatedDoubleCosets θ δ K S) := by
    dsimp [saturatedDoubleCosets]; infer_instance
  exact MeasurableSet.iUnion fun d =>
    (isOpen_compactOpenDoubleCoset _ K d.val).measurableSet

theorem measure_saturatedPiece (K : OpenSubgroup G) (S : Set G)
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) :
    ν (saturatedPiece θ δ K S) = ∑' d : saturatedDoubleCosets θ δ K S,
      ν (compactOpenDoubleCoset (twistedCentralizer θ δ) K d.val) := by
  let : Countable (DoubleCoset.Quotient (twistedCentralizer θ δ : Set G) (K : Set G)) :=
    countable_compactOpenDoubleCosets _ K
  let : Countable (saturatedDoubleCosets θ δ K S) := by
    dsimp [saturatedDoubleCosets]; infer_instance
  exact measure_iUnion (fun _ _ h => pairwiseDisjoint_compactOpenDoubleCoset _ K
    (Subtype.val_injective.ne h)) fun d =>
      (isOpen_compactOpenDoubleCoset _ K d.val).measurableSet

/-- The orbital integral of a saturated indicator is the mass of its saturated piece. -/
theorem twistedOrbitalIntegral_saturated (K : OpenSubgroup G) (S : Set G)
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S)
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) :
    twistedOrbitalIntegral θ δ ν (S.indicator (fun _ => (1 : ℂ))) =
      ((ν (saturatedPiece θ δ K S)).toReal : ℂ) := by
  rw [twistedOrbitalIntegral, twistedOrbitFunction_saturated_indicator θ δ K S hS,
    integral_indicator_const _ (measurableSet_saturatedPiece θ δ K S), measureReal_def,
    Complex.real_smul, mul_one]

theorem integrable_saturated_iff (K : OpenSubgroup G) (S : Set G)
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S)
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) :
    Integrable (twistedOrbitFunction θ δ (S.indicator (fun _ => (1 : ℂ)))) ν ↔
      ν (saturatedPiece θ δ K S) ≠ ∞ := by
  rw [twistedOrbitFunction_saturated_indicator θ δ K S hS,
    integrable_indicator_iff (measurableSet_saturatedPiece θ δ K S)]
  simp [lt_top_iff_ne_top]

end SaturatedIntegral

section SaturatedMass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
variable (θ : G →* G) (δ : G)
variable [MeasurableSpace (twistedCentralizer θ δ)] [BorelSpace (twistedCentralizer θ δ)]
variable [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
variable [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]

set_option linter.overlappingInstances false in
/-- For compatible measures the saturated piece has mass `μ(K)` times the orbit mass sum
of the saturated cosets. -/
theorem measure_saturatedPiece_eq (hC : IsClosed (twistedCentralizer θ δ : Set G))
    (K : OpenSubgroup G) (Kc : IsCompact (K : Set G)) (S : Set G)
    (hS : ∀ k ∈ K, ∀ s ∈ S, k⁻¹ * s * θ k ∈ S)
    (μ : Measure G) (m : Measure (twistedCentralizer θ δ))
    [IsHaarMeasure μ] [μ.Regular] [IsHaarMeasure m] [m.Regular] [m.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hν : IsCompatible (twistedCentralizer θ δ) μ m ν) :
    ν (saturatedPiece θ δ K S) =
      μ (K : Set G) * orbitMassSum (saturatedFixedCosets θ δ K.toSubgroup S) m := by
  classical
  let E := saturatedDoubleCosetsEquiv θ δ K S hS
  rw [measure_saturatedPiece, orbitMassSum_eq_tsum_reps m
    (fun o => saturatedCosetOfRep θ δ K.toSubgroup S (E.symm o).val.out (E.symm o).property)
    (fun o => by
      rw [← saturatedDoubleCosetsEquiv_apply θ δ K S hS, Equiv.apply_symm_apply]),
    ← ENNReal.tsum_mul_left, ← E.tsum_eq]
  refine tsum_congr fun d => ?_
  rw [Equiv.symm_apply_apply, stabilizer_saturatedCosetOfRep, ← div_eq_mul_inv]
  have hU : compactOpenDoubleCoset (twistedCentralizer θ δ) K d.val =
      compactOpenDoubleCoset (twistedCentralizer θ δ) K
        (DoubleCoset.mk (twistedCentralizer θ δ) K.toSubgroup d.val.out) := by
    rw [DoubleCoset.out_eq']
  rw [hU]
  exact IsCompatible.measure_compactOpenDoubleCoset _ μ m hC K Kc ν hν _

end SaturatedMass

section Descent

variable {G : Type*} [Group G] (θ : G →* G) (K M : Subgroup G) (t : G)

/-- The `K`-saturation of `(K ∩ M) t` under `θ`-twisted conjugation. -/
def elementarySet : Set G := {x | ∃ k ∈ K, ∃ m ∈ K ⊓ M, x = k⁻¹ * m * t * θ k}

theorem elementarySet_saturated :
    ∀ k ∈ K, ∀ s ∈ elementarySet θ K M t, k⁻¹ * s * θ k ∈ elementarySet θ K M t := by
  rintro k hk s ⟨k', hk', m, hm, rfl⟩
  exact ⟨k' * k, K.mul_mem hk' hk, m, hm, by rw [map_mul]; group⟩

theorem mul_mem_elementarySet {m : G} (hm : m ∈ K ⊓ M) : m * t ∈ elementarySet θ K M t :=
  ⟨1, K.one_mem, m, hm, by simp⟩

/-- Labesse's descent property: a twisted conjugation between two elements of `(K ∩ M) t`
is effected by an element of `M`. -/
def LeviDescent : Prop :=
  ∀ y m₁ m₂ : G, m₁ ∈ K ⊓ M → m₂ ∈ K ⊓ M → y⁻¹ * (m₁ * t) * θ y = m₂ * t → y ∈ M

variable {θ K M}

/-- The restriction of a twist preserving `M`. -/
def leviTwist (hθM : ∀ z ∈ M, θ z ∈ M) : M →* M :=
  (θ.comp M.subtype).codRestrict M fun z => hθM z z.2

@[simp] theorem leviTwist_apply (hθM : ∀ z ∈ M, θ z ∈ M) (z : M) :
    (leviTwist hθM z : G) = θ z := rfl

variable {t}

theorem leviTwist_conj (ht : ∀ z ∈ M, θ z * t = t * θ z) (z m : G) (hz : z ∈ M) :
    z⁻¹ * (m * t) * θ z = z⁻¹ * m * θ z * t :=
  calc z⁻¹ * (m * t) * θ z = z⁻¹ * m * (t * θ z) := by group
    _ = z⁻¹ * m * (θ z * t) := by rw [ht z hz]
    _ = z⁻¹ * m * θ z * t := by group

variable (hθM : ∀ z ∈ M, θ z ∈ M) (ht : ∀ z ∈ M, θ z * t = t * θ z)
  (hL : LeviDescent θ K M t) (m₀ : M) (hm₀ : (m₀ : G) ∈ K)
include ht hL hm₀

/-- The twisted centralizer of `m₀ t` lies in `M` and is the twisted centralizer of `m₀`
in `M`. -/
def leviCentralizerEquiv :
    twistedCentralizer (leviTwist hθM) m₀ ≃* twistedCentralizer θ ((m₀ : G) * t) where
  toFun z := ⟨((z : M) : G), by
    have hz : (z : M)⁻¹ * m₀ * leviTwist hθM z = m₀ := z.property
    change ((z : M) : G)⁻¹ * ((m₀ : G) * t) * θ ((z : M) : G) = (m₀ : G) * t
    rw [leviTwist_conj ht _ _ (z : M).property]
    exact congrArg (· * t) (congrArg Subtype.val hz)⟩
  invFun h := ⟨⟨h, hL h m₀ m₀ ⟨hm₀, m₀.property⟩ ⟨hm₀, m₀.property⟩ h.property⟩, by
    have hh : (h : G)⁻¹ * ((m₀ : G) * t) * θ h = (m₀ : G) * t := h.property
    apply Subtype.ext
    change (h : G)⁻¹ * m₀ * θ h = m₀
    rw [leviTwist_conj ht _ _ (hL h m₀ m₀ ⟨hm₀, m₀.property⟩ ⟨hm₀, m₀.property⟩ h.property)]
      at hh
    exact mul_right_cancel hh⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem leviCentralizerEquiv_apply (z : twistedCentralizer (leviTwist hθM) m₀) :
    (leviCentralizerEquiv hθM ht hL m₀ hm₀ z : G) = ((z : M) : G) := rfl

omit ht hL hm₀ in
/-- Inclusion of left cosets of `K ∩ M` in `M` into left cosets of `K`. -/
def leviCosetMap : M ⧸ K.comap M.subtype → G ⧸ K :=
  Quotient.map' M.subtype fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa using Subgroup.mem_comap.mp h

omit ht hL hm₀ in
@[simp] theorem leviCosetMap_mk (z : M) :
    leviCosetMap (K := K) (QuotientGroup.mk z) = QuotientGroup.mk (z : G) := rfl

omit hL hm₀ in
theorem leviCosetMap_mem (x : twistedFixedCosets (leviTwist hθM) m₀ (K.comap M.subtype)) :
    leviCosetMap x.val ∈ saturatedFixedCosets θ ((m₀ : G) * t) K (elementarySet θ K M t) := by
  obtain ⟨z, hz, hzK⟩ := x.property
  refine ⟨z, by rw [← hz]; rfl, ?_⟩
  have hzK' : (z : G)⁻¹ * m₀ * θ z ∈ K := hzK
  rw [twistedConj_apply, leviTwist_conj ht _ _ z.property]
  refine mul_mem_elementarySet θ K M t ⟨hzK', ?_⟩
  exact M.mul_mem (M.mul_mem (M.inv_mem z.property) m₀.property) (hθM _ z.property)

/-- Labesse's descent bijection between the twisted fixed cosets in the Levi and the
saturated cosets of `m₀ t`. -/
def leviCosetEquiv :
    twistedFixedCosets (leviTwist hθM) m₀ (K.comap M.subtype) ≃
      saturatedFixedCosets θ ((m₀ : G) * t) K (elementarySet θ K M t) :=
  Equiv.ofBijective (fun x => ⟨leviCosetMap x.val, leviCosetMap_mem hθM ht m₀ x⟩) <| by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have h' : leviCosetMap (K := K) x = leviCosetMap y := congrArg Subtype.val h
      apply Subtype.ext
      change x = y
      induction x using QuotientGroup.induction_on with
      | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
      rw [leviCosetMap_mk, leviCosetMap_mk, QuotientGroup.eq] at h'
      exact QuotientGroup.eq.mpr (Subgroup.mem_comap.mpr (by simpa using h'))
    · rintro ⟨q, y, hy, k, hk, m₁, hm₁, hyk⟩
      have hw : (y * k⁻¹)⁻¹ * ((m₀ : G) * t) * θ (y * k⁻¹) = m₁ * t := by
        have : y⁻¹ * ((m₀ : G) * t) * θ y = k⁻¹ * m₁ * t * θ k := hyk
        rw [map_mul, map_inv]
        calc (y * k⁻¹)⁻¹ * ((m₀ : G) * t) * (θ y * (θ k)⁻¹)
            = k * (y⁻¹ * ((m₀ : G) * t) * θ y) * (θ k)⁻¹ := by group
          _ = m₁ * t := by rw [this]; group
      have hwM := hL _ m₀ m₁ ⟨hm₀, m₀.property⟩ hm₁ hw
      let w : M := ⟨y * k⁻¹, hwM⟩
      have hwK : (w⁻¹ * m₀ * leviTwist hθM w : M) ∈ K.comap M.subtype := by
        have hw' := hw
        rw [leviTwist_conj ht _ _ hwM] at hw'
        change (y * k⁻¹)⁻¹ * m₀ * θ (y * k⁻¹) ∈ K
        rw [mul_right_cancel hw']
        exact hm₁.1
      refine ⟨⟨QuotientGroup.mk w, w, rfl, hwK⟩, Subtype.ext ?_⟩
      change QuotientGroup.mk (y * k⁻¹) = q
      rw [← hy]
      exact QuotientGroup.eq.mpr (by
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]; exact hk)

theorem leviCosetEquiv_smul (h : twistedCentralizer (leviTwist hθM) m₀)
    (x : twistedFixedCosets (leviTwist hθM) m₀ (K.comap M.subtype)) :
    leviCosetEquiv hθM ht hL m₀ hm₀ (h • x) =
      leviCentralizerEquiv hθM ht hL m₀ hm₀ h • leviCosetEquiv hθM ht hL m₀ hm₀ x := by
  obtain ⟨x, hx⟩ := x
  apply Subtype.ext
  change leviCosetMap (K := K) ((h : M) • x) = ((h : M) : G) • leviCosetMap x
  induction x using QuotientGroup.induction_on with
  | H a => rfl

end Descent

end Langlands.BaseChange.Unitary
