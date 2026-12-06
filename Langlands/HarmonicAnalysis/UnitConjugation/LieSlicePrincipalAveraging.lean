import Langlands.HarmonicAnalysis.Distribution.PrincipalProductAveraging
import Langlands.HarmonicAnalysis.UnitConjugation.SliceUnitCentralizers

/-! # Principal fiber averaging for the Lie algebra conjugation map -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Set _root_.Topology

universe u v

section InvariantSubset

variable {R : Type v} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Saturations are invariant under conjugation. -/
theorem conjugationSaturation_invariant (V : Set R) (g : Rˣ) {x : R}
    (hx : x ∈ conjugationSaturation V) : conjugationHomeomorph g x ∈ conjugationSaturation V := by
  obtain ⟨h, y, hy, rfl⟩ := mem_conjugationSaturation_iff.mp hx
  exact mem_conjugationSaturation_iff.mpr ⟨g * h, y, hy, conjugationHomeomorph_mul g h y⟩

/-- Restriction of unit conjugation to an invariant subset. -/
def conjugationHomeomorphOn (V : Set R)
    (hV : ∀ g : Rˣ, ∀ x ∈ V, conjugationHomeomorph g x ∈ V) (g : Rˣ) : V ≃ₜ V where
  toFun x := ⟨conjugationHomeomorph g x.val, hV g x.val x.property⟩
  invFun x := ⟨conjugationHomeomorph g⁻¹ x.val, hV g⁻¹ x.val x.property⟩
  left_inv x := Subtype.ext (by
    change conjugationHomeomorph g⁻¹ (conjugationHomeomorph g x.val) = x.val
    rw [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one])
  right_inv x := Subtype.ext (by
    change conjugationHomeomorph g (conjugationHomeomorph g⁻¹ x.val) = x.val
    rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one])
  continuous_toFun := ((conjugationHomeomorph g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((conjugationHomeomorph g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem conjugationHomeomorphOn_apply_val (V : Set R)
    (hV : ∀ g : Rˣ, ∀ x ∈ V, conjugationHomeomorph g x ∈ V) (g : Rˣ) (x : V) :
    (conjugationHomeomorphOn V hV g x).val = conjugationHomeomorph g x.val := rfl

end InvariantSubset

section Slice

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A] [IsTopologicalRing A]
  (B : Subalgebra F A) (U : Set B)

local notation "Ω" => conjugationSaturation (Subtype.val '' U : Set A)

/-- The Lie algebra conjugation map with codomain restricted to the slice saturation. -/
def sliceConjugationToSaturation (p : Aˣ × U) : Ω :=
  ⟨conjugationHomeomorph p.1 p.2.val.val,
    mem_conjugationSaturation_iff.mpr ⟨p.1, p.2.val.val, ⟨p.2.val, p.2.property, rfl⟩, rfl⟩⟩

@[simp] theorem sliceConjugationToSaturation_val (p : Aˣ × U) :
    (sliceConjugationToSaturation B U p).val = conjugationHomeomorph p.1 p.2.val.val := rfl

theorem sliceConjugationToSaturation_surjective : Surjective (sliceConjugationToSaturation B U) := by
  intro x
  obtain ⟨g, _, ⟨y, hy, rfl⟩, h⟩ := mem_conjugationSaturation_iff.mp x.property
  exact ⟨(g, ⟨y, hy⟩), Subtype.ext h⟩

theorem sliceConjugationToSaturation_mul (k g : Aˣ) (y : U) :
    sliceConjugationToSaturation B U (k * g, y) =
      conjugationHomeomorphOn Ω (fun h _ hX => conjugationSaturation_invariant _ h hX) k
        (sliceConjugationToSaturation B U (g, y)) :=
  Subtype.ext (conjugationHomeomorph_mul k g y.val.val)

variable [IsTopologicalRing B]

/-- Transporter control identifies the fibers of the conjugation map with the diagonal
orbits of the slice unit group. -/
theorem sliceConjugationToSaturation_fibers
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (p q : Aˣ × U) :
    sliceConjugationToSaturation B U p = sliceConjugationToSaturation B U q ↔
      ∃ h : Bˣ, q = (p.1 * Units.map B.val.toMonoidHom h, conjugationHomeomorphOn U hInv h⁻¹ p.2) := by
  rcases p with ⟨g, x⟩
  rcases q with ⟨k, y⟩
  let j := Units.map B.val.toMonoidHom
  constructor
  · intro h
    have he : conjugationHomeomorph g x.val.val = conjugationHomeomorph k y.val.val :=
      congrArg Subtype.val h
    have hgy : conjugationHomeomorph (g⁻¹ * k) y.val.val = x.val.val := by
      rw [conjugationHomeomorph_mul, ← he, ← conjugationHomeomorph_mul,
        inv_mul_cancel, conjugationHomeomorph_one]
    have hkx : conjugationHomeomorph (k⁻¹ * g) x.val.val = y.val.val := by
      rw [conjugationHomeomorph_mul, he, ← conjugationHomeomorph_mul,
        inv_mul_cancel, conjugationHomeomorph_one]
    let h : Bˣ :=
      { val := ⟨(g⁻¹ * k : Aˣ).val, hTransport _ _ _ y.property x.property hgy⟩
        inv := ⟨(k⁻¹ * g : Aˣ).val, hTransport _ _ _ x.property y.property hkx⟩
        val_inv := Subtype.ext (by
          change ((g⁻¹ * k : Aˣ).val * (k⁻¹ * g : Aˣ).val : A) = 1
          have hk : g⁻¹ * k * (k⁻¹ * g) = (1 : Aˣ) := by group
          rw [← Units.val_mul, hk, Units.val_one])
        inv_val := Subtype.ext (by
          change ((k⁻¹ * g : Aˣ).val * (g⁻¹ * k : Aˣ).val : A) = 1
          have hk : k⁻¹ * g * (g⁻¹ * k) = (1 : Aˣ) := by group
          rw [← Units.val_mul, hk, Units.val_one]) }
    have hj : j h = g⁻¹ * k := Units.ext rfl
    have hjinv : j h⁻¹ = k⁻¹ * g := by rw [map_inv, hj, mul_inv_rev, inv_inv]
    refine ⟨h, Prod.ext ?_ ?_⟩
    · change k = g * j h
      rw [hj, mul_inv_cancel_left]
    · apply Subtype.ext
      apply Subtype.ext
      change y.val.val = conjugationHomeomorph (j h⁻¹) x.val.val
      rw [hjinv, hkx]
  · rintro ⟨h, he⟩
    have hk : k = g * j h := congrArg Prod.fst he
    have hy : y.val.val = conjugationHomeomorph (j h⁻¹) x.val.val :=
      congrArg (fun z : Aˣ × U => z.2.val.val) he
    apply Subtype.ext
    change conjugationHomeomorph g x.val.val = conjugationHomeomorph k y.val.val
    rw [hk, hy, ← conjugationHomeomorph_mul, map_inv, mul_assoc, mul_inv_cancel, mul_one]

variable [T2Space A] [LocallyCompactSpace Aˣ] [T2Space Aˣ] [TotallyDisconnectedSpace Aˣ]
  [LocallyCompactSpace U] [TotallyDisconnectedSpace U]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- Transporter control makes the fibers of the slice conjugation map principal, yielding
a surjective test map by integration over the slice unit group. -/
theorem exists_lieSlicePrincipalAveraging (hB : IsClosed (B : Set A))
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (μ : Measure Bˣ) [μ.IsHaarMeasure] :
    ∃ P : SchwartzBruhat (Aˣ × U) →ₗ[ℂ] SchwartzBruhat Ω, Surjective P ∧
      ∀ a (g : Aˣ) (y : U), P a (sliceConjugationToSaturation B U (g, y)) =
        ∫ h, a (g * Units.map B.val.toMonoidHom h, conjugationHomeomorphOn U hInv h⁻¹ y) ∂μ := by
  let π := sliceConjugationToSaturation B U
  let β := conjugationHomeomorphOn U hInv
  have hβ : Continuous (fun p : Bˣ × U => β p.1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : Bˣ × U => (p.1 : B) * p.2.val * (p.1⁻¹ : Bˣ).val)
    exact ((Units.continuous_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp continuous_fst)
  have hπ : Continuous π := by
    apply Continuous.subtype_mk
    exact ((Units.continuous_val.comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp continuous_fst)
  have hπo : IsOpenMap π := by
    intro V hV
    have he : π '' V = (Subtype.val : Ω → A) ⁻¹'
        ((fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val) '' V) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, Subtype.ext h⟩
    rw [he]
    exact (hOpen _ hV).preimage continuous_subtype_val
  exact SchwartzBruhat.exists_principalProductAveraging _ (isClosedEmbedding_unitsMap B hB) β hβ
    (fun y => Subtype.ext (conjugationHomeomorph_one y.val))
    (fun a b y => Subtype.ext (conjugationHomeomorph_mul a b y.val))
    π hπ hπo (sliceConjugationToSaturation_surjective B U)
    (sliceConjugationToSaturation_fibers B U hInv hTransport) μ

end Slice

/-- A slice with transporter control has a surjective principal test pushforward
onto its conjugation saturation whenever the slice conjugation map is open. -/
def LieSlicePrincipalAveragingStatement : Prop :=
  ∀ {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (B : Subalgebra F A) [IsTopologicalRing B] (U : Set B)
    [LocallyCompactSpace Aˣ] [T2Space Aˣ] [TotallyDisconnectedSpace Aˣ]
    [LocallyCompactSpace U] [TotallyDisconnectedSpace U]
    [MeasurableSpace Bˣ] [BorelSpace Bˣ],
    IsClosed (B : Set A) →
    IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val) →
    ∀ (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U),
    (∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B) →
    ∀ (μ : Measure Bˣ) [μ.IsHaarMeasure],
    ∃ P : SchwartzBruhat (Aˣ × U) →ₗ[ℂ]
        SchwartzBruhat (conjugationSaturation (Subtype.val '' U : Set A)),
      Surjective P ∧ ∀ a (g : Aˣ) (y : U), P a (sliceConjugationToSaturation B U (g, y)) =
        ∫ h, a (g * Units.map B.val.toMonoidHom h, conjugationHomeomorphOn U hInv h⁻¹ y) ∂μ

theorem lieSlicePrincipalAveraging : LieSlicePrincipalAveragingStatement.{u, v} := by
  intro F _ A _ _ _ _ _ B _ U _ _ _ _ _ _ _ hB hOpen hInv hTransport μ _
  exact exists_lieSlicePrincipalAveraging B U hB hOpen hInv hTransport μ

end Langlands.HarmonicAnalysis.UnitConjugation
