import Langlands.HarmonicAnalysis.UnitConjugation.LieSlicePrincipalAveraging
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Principal fiber averaging on a Lie algebra slice for an open subgroup -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Set _root_.Topology

universe u v

section InvariantSubset

variable {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  {Γ : Subgroup Aˣ} {V : Set A}

theorem conjugation_mem_iff_of_subgroup_invariant
    (hV : ∀ g : Γ, ∀ x ∈ V, conjugationHomeomorph g.val x ∈ V) (g : Γ) (x : A) :
    conjugationHomeomorph g.val x ∈ V ↔ x ∈ V := by
  refine ⟨fun h => ?_, hV g x⟩
  have h' := hV g⁻¹ _ h
  change conjugationHomeomorph g.val⁻¹ (conjugationHomeomorph g.val x) ∈ V at h'
  rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at h'

/-- Conjugation by a subgroup element as a homeomorphism of an invariant subset. -/
def subgroupConjugationHomeomorphOn
    (hV : ∀ g : Γ, ∀ x ∈ V, conjugationHomeomorph g.val x ∈ V) (g : Γ) : V ≃ₜ V :=
  (conjugationHomeomorph g.val).subtype fun x =>
    (conjugation_mem_iff_of_subgroup_invariant hV g x).symm

end InvariantSubset

section Slice

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A] [IsTopologicalRing A]
  (B : Subalgebra F A) (Γ : Subgroup Aˣ)

local notation "j" => Units.map B.val.toMonoidHom

/-- The pullback of a subgroup of ambient units to the units of the slice algebra. -/
def sliceUnitSubgroup : Subgroup Bˣ := Γ.comap j

/-- The inclusion of the subgroup of slice units into the ambient subgroup. -/
def sliceUnitSubgroupHom : sliceUnitSubgroup B Γ →* Γ :=
  (MonoidHom.comp j (sliceUnitSubgroup B Γ).subtype).codRestrict Γ fun h => h.property

variable (U : Set B)

/-- The saturation of the slice under the ambient subgroup. -/
def subgroupSliceSaturation : Set A :=
  range (fun p : Γ × U => conjugationHomeomorph p.1.val p.2.val.val)

local notation "Ω" => conjugationSaturation (Subtype.val '' U : Set A)
local notation "ΩΓ" => subgroupSliceSaturation B Γ U

theorem subgroupSliceSaturation_invariant (g : Γ) (x : A) (hx : x ∈ ΩΓ) :
    conjugationHomeomorph g.val x ∈ ΩΓ := by
  obtain ⟨⟨k, y⟩, rfl⟩ := hx
  exact ⟨(g * k, y), conjugationHomeomorph_mul g.val k.val y.val.val⟩

/-- The conjugation map from the ambient subgroup times the slice onto its saturation. -/
def subgroupSliceConjugationToSaturation (p : Γ × U) : ΩΓ :=
  ⟨conjugationHomeomorph p.1.val p.2.val.val, mem_range_self p⟩

theorem subgroupSliceConjugationToSaturation_surjective :
    Surjective (subgroupSliceConjugationToSaturation B Γ U) := by
  rintro ⟨x, ⟨p, rfl⟩⟩
  exact ⟨p, rfl⟩

@[simp]
theorem subgroupSliceConjugationToSaturation_val (p : Γ × U) :
    (subgroupSliceConjugationToSaturation B Γ U p).val =
      conjugationHomeomorph p.1.val p.2.val.val := rfl

variable [IsTopologicalRing B]

omit [IsTopologicalRing A] [IsTopologicalRing B] in
theorem isOpen_sliceUnitSubgroup (hΓ : IsOpen (Γ : Set Aˣ)) :
    IsOpen (sliceUnitSubgroup B Γ : Set Bˣ) :=
  hΓ.preimage (continuous_subtype_val.units_map B.val.toMonoidHom)

/-- The subgroup saturation is clopen when the full saturation is clopen and the
transporter between any two slice points lies in the slice unit group. -/
theorem isClopen_subgroupSliceSaturation [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ))
    (hΩ : IsClopen Ω)
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B) :
    IsClopen ΩΓ := by
  let π := fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val
  let K := Γ ⊔ MonoidHom.range j
  have hK : IsOpen (K : Set Aˣ) := Subgroup.isOpen_mono le_sup_left hΓ
  have hmem (p : Aˣ × U) : π p ∈ ΩΓ ↔ p.1 ∈ K := by
    constructor
    · rintro ⟨⟨g, y⟩, he⟩
      have he' : sliceConjugationToSaturation B U (g.val, y) =
          sliceConjugationToSaturation B U p := Subtype.ext he
      obtain ⟨h, hh⟩ := (sliceConjugationToSaturation_fibers B U hInv hTransport _ _).mp he'
      rw [congrArg Prod.fst hh]
      exact Subgroup.mul_mem_sup g.property (show j h ∈ MonoidHom.range j from ⟨h, rfl⟩)
    · intro hp
      obtain ⟨g, hg, _, ⟨h, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp hp
      refine ⟨(⟨g, hg⟩, conjugationHomeomorphOn U hInv h p.2), ?_⟩
      change conjugationHomeomorph g (conjugationHomeomorph (j h) p.2.val.val) = π p
      rw [← conjugationHomeomorph_mul, he]
  have hfull : range π = Ω := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (sliceConjugationToSaturation B U p).property
    · intro hx
      obtain ⟨p, hp⟩ := sliceConjugationToSaturation_surjective B U ⟨x, hx⟩
      exact ⟨p, congrArg Subtype.val hp⟩
  have hopenSat : IsOpen ΩΓ := by
    have he : ΩΓ = π '' (Prod.fst ⁻¹' (K : Set Aˣ)) := by
      ext x
      constructor
      · rintro ⟨⟨g, y⟩, rfl⟩
        exact ⟨(g.val, y), (le_sup_left : Γ ≤ K) g.property, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact (hmem p).2 hp
    rw [he]
    exact hOpen _ (hK.preimage continuous_fst)
  have hcomp : Ω \ ΩΓ = π '' (Prod.fst ⁻¹' (K : Set Aˣ)ᶜ) := by
    ext x
    rw [← hfull]
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, fun h => hp ((hmem p).2 h), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, fun h => hp ((hmem p).1 h)⟩
  refine ⟨isOpen_compl_iff.mp ?_, hopenSat⟩
  have hsub : ΩΓ ⊆ Ω := by
    rintro x ⟨⟨g, y⟩, rfl⟩
    exact (sliceConjugationToSaturation B U (g.val, y)).property
  have he : ΩΓᶜ = Ωᶜ ∪ (Ω \ ΩΓ) := by
    ext x
    constructor
    · intro h
      by_cases hx : x ∈ Ω
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl hx
    · rintro (h | h)
      · exact fun hx => h (hsub hx)
      · exact h.2
  rw [he, hcomp]
  exact hΩ.1.isOpen_compl.union (hOpen _ ((K.isClosed_of_isOpen hK).isOpen_compl.preimage continuous_fst))

variable [T2Space A] [LocallyCompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
  [LocallyCompactSpace U] [TotallyDisconnectedSpace U]
  [MeasurableSpace (sliceUnitSubgroup B Γ)] [BorelSpace (sliceUnitSubgroup B Γ)]

/-- The subgroup conjugation map has a surjective principal test pushforward obtained
by integrating along the pullback subgroup in the slice units. -/
theorem exists_subgroupLieSlicePrincipalAveraging (hB : IsClosed (B : Set A))
    (hΓ : IsOpen (Γ : Set Aˣ))
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (μ : Measure (sliceUnitSubgroup B Γ)) [μ.IsHaarMeasure] :
    ∃ P : SchwartzBruhat (Γ × U) →ₗ[ℂ] SchwartzBruhat ΩΓ, Surjective P ∧
      ∀ a (g : Γ) (y : U), P a (subgroupSliceConjugationToSaturation B Γ U (g, y)) =
        ∫ h, a (g * sliceUnitSubgroupHom B Γ h, conjugationHomeomorphOn U hInv h.val⁻¹ y) ∂μ := by
  let L := sliceUnitSubgroup B Γ
  let jΓ := sliceUnitSubgroupHom B Γ
  let π := subgroupSliceConjugationToSaturation B Γ U
  let β (h : L) := conjugationHomeomorphOn U hInv h.val
  have hj : IsClosedEmbedding jΓ := by
    have hc : IsClosedEmbedding ((Subtype.val : Γ → Aˣ) ∘ jΓ) :=
      (isClosedEmbedding_unitsMap B hB).comp
        ((L.isClosed_of_isOpen (isOpen_sliceUnitSubgroup B Γ hΓ)).isClosedEmbedding_subtypeVal)
    exact IsClosedEmbedding.of_comp IsEmbedding.subtypeVal hc
  have hβ : Continuous (fun p : L × U => β p.1 p.2) := by
    apply Continuous.subtype_mk
    have hg : Continuous fun p : L × U => p.1.val := continuous_subtype_val.comp continuous_fst
    exact ((Units.continuous_val.comp hg).mul
      (continuous_subtype_val.comp continuous_snd)).mul (Units.continuous_coe_inv.comp hg)
  have hπ : Continuous π := by
    apply Continuous.subtype_mk
    have hg : Continuous fun p : Γ × U => p.1.val := continuous_subtype_val.comp continuous_fst
    exact ((Units.continuous_val.comp hg).mul
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp hg)
  have hπo : IsOpenMap π := by
    intro V hV
    let e : Γ × U → Aˣ × U := fun p => (p.1.val, p.2)
    have he : IsOpenEmbedding e := hΓ.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have himage : π '' V = (Subtype.val : ΩΓ → A) ⁻¹'
        ((fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val) '' (e '' V)) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨e p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, hp'⟩
        exact ⟨p, hp, Subtype.ext hp'⟩
    rw [himage]
    exact (hOpen _ (he.isOpenMap _ hV)).preimage continuous_subtype_val
  have hFib (p q : Γ × U) : π p = π q ↔ ∃ h : L, q = (p.1 * jΓ h, β h⁻¹ p.2) := by
    have hfull := sliceConjugationToSaturation_fibers B U hInv hTransport
      (p.1.val, p.2) (q.1.val, q.2)
    constructor
    · intro hpq
      obtain ⟨h, hh⟩ := hfull.mp (Subtype.ext (congrArg (fun z : ΩΓ => z.val) hpq))
      have hcoe : q.1.val = p.1.val * j h := congrArg Prod.fst hh
      have hmem : j h ∈ Γ := by
        rw [← inv_mul_cancel_left p.1.val (j h), ← hcoe]
        exact Γ.mul_mem (Γ.inv_mem p.1.property) q.1.property
      refine ⟨⟨h, hmem⟩, Prod.ext ?_ ?_⟩
      · exact Subtype.ext hcoe
      · exact congrArg (Prod.snd : Aˣ × U → U) hh
    · rintro ⟨h, rfl⟩
      exact Subtype.ext (congrArg (fun z : Ω => z.val) (hfull.mpr ⟨h.val, rfl⟩))
  exact SchwartzBruhat.exists_principalProductAveraging jΓ hj β hβ
    (fun y => Subtype.ext (conjugationHomeomorph_one y.val))
    (fun a b y => Subtype.ext (conjugationHomeomorph_mul a.val b.val y.val))
    π hπ hπo (subgroupSliceConjugationToSaturation_surjective B Γ U) hFib μ

end Slice

/-- Principal test averaging on the saturation of a slice by an open subgroup of units. -/
def SubgroupLieSlicePrincipalAveragingStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (B : Subalgebra F A) [IsTopologicalRing B] (U : Set B) (Γ : Subgroup Aˣ)
    [LocallyCompactSpace Γ] [TotallyDisconnectedSpace Γ]
    [LocallyCompactSpace U] [TotallyDisconnectedSpace U]
    [MeasurableSpace (sliceUnitSubgroup B Γ)] [BorelSpace (sliceUnitSubgroup B Γ)],
    IsClosed (B : Set A) → IsOpen (Γ : Set Aˣ) →
    IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val) →
    ∀ (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U),
      (∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
        conjugationHomeomorph g x.val = y.val → (g : A) ∈ B) →
      ∀ (μ : Measure (sliceUnitSubgroup B Γ)) [μ.IsHaarMeasure],
        ∃ P : SchwartzBruhat (Γ × U) →ₗ[ℂ] SchwartzBruhat (subgroupSliceSaturation B Γ U),
          Surjective P ∧
          ∀ a (g : Γ) (y : U), P a (subgroupSliceConjugationToSaturation B Γ U (g, y)) =
            ∫ h, a (g * sliceUnitSubgroupHom B Γ h, conjugationHomeomorphOn U hInv h.val⁻¹ y) ∂μ

theorem subgroupLieSlicePrincipalAveraging : SubgroupLieSlicePrincipalAveragingStatement.{u, v} := by
  intro F _ A _ _ _ _ _ B _ U Γ _ _ _ _ _ _ hB hΓ hOpen hInv hTransport μ _
  exact exists_subgroupLieSlicePrincipalAveraging B Γ U hB hΓ hOpen hInv hTransport μ

end Langlands.HarmonicAnalysis.UnitConjugation
