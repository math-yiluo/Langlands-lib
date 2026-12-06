import Langlands.BaseChange.TwistedCharacter.SemisimpleDescentDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.LieSlicePrincipalAveraging
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Principal fiber averaging on a twisted conjugation slice -/

noncomputable section

namespace Langlands.BaseChange

open Filter Function MeasureTheory Set HarmonicAnalysis UnitConjugation _root_.Topology

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedRing R]
  [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R] (α : R ≃ₐ[F] R)

local notation "S" => adjointFixedAlgebra α

variable {V : Set (adjointFixedAlgebra α)} (hV : V ⊆ adjointConjugationDomain α)

/-- The translated twisted conjugation map restricted to a subset of the fixed slice. -/
def twistedSliceConjugation (p : Rˣ × V) : Rˣ :=
  adjointConjugationOnUnits α (p.1, ⟨p.2.val, hV p.2.property⟩)

local notation "Ω" => range (twistedSliceConjugation α hV)

/-- The twisted conjugation map with codomain its saturation. -/
def twistedSliceToSaturation (p : Rˣ × V) : Ω :=
  ⟨twistedSliceConjugation α hV p, mem_range_self p⟩

omit [CompleteSpace R] in
@[simp] theorem twistedSliceToSaturation_val (p : Rˣ × V) :
    (twistedSliceToSaturation α hV p).val = twistedSliceConjugation α hV p := rfl

omit [CompleteSpace R] in
theorem twistedSliceConjugation_mul (k g : Rˣ) (y : V) :
    twistedSliceConjugation α hV (k * g, y) =
      adjointComponentHomeomorph α k (twistedSliceConjugation α hV (g, y)) := by
  simp [twistedSliceConjugation, adjointConjugationOnUnits, adjointComponentHomeomorph,
    map_mul, mul_inv_rev, mul_assoc]

omit [CompleteSpace R] in
private theorem twistedSliceConjugation_val_comp :
    Units.val ∘ twistedSliceConjugation α hV =
      adjointConjugationMap α ∘ Prod.map (Units.val : Rˣ → R) (Subtype.val : V → S) := by
  funext p
  exact adjointConjugationOnUnits_val α (p.1, ⟨p.2.val, hV p.2.property⟩)

theorem continuous_twistedSliceConjugation : Continuous (twistedSliceConjugation α hV) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  rw [twistedSliceConjugation_val_comp]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨_, hd, _⟩ := adjointConjugationMap_submersive α p.1 (hV p.2.property)
  have hc : ContinuousAt (Prod.map (Units.val : Rˣ → R) (Subtype.val : V → S)) p :=
    (Units.continuous_val.prodMap continuous_subtype_val).continuousAt
  exact hd.continuousAt.comp_of_eq hc rfl

/-- On an open subset of the differential's surjectivity domain the twisted slice
map is open. -/
theorem isOpenMap_twistedSliceConjugation (hOpen : IsOpen V) :
    IsOpenMap (twistedSliceConjugation α hV) := by
  let : CompleteSpace S := FiniteDimensional.complete F S
  let i : Rˣ × V → R × S := Prod.map Units.val Subtype.val
  have hi : IsOpenEmbedding i :=
    Units.isOpenEmbedding_val.prodMap hOpen.isOpenEmbedding_subtypeVal
  have ho : IsOpenMap (Units.val ∘ twistedSliceConjugation α hV) := by
    rw [twistedSliceConjugation_val_comp]
    intro W hW
    change IsOpen ((adjointConjugationMap α ∘ i) '' W)
    rw [image_comp, isOpen_iff_mem_nhds]
    rintro _ ⟨_, ⟨⟨g, y⟩, hp, rfl⟩, rfl⟩
    obtain ⟨d, hd, hs⟩ := adjointConjugationMap_submersive α g (hV y.property)
    have hn : i '' W ∈ 𝓝 (g.val, y.val) :=
      (hi.isOpenMap W hW).mem_nhds (mem_image_of_mem i hp)
    change adjointConjugationMap α '' (i '' W) ∈ 𝓝 (adjointConjugationMap α (g.val, y.val))
    rw [← hd.map_nhds_eq_of_surj (show d.range = ⊤ from LinearMap.range_eq_top.mpr hs)]
    exact mem_map.mpr (mem_of_superset hn fun _ hz => mem_image_of_mem _ hz)
  intro W hW
  have h := (ho W hW).preimage (Units.continuous_val : Continuous (Units.val : Rˣ → R))
  rw [image_comp, preimage_image_eq _ Units.val_injective] at h
  exact h

omit [CompleteSpace R] in
private theorem twistedSliceToSaturation_fibers
    (hInv : ∀ u : Sˣ, ∀ y ∈ V, conjugationHomeomorph u y ∈ V)
    (hTransport : ∀ x ∈ V, ∀ y ∈ V, ∀ r : R,
      r * (1 + x.val) = (1 + y.val) * α r → α r = r)
    (p q : Rˣ × V) :
    twistedSliceToSaturation α hV p = twistedSliceToSaturation α hV q ↔
      ∃ h : Sˣ, q = (p.1 * Units.map (adjointFixedAlgebra α).val.toMonoidHom h,
        conjugationHomeomorphOn V hInv h⁻¹ p.2) := by
  rcases p with ⟨g, x⟩
  rcases q with ⟨k, y⟩
  let j := Units.map (adjointFixedAlgebra α).val.toMonoidHom
  let a := Units.map α.toMonoidHom
  let m (z : V) : Rˣ := j (hV z.property).1.unit
  let β := conjugationHomeomorphOn V hInv
  have hm (z : V) : (m z).val = 1 + z.val.val := by
    change (adjointFixedAlgebra α).val (↑((hV z.property).1.unit : Sˣ)) = _
    rw [IsUnit.unit_spec]
    rfl
  have hmInj : Injective m := by
    intro z z' he
    have h := congrArg Units.val he
    rw [hm, hm] at h
    exact Subtype.ext (Subtype.ext (add_left_cancel h))
  have hmConj (u : Sˣ) (z : V) : m (β u z) = j u * m z * (j u)⁻¹ := by
    apply Units.ext
    simp only [Units.val_mul, hm]
    change 1 + (j u).val * z.val.val * ((j u)⁻¹ : Rˣ).val = _
    rw [mul_add, mul_one, add_mul, Units.mul_inv]
  have ha (u : Sˣ) : a (j u) = j u := Units.ext (u.val.property : α (j u).val = (j u).val)
  constructor
  · intro he
    have h : g * m x * (a g)⁻¹ = k * m y * (a k)⁻¹ := congrArg Subtype.val he
    let t := g⁻¹ * k
    have ht : t * m y = m x * a t := by
      have hh := congrArg (fun b : Rˣ => g⁻¹ * b * a k) h
      change (g⁻¹ * k) * m y = m x * a (g⁻¹ * k)
      rw [map_mul, map_inv]
      group at hh ⊢
      exact hh.symm
    have htVal : α t.val = t.val := by
      apply hTransport y.val y.property x.val x.property
      change t.val * (1 + y.val.val) = (1 + x.val.val) * (a t).val
      have h := congrArg Units.val ht
      simpa only [Units.val_mul, hm] using h
    have htFixed : a t = t := Units.ext htVal
    have htInv : α (t⁻¹ : Rˣ).val = (t⁻¹ : Rˣ).val := by
      change (a t⁻¹).val = (t⁻¹ : Rˣ).val
      rw [map_inv, htFixed]
    let u : Sˣ :=
      { val := ⟨t.val, htVal⟩
        inv := ⟨(t⁻¹ : Rˣ).val, htInv⟩
        val_inv := Subtype.ext t.val_inv
        inv_val := Subtype.ext t.inv_val }
    have hu : j u = t := Units.ext rfl
    have htu : j u * m y = m x * j u := by simpa only [hu, htFixed] using ht
    refine ⟨u, Prod.ext ?_ ?_⟩
    · change k = g * j u
      rw [hu, show t = g⁻¹ * k from rfl, mul_inv_cancel_left]
    · apply hmInj
      change m y = m (β u⁻¹ x)
      rw [hmConj, map_inv, inv_inv, mul_assoc, ← htu, ← mul_assoc, inv_mul_cancel, one_mul]
  · rintro ⟨u, hu⟩
    have hk : k = g * j u := congrArg Prod.fst hu
    have hy : y = β u⁻¹ x := congrArg Prod.snd hu
    apply Subtype.ext
    change g * m x * (a g)⁻¹ = k * m y * (a k)⁻¹
    rw [hk, hy, hmConj, map_inv j, map_mul, ha]
    group

variable [LocallyCompactSpace Rˣ] [TotallyDisconnectedSpace Rˣ]
  [LocallyCompactSpace V] [TotallyDisconnectedSpace V]
  [MeasurableSpace (adjointFixedAlgebra α)ˣ] [BorelSpace (adjointFixedAlgebra α)ˣ]

/-- An invariant open slice with two-point transporter control has a surjective
test pushforward given by Haar integration over the fixed unit group. -/
theorem exists_twistedSlicePrincipalAveraging (hOpen : IsOpen V)
    (hInv : ∀ u : Sˣ, ∀ y ∈ V, conjugationHomeomorph u y ∈ V)
    (hTransport : ∀ x ∈ V, ∀ y ∈ V, ∀ r : R,
      r * (1 + x.val) = (1 + y.val) * α r → α r = r)
    (μ : Measure Sˣ) [μ.IsHaarMeasure] :
    ∃ P : SchwartzBruhat (Rˣ × V) →ₗ[ℂ] SchwartzBruhat Ω, Surjective P ∧
      ∀ a (g : Rˣ) (y : V), P a (twistedSliceToSaturation α hV (g, y)) =
        ∫ u, a (g * Units.map (adjointFixedAlgebra α).val.toMonoidHom u,
          conjugationHomeomorphOn V hInv u⁻¹ y) ∂μ := by
  let π := twistedSliceToSaturation α hV
  let β := conjugationHomeomorphOn V hInv
  have hβ : Continuous (fun p : Sˣ × V => β p.1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : Sˣ × V => p.1.val * p.2.val * (p.1⁻¹ : Sˣ).val)
    exact ((Units.continuous_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp continuous_fst)
  have hπ : Continuous π := (continuous_twistedSliceConjugation α hV).subtype_mk _
  have hπo : IsOpenMap π := by
    intro W hW
    have he : π '' W = (Subtype.val : Ω → Rˣ) ⁻¹' (twistedSliceConjugation α hV '' W) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, Subtype.ext h⟩
    rw [he]
    exact (isOpenMap_twistedSliceConjugation α hV hOpen _ hW).preimage continuous_subtype_val
  have hs : Surjective π := fun z => by
    obtain ⟨p, hp⟩ := z.property
    exact ⟨p, Subtype.ext hp⟩
  have hClosed : IsClosed (S : Set R) := by
    change IsClosed {r | α r = r}
    exact isClosed_eq α.toLinearMap.toContinuousLinearMap.continuous continuous_id
  exact SchwartzBruhat.exists_principalProductAveraging _ (isClosedEmbedding_unitsMap S hClosed)
    β hβ (fun y => Subtype.ext (conjugationHomeomorph_one y.val))
    (fun a b y => Subtype.ext (conjugationHomeomorph_mul a b y.val))
    π hπ hπo hs (twistedSliceToSaturation_fibers α hV hInv hTransport) μ

end Langlands.BaseChange
