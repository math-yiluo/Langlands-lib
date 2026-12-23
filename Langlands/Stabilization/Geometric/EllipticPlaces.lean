import Langlands.Stabilization.Geometric.CuspidalReduction

/-! # Restriction of the auxiliary sum by local ellipticity -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme Langlands.GMFamily
open scoped Classical RealInnerProductSpace

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- The spaces for `Gᵥ`, `Mᵥ` and `M'ᵥ` in a common Euclidean realization.
The last space is for the datum itself, before the auxiliary central extension. -/
structure EndoscopicHeights (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  centre : Submodule ℝ E
  levi : Submodule ℝ E
  datum : Submodule ℝ E
  central : centre ≤ levi
  inclusion : levi ≤ datum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace EndoscopicHeights

variable (H : EndoscopicHeights E)

def relative (L : Submodule ℝ E) := L ⊓ H.centreᗮ

variable [FiniteDimensional ℝ E]

theorem relative_eq_iff : H.relative H.levi = H.relative H.datum ↔ H.levi = H.datum := by
  refine ⟨fun he => ?_, fun he => congrArg H.relative he⟩
  have h₁ := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection H.central
  have h₂ := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (H.central.trans H.inclusion)
  unfold relative at he
  rw [inf_comm] at h₁ h₂
  exact h₁.symm.trans ((congrArg (H.centre ⊔ ·) he).trans h₂)

theorem rank_criterion {d : ℕ} (hle : d ≤ Module.finrank ℝ (H.relative H.levi)) :
    Module.finrank ℝ (H.relative H.datum) = d ↔
      Module.finrank ℝ (H.relative H.levi) = d ∧ H.datum = H.levi := by
  have hsub : H.relative H.levi ≤ H.relative H.datum := inf_le_inf_right _ H.inclusion
  constructor
  · intro hr
    have he := Submodule.eq_of_le_of_finrank_le hsub (hr.le.trans hle)
    exact ⟨he ▸ hr, (H.relative_eq_iff.mp he).symm⟩
  rintro ⟨hr, he⟩
  rwa [he]

/-- The ambient coefficient for descent from the space of the localized
datum. A strict enlargement contributes a nonzero kernel summand. -/
theorem ambient_zero (hne : H.datum ≠ H.levi) :
    dDescent H.levi H.centre H.datum H.centre = 0 := by
  apply dDescent_full_zero H.central
  intro hz
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection H.inclusion
  rw [inf_comm, hz, sup_bot_eq] at h
  exact hne h.symm

/-- A local principal identification or an auxiliary descent expansion.
`B` includes any remaining scalar factors. Only the proper ambient terms
are required to vanish before taking the sum. -/
def Descent (s : Finset (Submodule ℝ E)) (B : Submodule ℝ E → ℂ) (value : ℂ) : Prop :=
  H.datum = H.levi ∨ ((∀ L ∈ s, L ≠ H.centre → B L = 0) ∧
    value = ∑ L ∈ s, (dDescent H.levi H.centre H.datum L : ℂ) * B L)

theorem Descent.vanish {H : EndoscopicHeights E} {value : ℂ}
    {s : Finset (Submodule ℝ E)} {B : Submodule ℝ E → ℂ} (h : H.Descent s B value)
    (hne : H.datum ≠ H.levi) : value = 0 := by
  obtain ⟨hp, rfl⟩ := h.resolve_left hne
  refine Finset.sum_eq_zero fun L hL => ?_
  by_cases he : L = H.centre
  · simp [he, H.ambient_zero hne]
  rw [hp L hL he, mul_zero]

end EndoscopicHeights

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
  {M G : GroupScheme (Spec (CommRingCat.of F))} (i : M ⟶ G) (H : V → EndoscopicHeights E)

/-- The datum-dependent subset of the distinguished places. -/
def ellipticPlaces : Finset V :=
  (distinguished V i).filter fun v => (H v).datum = (H v).levi

/-- The dimension description on p. 26. -/
theorem mem_ellipticPlaces_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ (relativeHeight i)]
    (v : V)
    [FiniteDimensional ℝ (relativeHeight ((GroupScheme.baseChange
      (algebraBaseMap F (AtPlace F v.val))).map i))]
    (e : relativeHeight ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v.val))).map i) ≃ₗ[ℝ]
      (H v).relative (H v).levi)
    (hs : Function.Surjective (projectRelative (algebraBaseMap F (AtPlace F v.val)) i)) :
    v ∈ ellipticPlaces i H ↔ v.val.isRight ∧
      Module.finrank ℝ ((H v).relative (H v).datum) = Module.finrank ℝ (relativeHeight i) := by
  have hle : Module.finrank ℝ (relativeHeight i) ≤ Module.finrank ℝ ((H v).relative (H v).levi) := by
    rw [← e.finrank_eq]
    exact LinearMap.finrank_le_finrank_of_surjective hs
  rw [ellipticPlaces, Finset.mem_filter, mem_distinguished, mem_geometricPlaces,
    projectRelative_bijective_iff_finrank_eq _ _ hs, (H v).rank_criterion hle, e.finrank_eq]
  simp only [v.property, true_and, and_assoc]

namespace ParabolicTerms

variable {G₀ : GlobalKGroup F} {Z : GlobalCentralTorus G₀} {ζ : Z.Character}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)

/-- Restrict the places separately for each global auxiliary datum in (2.9). -/
theorem auxiliarySum_elliptic [FiniteDimensional ℝ E] (L : P.Levi)
    (D : ∀ e : (P.term L).Endo, ↥((P.term L).endo e).basis.Δ → PlaceFactors V)
    (H : (P.term L).Endo → V → EndoscopicHeights E)
    (s : (P.term L).Endo → V → Finset (Submodule ℝ E))
    (B : ∀ e : (P.term L).Endo, V → ↥((P.term L).endo e).basis.Δ → Submodule ℝ E → ℂ)
    (hd : ∀ e v, v ∈ distinguished V i → ∀ δ,
      (H e v).Descent (s e v) (B e v δ) ((D e δ).weighted v)) :
    P.auxiliarySum L D (fun _ => distinguished V i) =
      P.auxiliarySum L D (fun e => ellipticPlaces i (H e)) := by
  symm
  refine Finset.sum_congr rfl fun e _ => congrArg ((((P.term L).endo e).iota : ℂ) * ·) ?_
  refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hn => ?_
  have hne : (H e v).datum ≠ (H e v).levi := fun he => hn (Finset.mem_filter.mpr ⟨hv, he⟩)
  have hz : ∀ δ, (D e δ).term v = 0 := fun δ =>
    (D e δ).term_zero_of_weighted ((hd e v hv δ).vanish hne)
  simp [hz]

end ParabolicTerms
end Langlands.Stabilization.Geometric
