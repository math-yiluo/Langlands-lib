import Langlands.Endoscopy.Transfer.EllipticComparison

/-! # Separating the elliptic lines and comparing spherical restrictions -/

noncomputable section
namespace Langlands.Endoscopy.Transfer.Spherical
open SimultaneousTransfer
open scoped ComplexInnerProductSpace
universe u v w x y z t s

section
variable {X : Type x} [AddCommGroup X] [Module ℂ X] [One X]
    {P : Tests.{u,u}} {l r : X →ₗ[ℂ] P.Test} {V : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {I : Type w} {Γ : Type z} [Group Γ]
    (L : EllipticFamily P l r V I Γ)

/-- A vector of weight `ω_i` has zero coordinate along `triplet j` for `j ≠ i`. -/
private theorem weight_orthogonal {i j : I} (hne : j ≠ i) {v : V}
    (hv : ∀ g, L.act g v = (L.weight i g : ℂ) • v) : ⟪L.triplet j, v⟫ = 0 := by
  by_contra hn
  apply hne
  apply L.distinct
  ext g
  have h := L.coordinate j g v
  rw [hv, inner_smul_right] at h
  exact mul_right_cancel₀ hn h.symm

/-- The coefficient `⟪X_i, Y_i⟫ / ⟪X_i, X_i⟫` is the unique scalar `c` for which
`Y_i - c • X_i` is orthogonal to every `X_j`. -/
private theorem projection_scalar (i : I) :
    ∃! c : ℂ, ∀ j, ⟪L.triplet j, L.usual i - c • L.triplet i⟫ = 0 := by
  have hn : ⟪L.triplet i, L.triplet i⟫ ≠ 0 := by
    apply inner_self_ne_zero.mpr
    intro h
    apply L.nonzero i
    simp [h, restrict]
  refine ⟨⟪L.triplet i, L.usual i⟫ / ⟪L.triplet i, L.triplet i⟫, ?_, ?_⟩
  · intro j
    rw [inner_sub_right, inner_smul_right]
    by_cases he : j = i
    · subst j
      rw [div_mul_cancel₀ _ hn, sub_self]
    · rw [weight_orthogonal L he (L.equivariant i), weight_orthogonal L he (L.eigen i),
        mul_zero, sub_self]
  · intro c hc
    specialize hc i
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at hc
    exact (eq_div_iff hn).mpr hc.symm

/-- The unit evaluation fixes the projection coefficient to be `1`, and equality of
norms then removes the orthogonal remainder. -/
private theorem compare_line (i : I) : L.usual i = L.triplet i ↔
    restrict P l (L.realize (L.usual i)) 1 = restrict P l (L.realize (L.triplet i)) 1 ∧
    ‖L.usual i‖ = ‖L.triplet i‖ := by
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  rintro ⟨hu, hn⟩
  obtain ⟨c, hc, -⟩ := projection_scalar L i
  have hz := LinearMap.congr_fun (L.off _ hc).1 1
  have hu' : restrict P l (L.realize (L.usual i)) 1 - c *
      restrict P l (L.realize (L.triplet i)) 1 = 0 := by
    simpa [restrict] using hz
  have h1 : c = 1 := by
    rw [hu, sub_eq_zero] at hu'
    exact mul_right_cancel₀ (L.nonzero i) (hu'.symm.trans (one_mul _).symm)
  subst c
  simp only [one_smul] at hc
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hc i)
  rw [add_sub_cancel, hn] at h
  have h0 : ‖L.usual i - L.triplet i‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

end

/-- The elliptic comparison: the projection coefficient, the unit and norm
characterization of each line, and `Commutes` on the span of the two kinds of
generators. -/
theorem ellipticComparison : EllipticComparisonStatement.{u,v,w,x,y,z,t,s} := by
  intro X _ _ _ P l r V _ _ I Γ _ L
  refine ⟨projection_scalar L, compare_line L, ?_⟩
  intro he hn Y _ _ Q T a C _ _ i j J ι d e hd hd' hs f hf
  have hcmp (b : I) := (compare_line L b).mpr ⟨he b, hn b⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨b, rfl⟩ | ⟨ha, v, hv, ho⟩
    · refine ⟨e b, hd' b, ?_⟩
      rw [hd, hcmp]
      exact hs b
    · have hz := L.off v (fun b => by rw [← hcmp]; exact ho b)
      refine ⟨0, ?_, ?_⟩
      · simpa using ha
      · rw [hv]
        simpa using hz
  | zero => exact ⟨0, by simp [restrict]⟩
  | add f g _ _ hf hg =>
    obtain ⟨b, hb, hb', hb''⟩ := hf
    obtain ⟨c, hc, hc', hc''⟩ := hg
    refine ⟨b + c, ?_⟩
    simp only [restrict, LinearMap.add_comp] at *
    exact ⟨congrArg₂ (· + ·) hb hc, congrArg₂ (· + ·) hb' hc', congrArg₂ (· + ·) hb'' hc''⟩
  | smul k f _ hf =>
    obtain ⟨b, hb, hb', hb''⟩ := hf
    refine ⟨k • b, ?_⟩
    simp only [restrict, LinearMap.smul_comp] at *
    exact ⟨congrArg (k • ·) hb, congrArg (k • ·) hb', congrArg (k • ·) hb''⟩

end Langlands.Endoscopy.Transfer.Spherical
