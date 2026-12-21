import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder
import Langlands.Global.AdelicComplexParameters
import Langlands.Global.AdelicParabolicQuotient
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-! # The rational Levi datum of a presented parabolic

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205, index the discrete terms by rational Levi subgroups `M` and regular rational
twisted normalizers `u = dθ`. We use the orbit weight `w(M)⁻¹ |det(u - 1 | 𝔞_M/𝔞_G)|⁻¹`
of `ProperLevi.Remainder`. For a presented parabolic `X : InducingParabolic D M` and an
automorphism `θ` of `G(𝔸)`, this module builds the corresponding `LeviDatum`.
`M(F)` and `U_P(𝔸)` are the adelic images of the rational points of `M` and of the adelic
points of the unipotent radical, `𝔞_M` is `Hom(X^*(P), ℝ)` in the coordinates dual to the
chart `X.e`, `𝔞_G ⊆ 𝔞_M` is spanned by the Harish-Chandra heights of the points of `M(𝔸)`
lying in the split centre `A_G`, and `u` acts on `𝔞_M` by transport of heights along
`Ad(u)` whenever this determines a unique linear map preserving `𝔞_G`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

namespace LeviHeight

variable (X : InducingParabolic D M)

/-- The coordinates `H ↦ (⟨X.e(δ_i), H⟩)_i` of `𝔞_P = Hom(X^*(P), ℝ)`, dual to the chart
`X.e : ℝⁿ ≃ X^*(P) ⊗ ℝ`. -/
def coordinates : RealCharacterDual F X.P →ₗ[ℝ] (Fin X.n → ℝ) :=
  LinearMap.pi fun i => realParameterPairing F X.P (X.e (Pi.single i 1))

/-- The Harish-Chandra height `H_M(m) ∈ 𝔞_M` of a point of `M(𝔸)`, in the coordinates
`coordinates`: `m ↦ (⟨X.e(δ_i), H_P(m)⟩)_i`, where `M(𝔸) ⊆ P(𝔸)` through `X.l`. -/
def height (m : AdelicGroupPoints F M) : Fin X.n → ℝ :=
  coordinates X (characterLog F X.P (map F M X.P X.l m))

theorem height_mul (m m' : AdelicGroupPoints F M) :
    height X (m * m') = height X m + height X m' := by
  simp only [height, map_mul, characterLog_mul, LinearMap.map_add]

theorem height_one : height X 1 = 0 := by
  have h := height_mul X 1 1
  rw [mul_one] at h
  linear_combination -h

theorem height_conj (r m : AdelicGroupPoints F M) :
    height X (r * m * r⁻¹) = height X m := by
  have h : height X r + height X r⁻¹ = 0 := by
    rw [← height_mul, mul_inv_cancel, height_one]
  rw [height_mul, height_mul]
  linear_combination h

/-- **`𝔞_G ⊆ 𝔞_M`**: the span of the heights of the points of `M(𝔸)` whose image in `G(𝔸)`
lies in the split centre `A_G` (`RestrictionSplitCentre.canonicalSubgroup`). -/
def centralHeights : Submodule ℝ (Fin X.n → ℝ) :=
  Submodule.span ℝ (height X '' {m | map F M G (X.l ≫ X.p) m ∈
    RestrictionSplitCentre.canonicalSubgroup F G})

/-- `B` is the action of `u = dθ` on `𝔞_M`: it preserves `𝔞_G` and carries the height of `m`
to the height of `m'` whenever `Ad(u)` carries the image of `m` to the image of `m'`. -/
def IsAction (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) (d : AdelicGroupPoints F G)
    (B : (Fin X.n → ℝ) →ₗ[ℝ] (Fin X.n → ℝ)) : Prop :=
  centralHeights X ≤ (centralHeights X).comap B ∧
    ∀ m m' : AdelicGroupPoints F M,
      map F M G (X.l ≫ X.p) m' = adjoint θ d (map F M G (X.l ≫ X.p) m) →
        B (height X m) = height X m'

/-- **The action of `u = dθ` on `𝔞_M`**: the unique `B` with `IsAction`, and the identity when
there is no unique such map. -/
def action (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) (d : AdelicGroupPoints F G) :
    (Fin X.n → ℝ) →ₗ[ℝ] (Fin X.n → ℝ) :=
  open Classical in
  if h : ∃! B, IsAction X θ d B then Classical.choose h else LinearMap.id

theorem action_spec {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
    {d : AdelicGroupPoints F G} (h : ∃! B, IsAction X θ d B) :
    IsAction X θ d (action X θ d) := by
  rw [action, dite_eq_left h]
  exact (Classical.choose_spec h).1

theorem action_eq_of_unique {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
    {d : AdelicGroupPoints F G} {B : (Fin X.n → ℝ) →ₗ[ℝ] (Fin X.n → ℝ)}
    (hB : IsAction X θ d B) (huniq : ∀ B', IsAction X θ d B' → B' = B) :
    action X θ d = B := by
  have h : ∃! B, IsAction X θ d B := ⟨B, hB, huniq⟩
  exact huniq _ (action_spec X h)

theorem le_comap_action_sub_one (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (d : AdelicGroupPoints F G) :
    centralHeights X ≤ (centralHeights X).comap (action X θ d - 1) := by
  intro w hw
  rw [Submodule.mem_comap, LinearMap.sub_apply, Module.End.one_apply]
  by_cases h : ∃! B, IsAction X θ d B
  · exact (centralHeights X).sub_mem ((action_spec X h).1 hw) hw
  · rw [action, dite_eq_right h, LinearMap.id_apply, sub_self]
    exact (centralHeights X).zero_mem

/-- Left multiplication of `d` by a point of `M(F)` does not change the predicate `IsAction`:
`Ad(m u) = Ad(m) ∘ Ad(u)` and heights are invariant under conjugation in `M(𝔸)`. -/
theorem isAction_mul (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    {d m : AdelicGroupPoints F G} (hm : m ∈ parabolicLeviRationalImage F X.p X.l) :
    IsAction X θ (m * d) = IsAction X θ d := by
  obtain ⟨r, rfl⟩ := hm
  set r' : AdelicGroupPoints F M := rational F M r with hr'
  have hr : ((map F M G (X.l ≫ X.p)).toMonoidHom.comp (rational F M)) r =
      map F M G (X.l ≫ X.p) r' := rfl
  rw [hr]
  funext B
  apply propext
  refine and_congr_right fun _ => ?_
  constructor
  · intro h m₁ m' hm'
    have := h m₁ (r' * m' * r'⁻¹) (by
      rw [map_mul, map_mul, map_inv, hm', adjoint_apply, adjoint_apply]
      group)
    rwa [height_conj] at this
  · intro h m₁ m' hm'
    have := h m₁ (r'⁻¹ * m' * r') (by
      rw [map_mul, map_mul, map_inv, hm', adjoint_apply, adjoint_apply]
      group)
    have hc := height_conj X r'⁻¹ m'
    rw [inv_inv] at hc
    rwa [hc] at this

theorem action_mul (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (d m : AdelicGroupPoints F G) (hm : m ∈ parabolicLeviRationalImage F X.p X.l) :
    action X θ (m * d) = action X θ d := by
  unfold action
  rw [isAction_mul X θ hm]

/-- The rational points of `M` lie in the rational points of `G`. -/
theorem parabolicLeviRationalImage_le :
    parabolicLeviRationalImage F X.p X.l ≤ AdelicGroupPoints.rationalSubgroup F G := by
  rintro _ ⟨r, rfl⟩
  exact ⟨M.affinePointsTarget (X.l ≫ X.p) (CommAlgCat.of F F) r,
    congrArg (fun φ : RationalGroupPoints F M →* AdelicGroupPoints F G => φ r)
      (rational_naturality F M (X.l ≫ X.p))⟩

end LeviHeight

/-- **The rational Levi datum of a presented parabolic** `X` for the automorphism `θ`:
`M(F)` and `U_P(𝔸)` are the adelic images `parabolicLeviRationalImage` and
`parabolicUnipotentImage`, `𝔞_M` is `Hom(X^*(P), ℝ)` in the coordinates dual to `X.e`, `𝔞_G`
is `LeviHeight.centralHeights` and `u = dθ` acts by `LeviHeight.action`. -/
def leviDatum (X : InducingParabolic D M) (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) :
    LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) θ where
  MF := parabolicLeviRationalImage F X.p X.l
  le_GF := LeviHeight.parabolicLeviRationalImage_le X
  UP := parabolicUnipotentImage F X.p X.iU
  dim := X.n
  aG := LeviHeight.centralHeights X
  act := LeviHeight.action X θ
  act_aG := LeviHeight.le_comap_action_sub_one X θ
  act_mul d m hm := LeviHeight.action_mul X θ d m hm

end Langlands.Stabilization.Spectral
