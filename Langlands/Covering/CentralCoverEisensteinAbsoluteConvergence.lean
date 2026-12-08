import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Global.AdelicEisensteinMajorant
import Langlands.Global.AdelicPolynomialCosetRepresentatives

/-! # Absolute convergence of covering Eisenstein series

The supremum of the absolute value of a section over each fiber of the covering
is an invariant majorant on the linear group. The estimate for the linear terms
applies to this majorant using only invariance and moderate growth. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (HasModerateGrowthFunction)

section Majorant

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] {π : E →* AdelicGroupPoints F G}
  {N : ℕ} {rho : MatrixRepresentation G (Fin N)} {Γ : Subgroup E} {φ : E → ℂ}

/-- Taking the supremum of the absolute values over each fiber gives an invariant
majorant on the projection group with the same moderate growth bound. -/
theorem exists_moderateGrowth_normMajorant (hπ : Function.Surjective π)
    (hφ : HasModerateGrowth rho π φ) (hinv : IsLeftInvariantUnder Γ φ) :
    ∃ ψ : AdelicGroupPoints F G → ℂ,
      Langlands.Automorphic.GroupSchemeFunctions.IsLeftInvariantUnder F G (Γ.map π) ψ ∧
      HasModerateGrowthFunction F G rho ψ ∧ ∀ x : E, ‖φ x‖ ≤ ‖ψ (π x)‖ := by
  obtain ⟨C, hC, r, hbound⟩ := hφ
  let values (g : AdelicGroupPoints F G) := {y : ℝ | ∃ x : E, π x = g ∧ ‖φ x‖ = y}
  let majorant (g : AdelicGroupPoints F G) : ℂ := (sSup (values g) : ℝ)
  have hupper (g : AdelicGroupPoints F G) :
      RepresentationGrowth.adelicSourceNorm F G rho g ^ r * C ∈ upperBounds (values g) := by
    rintro y ⟨x, hx, rfl⟩
    rw [← hx, mul_comm]
    exact hbound x
  have hbdd (g : AdelicGroupPoints F G) : BddAbove (values g) := ⟨_, hupper g⟩
  have hmem {g : AdelicGroupPoints F G} {x : E} (hx : π x = g) : ‖φ x‖ ∈ values g :=
    ⟨x, hx, rfl⟩
  have hnorm (g : AdelicGroupPoints F G) : ‖majorant g‖ = sSup (values g) := by
    obtain ⟨x, hx⟩ := hπ g
    have hnonneg : 0 ≤ sSup (values g) := (norm_nonneg _).trans (le_csSup (hbdd g) (hmem hx))
    exact (Complex.norm_real _).trans (abs_of_nonneg hnonneg)
  refine ⟨majorant, ?_, ⟨C, hC, r, ?_⟩, fun x => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ g
    have heq : values (π z * g) = values g := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨z⁻¹ * x, by rw [map_mul, map_inv, hx, inv_mul_cancel_left],
          congrArg norm (hinv _ (Γ.inv_mem hz) x)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨z * x, by rw [map_mul, hx], congrArg norm (hinv z hz x)⟩
    simp only [majorant, heq]
  · intro g
    obtain ⟨x, hx⟩ := hπ g
    rw [hnorm, mul_comm]
    exact csSup_le ⟨_, hmem hx⟩ (hupper g)
  · rw [hnorm]
    exact le_csSup (hbdd _) (hmem rfl)

end Majorant

section Projection

variable {F : Type u} [Field F] [NumberField F]
  {G P U M : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P) {jU : parabolicUnipotentImage F p iU →* E}

/-- The image of the lifted inducing subgroup is the linear inducing subgroup. -/
theorem map_parabolicCoverSubgroup (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU) :
    (parabolicCoverSubgroup σ iU l jU).map π = parabolicQuotientSubgroup F p iU l := by
  have hU : jU.range.map π = parabolicUnipotentImage F p iU := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      rw [hjU.lift]
      exact y.property
    · intro hx
      exact ⟨jU ⟨x, hx⟩, ⟨_, rfl⟩, hjU.lift ⟨x, hx⟩⟩
  have hM : (((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G)).map σ).map π =
      parabolicLeviRationalImage F p l := by
    rw [Subgroup.map_map]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change π (σ y) ∈ parabolicLeviRationalImage F p l
      rw [hσ y]
      exact hy
    · intro hx
      let y : rationalSubgroup F G := ⟨x, parabolicLeviRationalImage_le_rationalSubgroup l hx⟩
      exact ⟨y, hx, hσ y⟩
  rw [parabolicCoverSubgroup, Subgroup.map_sup, hU, hM, parabolicQuotientSubgroup]

end Projection

/-- Absolute convergence on the covering, in the form of a summable majorant uniform
on compact sets of covering points and compact sets of sufficiently regular parameters. -/
def CoverEisensteinAbsoluteConvergenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (φ : E → ℂ),
      IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
      HasModerateGrowth rho π φ →
      ∃ R : ℝ, ∀ C : Set E, IsCompact C →
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
          (Λ : Set (Fin n → ℂ)), IsCompact Λ →
          (∀ s ∈ Λ, r.IsRegularParameter hA hT R (e s)) →
          ∃ b : ParabolicRationalCosets F p → ℝ, Summable b ∧
            ∀ c : ParabolicRationalCosets F p, ∀ x ∈ C, ∀ s ∈ Λ,
              ‖parameterTwist hK π φ (e s) (σ (Quotient.out c) * x)‖ ≤ b c

theorem coverEisensteinAbsoluteConvergence : CoverEisensteinAbsoluteConvergenceStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ π σ jU hπ hσ hjU
    K hK N rho φ hinv hφ
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨ψ, hψinv, hψgrowth, hψbound⟩ := exists_moderateGrowth_normMajorant hπ.surjective hφ hinv
  rw [map_parabolicCoverSubgroup iU l hσ hjU] at hψinv
  obtain ⟨n, j, embedding, hstab⟩ := Chevalley.exists_line_stabilizer F G P p
    r.isCompatible.parabolic.isClosedSubgroup
  have hrep := RepresentationGrowth.exists_polynomial_rationalCoset_representatives
    rho embedding j hG r.isCompatible.parabolic hstab
  obtain ⟨R, hR⟩ := hK.exists_summable_eisenstein_majorant_of_projectiveRepresentatives r hA hT
    hG hU rho embedding j hstab hrep ψ hψinv hψgrowth
  refine ⟨R, fun C hC m e Λ hΛ hreg => ?_⟩
  obtain ⟨b, hb, hbterm⟩ := hR (π '' C) (hC.image hπ.isCoveringMap.continuous) m e Λ hΛ hreg
  refine ⟨b, hb, fun c x hx s hs => ?_⟩
  have hproj : π (σ (Quotient.out c) * x) =
      (Quotient.out c : rationalSubgroup F G).val * π x := by rw [map_mul, hσ]
  have hnorm := mul_le_mul_of_nonneg_right (hψbound (σ (Quotient.out c) * x))
    (norm_nonneg (hK.heightPower (e s) (π (σ (Quotient.out c) * x))))
  rw [hproj] at hnorm
  exact (by simpa only [parameterTwist, IsIwasawaCompact.eisensteinTerm,
    IsIwasawaCompact.parameterTwist, norm_mul, hproj] using hnorm :
      ‖parameterTwist hK π φ (e s) (σ (Quotient.out c) * x)‖ ≤
        ‖hK.eisensteinTerm ψ (e s) (π x) c‖).trans (hbterm c _ ⟨x, hx, rfl⟩ s hs)

end Langlands.Covering.CentralCover
