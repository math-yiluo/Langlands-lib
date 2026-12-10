import Langlands.Representation.RealReductive.CompactCentreDerivedRestriction
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeTransport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

set_option autoImplicit false

open Filter
open scoped TensorProduct Topology

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : CompactCentreDerivedProduct R)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {π : HilbertRepresentation.{v, w} G}

/-- Restriction of a compact Cartan character to the connected centre. -/
def restrictCartanCharacterToCentre (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    (ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ) : centreIdentityComponent G →* ℂˣ :=
  ξ.comp (Subgroup.inclusion (centreIdentityComponent_le_center.trans hZ))

theorem continuous_restrictCartanCharacterToCentre
    (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} (hξ : Continuous ξ) :
    Continuous (restrictCartanCharacterToCentre hZ ξ) :=
  hξ.comp (continuous_subtype_val.subtype_mk _)

theorem restrictCartanCharacterToCentre_apply_exp
    (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hξ : R.IsCharacterDifferential 𝔱 ξ ν) (X : 𝔱)
    (hX : (X : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra) :
    (restrictCartanCharacterToCentre hZ ξ ⟨R.exp X, P.exp_center_mem X hX⟩ : ℂ) =
      Complex.exp (ν X) :=
  hξ X ⟨R.exp X, (centreIdentityComponent_le_center.trans hZ) (P.exp_center_mem X hX)⟩ rfl

include P in
/-- Characters with equal differentials on the Lie centre agree on the connected centre. -/
theorem restrictCartanCharacterToCentre_eq_of_differentials
    (hCartan : R.IsCompactCartan 𝔱) (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {ξ ψ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ν η : 𝔱 →ₗ[ℝ] ℂ}
    (hξ : R.IsCharacterDifferential 𝔱 ξ ν) (hψ : R.IsCharacterDifferential 𝔱 ψ η)
    (h : ∀ X : 𝔱, (X : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra → ν X = η X) :
    restrictCartanCharacterToCentre hZ ξ = restrictCartanCharacterToCentre hZ ψ := by
  apply MonoidHom.ext
  intro z
  apply Units.ext
  obtain ⟨X, hX, he⟩ := P.exp_center_surjective z
  have hz : (⟨R.exp X, P.exp_center_mem X hX⟩ : centreIdentityComponent G) = z :=
    Subtype.ext he
  let Y : 𝔱 := ⟨X, R.center_le_cartan hCartan.1 hX⟩
  rw [← hz, P.restrictCartanCharacterToCentre_apply_exp hZ hξ Y hX,
    P.restrictCartanCharacterToCentre_apply_exp hZ hψ Y hX, h Y hX]


/-- The two difference quotients in a derived direction agree term by term. -/
theorem lieDerivativeFrechet_inclusion (X : P.derivedGroup.lieAlgebra) (x : π.Space) :
    lieDerivativeFrechet R π.toFrechet (P.lieInclusion X) x =
      lieDerivativeFrechet P.derivedGroup (π.restrict (commutator G)).toFrechet X x := by
  change (limUnder (𝓝[≠] (0 : ℝ)) fun t : ℝ =>
      t⁻¹ • (π.action (R.exp (t • P.lieInclusion X)) x - x)) =
    (limUnder (𝓝[≠] (0 : ℝ)) fun t : ℝ =>
      t⁻¹ • (π.action (P.derivedGroup.exp (t • X) : G) x - x))
  simp only [P.exp_inclusion, map_smul]

include P in
/-- The derivative in a central direction acts by the Cartan character differential. -/
theorem lieDerivativeFrechet_of_central_character
    (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hξ : R.IsCharacterDifferential 𝔱 ξ ν)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (restrictCartanCharacterToCentre hZ ξ z : ℂ) • x)
    (X : 𝔱) (hX : (X : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra) (x : π.Space) :
    lieDerivativeFrechet R π.toFrechet (X : R.lieAlgebra) x = ν X • x := by
  have horbit (t : ℝ) :
      π.action (R.exp (t • (X : R.lieAlgebra))) x =
        Complex.exp ((t : ℂ) * ν X) • x := by
    have htX : ((t • X : 𝔱) : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra :=
      (LieAlgebra.center ℝ R.lieAlgebra).smul_mem t hX
    change π.action (R.exp ((t • X : 𝔱) : R.lieAlgebra)) x = _
    calc
      _ = (restrictCartanCharacterToCentre hZ ξ ⟨_, P.exp_center_mem _ htX⟩ : ℂ) • x :=
        hχ _ x
      _ = Complex.exp (ν (t • X)) • x :=
        congrArg (· • x) (P.restrictCartanCharacterToCentre_apply_exp hZ hξ (t • X) htX)
      _ = _ := by rw [map_smul]; rfl
  have hscalar : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * ν X)) (ν X) 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      ((hasDerivAt_mul_const (x := (0 : ℂ)) (ν X)).cexp.comp_ofReal (z := (0 : ℝ)))
  apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
  change Tendsto (fun t : ℝ => t⁻¹ • (π.action (R.exp (t • (X : R.lieAlgebra))) x - x))
    (𝓝[≠] 0) (𝓝 (ν X • x))
  simp only [horbit]
  simpa only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] using
    (hscalar.smul_const x).tendsto_slope_zero

section HarishChandra

variable {χ : centreIdentityComponent G →* ℂˣ}
  (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
    π.action (z : G) x = (χ z : ℂ) • x)
  (hunit : IsUnitaryOnZeroGroup R π) (hirr : π.IsIrreducible)
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  {ρD : Representation ℂ P.derivedGroup.maximalCompact
    (harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet)}
  {dσ : P.derivedGroup.complexLieAlgebra →ₗ⁅ℂ⁆
    Module.End ℂ (harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet)}
  (hG : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
  (hD : IsHarishChandraModuleOf P.derivedGroup (π.restrict (commutator G)).toFrechet ρD dσ)

set_option maxHeartbeats 600000 in
include hG hD in
/-- The Harish–Chandra space equivalence intertwines the derived complex Lie algebra. -/
theorem harishChandraSpaceEquiv_intertwines (Y : P.derivedGroup.complexLieAlgebra)
    (x : harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet) :
    dπ (P.complexInclusion Y) (P.harishChandraSpaceEquiv hχ hunit hirr x) =
      P.harishChandraSpaceEquiv hχ hunit hirr (dσ Y x) := by
  let e := P.harishChandraSpaceEquiv hχ hunit hirr
  let x₀ : π.toFrechet.Space := (x : (π.restrict (commutator G)).toFrechet.Space)
  change dπ (P.complexInclusion Y) (e x) = e (dσ Y x)
  have hreal (X : P.derivedGroup.lieAlgebra) :
      dπ ((1 : ℂ) ⊗ₜ[ℝ] P.lieInclusion X) (e x) = e (dσ ((1 : ℂ) ⊗ₜ[ℝ] X) x) := by
    apply Subtype.ext
    change (dπ ((1 : ℂ) ⊗ₜ[ℝ] P.lieInclusion X) (e x) : π.toFrechet.Space) =
      (dσ ((1 : ℂ) ⊗ₜ[ℝ] X) x : (π.restrict (commutator G)).toFrechet.Space)
    have he := P.coe_harishChandraSpaceEquiv hχ hunit hirr x
    exact (hG.2.1 (P.lieInclusion X) (e x)).trans
      ((congrArg (lieDerivativeFrechet R π.toFrechet (P.lieInclusion X)) he).trans
        ((P.lieDerivativeFrechet_inclusion (π := π) X x₀).trans (hD.2.1 X x).symm))
  induction Y using TensorProduct.inductionOn with
  | tmul a X =>
    have ha : (a ⊗ₜ[ℝ] X : P.derivedGroup.complexLieAlgebra) =
        a • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [ha, map_smul, P.complexInclusion_tmul, LinearMap.smul_apply, hreal]
  | add Y Z hY hZ =>
    simp only [map_add, LinearMap.add_apply, hY, hZ]

end HarishChandra

namespace CartanData

variable {P} (C : P.CartanData 𝔱)

include C in
/-- The half sum of positive roots vanishes on the central part of the Cartan. -/
theorem rho_eq_zero_on_centre (lam : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱)
    (hX : (X : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra) :
    RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam) X = 0 := by
  rw [C.positiveRootsOfForm_eq_image, rho_image_comp_of_surjective _
    C.projection_leftInverse.surjective, LinearMap.comp_apply, C.projection_eq_zero_of_mem_center X hX,
    map_zero]

/-- On the target Cartan the derived action acquires the scalar given by the central part
of `lam`. -/
theorem harishChandraSpaceEquiv_cartan (lam : 𝔱 →ₗ[ℝ] ℂ)
    (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ}
    (hξ : R.IsCharacterDifferential 𝔱 ξ
      (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)))
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (restrictCartanCharacterToCentre hZ ξ z : ℂ) • x)
    (hunit : IsUnitaryOnZeroGroup R π) (hirr : π.IsIrreducible)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    {ρD : Representation ℂ P.derivedGroup.maximalCompact
      (harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet)}
    {dσ : P.derivedGroup.complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet)}
    (hG : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hD : IsHarishChandraModuleOf P.derivedGroup (π.restrict (commutator G)).toFrechet ρD dσ)
    (X : 𝔱) (x : harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet) :
    dπ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (P.harishChandraSpaceEquiv hχ hunit hirr x) =
      P.harishChandraSpaceEquiv hχ hunit hirr (dσ ((1 : ℂ) ⊗ₜ[ℝ] (C.projection X :
        P.derivedGroup.lieAlgebra)) x) +
      C.centralCartanForm lam X • P.harishChandraSpaceEquiv hχ hunit hirr x := by
  let e := P.harishChandraSpaceEquiv hχ hunit hirr
  let x₀ : π.toFrechet.Space := (x : (π.restrict (commutator G)).toFrechet.Space)
  let Xc := X - C.inclusion (C.projection X)
  have hXc := C.sub_inclusion_projection_mem_center X
  have hsplit : (X : R.lieAlgebra) = P.lieInclusion (C.projection X) + (Xc : R.lieAlgebra) := by
    change (X : R.lieAlgebra) = P.lieInclusion (C.projection X) +
      ((X : R.lieAlgebra) - (C.inclusion (C.projection X) : R.lieAlgebra))
    rw [C.inclusion_apply]
    abel
  have hcentral := P.lieDerivativeFrechet_of_central_character hZ hξ hχ Xc hXc
    (x : (π.restrict (commutator G)).toFrechet.Space)
  rw [LinearMap.sub_apply, C.rho_eq_zero_on_centre lam Xc hXc, sub_zero] at hcentral
  apply Subtype.ext
  change (dπ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (e x) : π.toFrechet.Space) =
    (dσ ((1 : ℂ) ⊗ₜ[ℝ] (C.projection X : P.derivedGroup.lieAlgebra)) x : (π.restrict (commutator G)).toFrechet.Space) +
      C.centralCartanForm lam X • (x : (π.restrict (commutator G)).toFrechet.Space)
  rw [hG.2.1, hD.2.1, C.centralCartanForm_apply]
  have he := P.coe_harishChandraSpaceEquiv hχ hunit hirr x
  refine (congrArg (fun T => lieDerivativeFrechet R π.toFrechet T (e x)) hsplit).trans ?_
  refine (lieDerivativeFrechet_add_left (HarishChandraSpace.smooth (e x).property)
    (P.lieInclusion (C.projection X)) (Xc : R.lieAlgebra)).trans ?_
  exact congrArg₂ (fun a b : π.toFrechet.Space => a + b)
    ((congrArg (lieDerivativeFrechet R π.toFrechet (P.lieInclusion (C.projection X))) he).trans
      (P.lieDerivativeFrechet_inclusion (π := π) (C.projection X) x₀))
    ((congrArg (lieDerivativeFrechet R π.toFrechet (Xc : R.lieAlgebra)) he).trans hcentral)

end CartanData

end Langlands.RealReductive.CompactCentreDerivedProduct
