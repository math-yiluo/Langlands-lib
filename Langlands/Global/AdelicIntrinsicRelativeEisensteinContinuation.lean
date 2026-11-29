import Langlands.Global.AdelicIntrinsicRelativeEisensteinSeries
import Langlands.Analysis.Meromorphic.ScalarIdentity

/-! # Continuation of the relative Eisenstein restriction identity -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "M" => fam.M Q
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "P" => fam.P I
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "Pₗ" => (low).P L
local notation "A" => AdelicGroupPoints F G
local notation "Aₗ" => AdelicGroupPoints F M
local notation "X" => ComplexCharacterParameter F P
local notation "Xₗ" => ComplexCharacterParameter F Pₗ
local notation "restrictParam" => fam.intrinsicNestedParameterEquiv hIQ
local notation "a[" x "]" => fam.liftedRelativeSplitPoint hIQ x

local instance : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
local instance : IsClosedImmersion ((fam.intrinsicStandardFamily Q).p
    (fam.intrinsicStandardIndex Q I hIQ)).hom.hom.left := (low).isClosedImmersion_p L

variable (hI : IsIwasawaCompact (fam.p I) K)
  (hL : IsIwasawaCompact ((fam.intrinsicStandardFamily Q).p (fam.intrinsicStandardIndex Q I hIQ))
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))

/-- Meromorphic relative and intrinsic Eisenstein families whose defining series agree on a
common open patch satisfy the normalized restriction identity on their common domain. -/
def IntrinsicRelativeEisensteinContinuationStatement : Prop :=
  ∀ (t : NestedLeviParabolic fam I Q) (f : A → ℂ),
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) f →
  ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (E : X → A → ℂ) (Eₗ : Xₗ → Aₗ → ℂ)
    (D : Set X) (Dₗ : Set Xₗ),
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∀ m, IsMeromorphicInCoordinatesOn (fun lam => Eₗ lam m) Dₗ) →
  ∀ {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (O : Set (Fin n → ℂ)), IsOpen O → O.Nonempty →
    (∀ s ∈ O, e s ∈ D → restrictParam (e s) ∈ Dₗ →
      E (e s) = t.relativeEisensteinSeries (hI.parameterTwist f (e s)) ∧
      Eₗ (restrictParam (e s)) = hL.eisensteinSeries (fam.normalizedRelativeLeviSlice x k f)
        (restrictParam (e s))) →
    ∀ lam ∈ D, restrictParam lam ∈ Dₗ →
      fam.normalizedRelativeLeviSlice x k (E lam) =
        parameterPower F P lam (a[x]).val • Eₗ (restrictParam lam)

set_option maxHeartbeats 3000000 in
theorem intrinsicRelativeEisensteinContinuation :
    fam.IntrinsicRelativeEisensteinContinuationStatement hIQ hI hL := by
  intro t f hf x k E Eₗ D Dₗ hE hEₗ n e O hOpen hNonempty hPatch lam hD hDₗ
  funext m
  let g := fam.relativeSplitAdelicPoint Q x * map F M G (fam.l Q ≫ fam.p Q) m * k.val
  let b := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
  let c := (fam.halfModulus Q (b * map F M (fam.P Q) (fam.l Q) m))⁻¹
  let : FiniteDimensional ℂ X := (hE g).1
  let lhs (u : X) := c * E u g
  let rhs (u : X) := parameterPower F P u (a[x]).val * Eₗ (restrictParam u) m
  have hLhs : IsMeromorphicInCoordinatesOn lhs D := by
    change IsMeromorphicInCoordinatesOn ((fun _ : X => c) * (fun u => E u g)) D
    simpa only [univ_inter] using (isMeromorphicInCoordinatesOn_const c).mul (hE g)
  have hRhs : IsMeromorphicInCoordinatesOn rhs (restrictParam ⁻¹' Dₗ) := by
    change IsMeromorphicInCoordinatesOn
      ((fun u => parameterPower F P u (a[x]).val) * ((fun v => Eₗ v m) ∘ restrictParam))
      (restrictParam ⁻¹' Dₗ)
    simpa only [univ_inter] using (isMeromorphicInCoordinatesOn_parameterPower (a[x]).val).mul
      ((hEₗ m).comp_linearEquiv restrictParam)
  have hEq : EqOn lhs rhs (D ∩ restrictParam ⁻¹' Dₗ) := by
    apply hLhs.eqOn_of_eqOn_open hRhs e hOpen hNonempty
    intro s hs
    obtain ⟨h1, h2⟩ := hPatch s hs.1 hs.2.1 hs.2.2
    change c * E (e s) g = parameterPower F P (e s) (a[x]).val * Eₗ (restrictParam (e s)) m
    rw [h1, h2]
    exact congrFun (fam.intrinsicRelativeEisensteinSeries hIQ hI hL t f hf (e s) x k) m
  exact hEq ⟨hD, hDₗ⟩

end Langlands.Global.StandardParabolicFamily
