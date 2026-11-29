import Langlands.Global.AdelicWeakCentralSupport
import Langlands.Global.AdelicWeakConstantTermTransitivity

/-! # Finite linear combinations of weak constant terms on the norm-one subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Aut" => fam.automorphicSubmodule hsmooth Kinf rho fam.top
local notation "AutJ" => fam.automorphicSubmodule hsmooth Kinf rho J
local notation "Weak[" I "]" => fam.IsWeakConstantTerm hsmooth Kinf rho I

/-- Weak constant terms along a fixed parabolic commute with finite linear combinations
of ambient automorphic functions. -/
theorem isWeakConstantTerm_sum_smul {Index : Type*} [Fintype Index] {f g : Index → Fun}
    (hf : ∀ i, fam.IsAutomorphicOn hsmooth Kinf rho fam.top (f i))
    (hg : ∀ i, Weak[J] (f i) (g i)) (w : Index → ℂ) :
    Weak[J] (∑ i, w i • f i) (∑ i, w i • g i) := by
  classical
  choose s c hC hG using hg
  let U := fam.constantTermLinear fam.top J hsmooth Kinf rho (fam.le_top J)
  let v (i : Index) : Aut := ⟨f i, hf i⟩
  have hCT : fam.constantTerm J (∑ i, w i • f i) = ∑ i, w i • fam.constantTerm J (f i) := by
    rw [show ∑ i, w i • f i = (∑ i, w i • v i).val from by
      rw [Submodule.coe_sum]; rfl]
    change U (∑ i, w i • v i) = ∑ i, w i • U (v i)
    rw [map_sum]
    simp only [map_smul]
  have hScaled (i : Index) : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J
      (w i • fam.constantTerm J (f i)) (s i) (fun lam => w i • c i lam) := by
    refine ⟨?_, fun lam hlam => (AutJ).smul_mem _ ((hC i).automorphic lam hlam), ?_⟩
    · rw [(hC i).sum_eq, Finset.smul_sum]
    · intro lam hlam
      obtain ⟨n, hn⟩ := (hC i).exponent lam hlam
      refine ⟨n, fun z => ?_⟩
      obtain ⟨p, hp, hv⟩ := hn z
      refine ⟨w i • p, (polynomialFunctions _ n).smul_mem (w i) hp, fun a ha => ?_⟩
      specialize hv a ha
      simp only [normalizedAction, Pi.smul_apply, smul_eq_mul] at hv ⊢
      rw [mul_left_comm _ (w i), mul_assoc (w i), hv]
  obtain ⟨t, b, hD, hW⟩ := fam.exists_automorphicExponentDecomposition_sum hsmooth Kinf rho J
    (Finset.univ : Finset Index) (fun i => w i • fam.constantTerm J (f i)) s
    (fun i lam => w i • c i lam) (fun i _ => hScaled i)
  rw [← hCT] at hD
  refine ⟨t, b, hD, ?_⟩
  rw [hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG i]
  simp only [unitaryExponentSum, Finset.smul_sum]

/-- When a top-weak function agrees with a finite combination of top-weak functions
on norm-one points, its weak constant term on those points is the same combination
of their weak constant terms. -/
def NormOneWeakLinearCombinationStatement : Prop :=
  ∀ {Index : Type} [Fintype Index] {f g : Index → Fun} {u v : Fun} (w : Index → ℂ),
    Weak[fam.top] u u → (∀ i, Weak[fam.top] (f i) (f i)) →
    Weak[J] u v → (∀ i, Weak[J] (f i) (g i)) →
      (∀ z : normOneSubgroup F G, u z.val = ∑ i, w i * f i z.val) →
        ∀ z : normOneSubgroup F G, v z.val = ∑ i, w i * g i z.val

theorem normOneWeakLinearCombination : fam.NormOneWeakLinearCombinationStatement J hsmooth Kinf rho := by
  intro Index _ f g u v w hu hf hv hg heq
  have hAut (i : Index) := (hf i).isAutomorphicOn
  have hTop := fam.isWeakConstantTerm_sum_smul fam.top hsmooth Kinf rho hAut hf w
  have hLower := fam.isWeakConstantTerm_sum_smul J hsmooth Kinf rho hAut hg w
  have h := fam.normOneWeakComparisonOfTopUnitary J hsmooth Kinf rho
    (fun z => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq z)
    hu hTop hv hLower
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

end Langlands.Global.StandardParabolicFamily
