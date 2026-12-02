import Langlands.Correspondence.HenniartLadicClasses
import Langlands.WeilDeligne.InductionAlong

/-!
# Continuity of restricted and induced ℓ-adic representations

`Langlands.Henniart.LocalNumerical.IsLadicContinuous` is continuity of a finite-dimensional
`ℚ̄_ℓ`-representation for the module topology on its endomorphisms. Restriction along a
continuous homomorphism preserves it, and so does induction from an open subgroup of finite
index: near the identity, the induced action in coset coordinates is block diagonal, with the
coset conjugates of the element acting on the blocks, and continuity at the identity suffices
for a homomorphism of groups. These are the arguments of
`Langlands.FiniteRepresentation.isContinuous_restrict` and
`Langlands.FiniteRepresentation.isContinuous_induce` for complex coefficients.
-/

noncomputable section

universe uG uH uV

namespace Langlands.Henniart.LocalNumerical

open FiniteRepresentation InductionAlong

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

section Restriction

variable {G : Type uG} {H : Type uH} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]

/-- Restriction along a continuous homomorphism preserves ℓ-adic continuity. -/
theorem isLadicContinuous_restrict (φ : H →* G) (hφ : Continuous φ)
    {A : FiniteRepresentation.{0, uG, uV} E G} (hA : IsLadicContinuous ℓ A) :
    IsLadicContinuous ℓ (restrict φ A) := by
  let _ : TopologicalSpace (Module.End E A) := moduleTopology E (Module.End E A)
  have hA' : Continuous A.representation := hA
  exact (hA'.comp hφ :)

end Restriction

section Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Induction from an open subgroup of finite index preserves ℓ-adic continuity. On the open
neighbourhood of the identity where every coset conjugate `q.out * g * q.out⁻¹` lies in `S`,
the induced action in coset coordinates is the block-diagonal operator with these conjugates
acting. -/
theorem isLadicContinuous_induce (S : Subgroup G) [S.FiniteIndex] (hS : IsOpen (S : Set G))
    {A : FiniteRepresentation.{0, uG, uV} E S} (hA : IsLadicContinuous ℓ A) :
    IsLadicContinuous ℓ (induce S A) := by
  classical
  let Q := Induction.Cosets S
  let _ : TopologicalSpace (Module.End E A) := moduleTopology E (Module.End E A)
  have : IsModuleTopology E (Module.End E A) := ⟨rfl⟩
  let _ : TopologicalSpace (Module.End E (induce S A)) :=
    moduleTopology E (Module.End E (induce S A))
  have : IsModuleTopology E (Module.End E (induce S A)) := ⟨rfl⟩
  have : IsTopologicalRing (Module.End E (induce S A)) :=
    IsModuleTopology.isTopologicalRing E (Module.End E (induce S A))
  have hA' : Continuous A.representation := hA
  let c := Induction.coordinates S A
  -- Block-diagonal operators in coset coordinates, transported to the induced space.
  let diag : (Q → Module.End E A) →ₗ[E] Module.End E (Q → A) :=
    { toFun := fun T => LinearMap.pi fun q => (T q).comp (LinearMap.proj q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F : (Q → Module.End E A) →ₗ[E] Module.End E (induce S A) :=
    c.symm.conj.toLinearMap ∘ₗ diag
  have hF : Continuous F := IsModuleTopology.continuous_of_linearMap F
  let U : Set G := ⋂ q : Q, (fun h => q.out * h * q.out⁻¹) ⁻¹' (S : Set G)
  have hU : IsOpen U := isOpen_iInter_of_finite fun q =>
    hS.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have h1 : (1 : G) ∈ U := by
    apply Set.mem_iInter.mpr
    intro q
    change q.out * 1 * q.out⁻¹ ∈ S
    simp
  have hmem : ∀ u : U, ∀ q : Q, q.out * (u : G) * q.out⁻¹ ∈ S :=
    fun u q => Set.mem_iInter.mp u.property q
  have key : ∀ u : U, (induce S A).representation u =
      F (fun q => A.representation ⟨q.out * (u : G) * q.out⁻¹, hmem u q⟩) := by
    intro u
    apply LinearMap.ext
    intro f
    apply c.injective
    change c ((induce S A).representation u f) =
      c (c.symm (diag (fun q => A.representation ⟨q.out * (u : G) * q.out⁻¹, hmem u q⟩)
        (c f)))
    rw [LinearEquiv.apply_symm_apply]
    funext q
    change f.val (q.out * (u : G)) =
      A.representation ⟨q.out * (u : G) * q.out⁻¹, hmem u q⟩ (f.val q.out)
    have hf := f.property ⟨q.out * (u : G) * q.out⁻¹, hmem u q⟩ q.out
    refine Eq.trans ?_ hf
    simp [mul_assoc]
  have hcont : ContinuousOn (induce S A).representation U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : U.domRestrict (induce S A).representation =
        F ∘ fun u : U => fun q => A.representation ⟨q.out * (u : G) * q.out⁻¹, hmem u q⟩ := by
      funext u
      exact key u
    rw [heq]
    refine hF.comp (continuous_pi fun q => hA'.comp ?_)
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  change Continuous (induce S A).representation
  exact continuous_of_continuousAt_one _ (hcont.continuousAt (hU.mem_nhds h1))

variable {H : Type uH} [Group H] [TopologicalSpace H]

/-- Induction along an injective homomorphism with open range of finite index, whose inverse on
the range is continuous, preserves ℓ-adic continuity. -/
theorem isLadicContinuous_induceAlong (ι : H →* G) (hι : Function.Injective ι)
    [ι.range.FiniteIndex] (hopen : IsOpen (ι.range : Set G))
    (hcont : Continuous (rangeInverse ι hι)) {A : FiniteRepresentation.{0, uH, uV} E H}
    (hA : IsLadicContinuous ℓ A) :
    IsLadicContinuous ℓ (induceAlong ι hι A) :=
  isLadicContinuous_induce ℓ ι.range hopen
    (isLadicContinuous_restrict ℓ (rangeInverse ι hι) hcont hA)

end Induction

end Langlands.Henniart.LocalNumerical
