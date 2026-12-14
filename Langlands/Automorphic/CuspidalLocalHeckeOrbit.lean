import Langlands.Representation.Unramified.SphericalHeckeCoefficient
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Global.RankinSelberg.PartialWhittakerIntegrals

/-! # Local Hecke equations for evaluations of cusp forms -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.FiniteAdelicGL Langlands.Unramified Langlands.CompactSplitting
open Langlands.Global.CompletionPadic (padicField)
open Langlands.Correspondence (sphericalSubgroup)

universe u w
variable {F : Type u} [Field F] [NumberField F]

private local instance (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) :
    AddCommGroup S.Space := Submodule.addCommGroup _
private local instance {n : ℕ} {v : FinitePlace F}
    (S : LocalRealization F n v) : AddCommGroup S.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {r : ℕ} (T : CuspidalOperatorRealization F r)
  (v : FinitePlace F)

/-- Evaluate a cusp form along the local orbit of an adelic argument. -/
def cuspidalLocalOrbit (g : AdelicGL F (r + 1)) : T.Space →ₗ[ℂ] (FiniteLocalGL F (r + 1) v → ℂ) where
  toFun x h := ContinuousRationalFunctions.evaluate F (r + 1) (T.realization.toContinuous x)
    (g * AdelicGL.ofFinite F (r + 1) (localInclusion F (r + 1) v h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {T v} (P : CuspidalSpectralPresentation.{u,w} T)

/-- The projections onto the chosen irreducible local component separate all forms. -/
theorem CuspidalSpectralPresentation.separating_localComponent
    (hI : (P.localComponent v).IsIrreducible) :
    HasSeparatingIntertwiners (T.realization.localRepresentation v) (P.localComponent v).representation := by
  letI : T.realization.IsIrreducible := T.irreducible
  letI : (P.localComponent v).representation.IsIrreducible := hI
  apply hasSeparatingIntertwiners_of_isotypicPart_eq_top
  apply T.realization.isotypicPart_eq_top_of_ne_bot
  let j := T.realization.localSubspaceInclusion v _ (P.localComponent_le_full v)
  have hj : Function.Injective j := T.realization.localSubspaceInclusion_injective v _
    (P.localComponent_le_full v)
  have hn : (P.localComponent v).toSubmodule ≠ ⊥ := fun h =>
    P.localComponent_ne_bot v (Subrepresentation.toSubmodule_injective h)
  obtain ⟨f, hf, hf₀⟩ := (Submodule.ne_bot_iff _).mp hn
  let x : (P.localComponent v).Space := ⟨f, hf⟩
  have hm := range_le_isotypicPart _ _ j
    (show j x ∈ LinearMap.range j.toLinearMap from ⟨x, rfl⟩)
  intro he
  rw [he, Submodule.mem_bot] at hm
  exact hf₀ (congrArg Subtype.val (hj (hm.trans (map_zero j).symm)))

/-- The eigenvalue equation at a good place holds for any spherical vector in the
full realization, at every adelic argument. -/
theorem CuspidalSpectralPresentation.isSphericalHeckeEigenfunction_localOrbit
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible)
    (hv : v ∉ P.exceptional) (g : AdelicGL F (r + 1)) {x : T.Space}
    (hx : ∀ h ∈ localIntegral F (r + 1) v,
      T.realization.finiteRepresentation (localInclusion F (r + 1) v h) x = x) :
    IsSphericalHeckeEigenfunction (padicField v) r (P.spectralSystem.eigenvalues v hv)
      (cuspidalLocalOrbit T v g x) := by
  let L : T.Space →ₗ[ℂ] ℂ :=
    { toFun := fun y => ContinuousRationalFunctions.evaluate F (r + 1) (T.realization.toContinuous y) g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : x ∈ fixedVectors (T.realization.localRepresentation v) (sphericalSubgroup (padicField v) r) := by
    rw [← localIntegral_eq_sphericalSubgroup F v r]
    exact fun k => hx k.val k.property
  exact isSphericalHeckeEigenfunction_of_separating (padicField v) r
    (T.realization.localRepresentation v) (T.realization.localRepresentation_isSmooth_canonical v)
    (A := (P.localComponent v).padicObject hI hA) (P.separating_localComponent hI)
    (P.hasSpectrum v hv) ⟨x, hk⟩ L

end Langlands.Automorphic
