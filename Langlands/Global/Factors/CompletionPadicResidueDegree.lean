import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Weil.Local.ExtensionResidue

/-!
# The residue degree of a completed embedding of number fields

For a finite extension `K / F` of number fields and a finite place `w` of `K` over a finite
place `v` of `F`, the residue degree of the completed embedding `F_v → K_w` of canonical
`p`-adic field packages is the inertia degree of `w` over `v`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Global.CompletionPadic

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField WithZero

section Tower

variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
  (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]

/-- The residue degree of the completion embedding `F_v → K_w` is the inertia degree of
`w` over `v`. -/
theorem extensionResidueDegree_completionPadicAlgHom :
    Weil.Local.extensionResidueDegree (padicField v) (towerPadicField v w)
        (ClassFieldTheory.Global.RelativeWeilGroup.completionPadicAlgHom v w) =
      w.asIdeal.inertiaDeg (𝓞 F) := by
  have hcard := Weil.Local.extensionResidueCardinality (padicField v) (towerPadicField v w)
    (ClassFieldTheory.Global.RelativeWeilGroup.completionPadicAlgHom v w)
  rw [residueCardinality_padicFieldAt w (residuePrime_eq v w),
    HeckeEulerProduct.residueCardinality_eq, ← topologicalData_eq_canonicalTopologicalData,
    HeckeEulerProduct.residueCardinality_eq,
    ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal] at hcard
  exact (Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm v) hcard).symm

end Tower

end Langlands.Global.CompletionPadic
