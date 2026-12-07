import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentSimplePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone

/-!
# Presentations for the principal series

For `F = ℝ` and `F = ℂ`, blocks of size one and every permutation `σ` of the blocks, the operator
`M(σ, π, ·)` has a presentation (`PrincipalSeriesPresentationExistenceFor F`). The blocks are
given by characters of `GL_1(F)`, and the strict-cone presentations of module
`Archimedean.SingletonStrictCone` are unnormalized presentations. See the paired Markdown.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape

/-- **Principal series over `ℝ`.** For blocks of size one, `M(σ, π, ·)` has a presentation for
every permutation `σ`. -/
theorem principalSeriesPresentationExistence_real : PrincipalSeriesPresentationExistenceFor ℝ := by
  intro μ N B hB π hπ σ
  cases B with
  | mk len size pos sum =>
    have hsize : size = fun _ => 1 := funext hB
    subst hsize
    have hN : len = N := by simpa using sum
    subst hN
    choose d hdmem hd using fun a => exists_realCharacterData_of_block (π a) (hπ a)
    obtain ⟨P, hP⟩ := exists_real_singleton_strictConePresentation (n := len) μ d
      (fun a => (hπ a).2) hd hdmem σ
    exact ⟨P, hP.isUnnormalizedPresentation⟩

/-- **Principal series over `ℂ`.** For blocks of size one, `M(σ, π, ·)` has a presentation for
every permutation `σ`. -/
theorem principalSeriesPresentationExistence_complex :
    PrincipalSeriesPresentationExistenceFor ℂ := by
  intro μ N B hB π hπ σ
  cases B with
  | mk len size pos sum =>
    have hsize : size = fun _ => 1 := funext hB
    subst hsize
    have hN : len = N := by simpa using sum
    subst hN
    choose d hdmem hd using fun a => exists_complexCharacterData_of_block (π a) (hπ a)
    obtain ⟨P, hP⟩ := exists_complex_singleton_strictConePresentation (n := len) μ d
      (fun a => (hπ a).2) hd hdmem σ
    exact ⟨P, hP.isUnnormalizedPresentation⟩

/-- The reduction for the principal series holds; its hypotheses are not needed. -/
theorem principalSeriesPresentationReduction : PrincipalSeriesPresentationReduction :=
  ⟨fun _ => principalSeriesPresentationExistence_real,
    fun _ => principalSeriesPresentationExistence_complex⟩

end Langlands.NormalizedIntertwining.Archimedean
