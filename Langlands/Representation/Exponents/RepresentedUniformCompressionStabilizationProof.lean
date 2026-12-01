import Langlands.Representation.Exponents.RepresentedCanonicalSectionStatements
import Langlands.Representation.Exponents.UniformCompressionStabilizationStatement
import Langlands.Representation.Exponents.UniformCompressionStabilization
import Langlands.Representation.Exponents.LeviJacquetContragredientStructure
import Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints
import Langlands.Representation.Jacquet.CompressionSplittingDuality
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof

/-! # Renard VI.9.1 Proposition and Theorem conclusion along an arbitrary parabolic

This module proves `RepresentedUniformCompressionStabilizationStatement` at arbitrary
independent universes. The dynamic uniform stabilization
`RationalPointFamily.uniformCompressionStabilization` is transported to actual rational
parabolics `P = MN`, `P̄ = M N̄` through a cocharacter realizing `P` and `M`; the kernel and
bijectivity clauses of the Jacquet map come from the Iwahori contraction lemmas.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.9.1 Proposition along arbitrary actual rational parabolics, together with the
kernel and bijectivity of the Jacquet map drawn from it in the proof of the VI.9.1 Theorem:
the dynamic uniform stabilization `RationalPointFamily.uniformCompressionStabilization`,
transported along a cocharacter whose dynamic parabolic and centralizer are `P` and `M`. -/
theorem representedUniformCompressionStabilization :
    RepresentedUniformCompressionStabilizationStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P Pbar M N Nbar p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar hmulbar hP hPP
    Nf Mf Nbarf hMN K hK g hcent hI
  -- The cocharacter of `P` and the dynamic descriptions of `N(F)`, `M(F)` and `N̄(F)`.
  obtain ⟨χ, hPχ, hMχ⟩ :=
    DynamicLeviConjugacy.exists_cocharacter_parabolic_levi parabolicDynamic
      dynamicGeometricUnipotentRadical hG hp hm
  have hN : Nf = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) :=
    pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical hG χ hp hPχ hn
  have hM : Mf = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    change pointImage (m ≫ p) = _
    rw [pointImage_eq_range_carrier, hMχ]
  have hNbar : Nbarf =
      (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)) :=
    pointImage_opposite_radical_eq_dynamic parabolicDynamic
      oppositeDynamicParabolicUniqueness hG χ m hPχ hMχ hpbar hmbar hnbar hP hPP
  -- The dynamic Proposition for `χ`, `K` and `g`.
  have hcent' : ∀ x ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)), x * g = g * x := by
    rw [← hM]
    exact hcent
  have hI' : Jacquet.IsIwahoriContraction K
      ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _))) g := by
    rw [← hN, ← hM, ← hNbar]
    exact hI
  obtain ⟨b, hb⟩ :=
    RationalPointFamily.uniformCompressionStabilization.{u, v} k G hG χ K hK g hcent' hI'
  refine ⟨b, fun V _ _ ρ hρ => ?_⟩
  obtain ⟨hpow, hsplit⟩ := hb V ρ hρ
  exact ⟨hpow, hsplit,
    (Jacquet.powerKernelSup_eq_ker_of_iwahoriContraction ρ hρ hK hI hMN).symm,
    Jacquet.stableImageJacquetMap_bijective_of_splits ρ hρ hK hI hMN hsplit⟩

end Langlands.Aubert.General.RepresentedParabolic
