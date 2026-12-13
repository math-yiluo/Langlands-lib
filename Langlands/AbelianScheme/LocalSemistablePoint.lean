import Langlands.AbelianScheme.LocalSemistableExtension
import Langlands.AbelianScheme.GeometricSemiabelianReductionDescent
import Langlands.Geometry.AlgebraicPointFiniteDescent

/-! # Semistable reduction at algebraic points -/
noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel Langlands.LocalGalois

namespace Langlands.AbelianScheme
open private exists_spectral_structure from Langlands.AbelianScheme.LocalSemistableExtension

variable {K Ω : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field Ω] [Algebra K Ω] {S : Scheme.{0}}

/-- The point factors through a finite local extension with spectral integers
and the family there has a Néron model with geometric semiabelian reduction. -/
def HasLocalSemistablePoint (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra K Ω] (s : Spec (.of Ω) ⟶ S) (B : AbelianScheme S) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : ValuativeRel L) (_ : TopologicalSpace L) (_ : IsNonarchimedeanLocalField L)
    (i : L →ₐ[K] Ω) (f : Spec (.of L) ⟶ S) (N : NeronModel 𝒪[L] L ((baseChange f).obj B)),
      HasSpectralIntegers K L ∧ Spec.map (CommRingCat.ofHom i.toRingHom) ≫ f = s ∧
        N.HasGeometricSemiabelianReduction

set_option maxHeartbeats 600000 in
/-- Finite descent of a geometric point suffices to obtain a semistable point. -/
theorem hasLocalSemistablePoint_of_factorization [ProperSpace K] [IsAlgClosed Ω]
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] (i : L →ₐ[K] Ω)
    (f : Spec (.of L) ⟶ S) (B : AbelianScheme S) :
    HasLocalSemistablePoint K (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ f) B := by
  obtain ⟨n, hn3, hnV⟩ := exists_three_le_isUnit_natCast (baseIntegers K)
  have hnK : IsUnit (n : K) := by simpa using hnV.map (algebraMap (baseIntegers K) K)
  have hnL : IsUnit (n : L) := by simpa using hnK.map (algebraMap K L)
  obtain ⟨E, _, _, hE, htor⟩ := exists_finite_hasRationalGeometricTorsion L
    ((baseChange f).obj B) n (by omega) hnL
  let : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  have hfin : FiniteDimensional K E := Module.Finite.trans L E
  let : Algebra L Ω := i.toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let u : E →ₐ[L] Ω := IsAlgClosed.lift
  have hu : Spec.map (CommRingCat.ofHom (u.restrictScalars K).toRingHom) ≫
      Spec.algebraMap L E = Spec.map (CommRingCat.ofHom i.toRingHom) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => u.commutes x))
  obtain ⟨_, _, hloc, hs⟩ := exists_spectral_structure K E
  have hnE : IsUnit (n : 𝒪[E]) := by simpa using hnV.map (hs.integerMap K E)
  let g := Spec.algebraMap L E
  obtain ⟨N⟩ := neronModelExistence 𝒪[E] E ((baseChange g).obj ((baseChange f).obj B))
  let P : NeronModel 𝒪[E] E ((baseChange (g ≫ f)).obj B) :=
    ⟨N.group, N.property,
      GeometricSemiabelianDescent.commBaseChangeCompIso f g B.toCommGroupScheme ≪≫ N.genericIso⟩
  refine ⟨E, _, _, hfin, _, _, hloc, u.restrictScalars K, g ≫ f, P, hs, ?_, ?_⟩
  · rw [← Category.assoc, hu]
  · exact raynaudSemiabelianCriterion 𝒪[E] E _ N n hn3 hnE htor

/-- An algebraic geometric point of a locally finite type scheme over a subfield
of the base admits a finite local semistable extension for any abelian family. -/
theorem hasLocalSemistablePoint [ProperSpace K] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    {k : Type} [Field k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p] (e : k →+* K)
    (s : Spec (.of Ω) ⟶ S) (hs : s ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap K Ω).comp e)))
    (B : AbelianScheme S) : HasLocalSemistablePoint K s B := by
  obtain ⟨L, _, _, hL, i, f, hf, _⟩ := Geometry.exists_finite_field_point_descent_over p e s hs
  rw [← hf]
  exact hasLocalSemistablePoint_of_factorization i f B

end Langlands.AbelianScheme
