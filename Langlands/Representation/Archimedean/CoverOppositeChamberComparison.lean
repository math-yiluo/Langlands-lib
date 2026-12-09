import Langlands.Representation.Archimedean.CoverOppositeAmbientRegular

/-!
# Covered induction and opposite coordinates in a parabolic chamber

Replacing the regular element by an ambient-regular one preserves the contracting
groups and normalized induction. For a minimal pair on a finite central cover,
it also preserves the Iwasawa coordinates and the opposite logarithmic chart.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem lieSubmodule_contractUnits_eq_nilradical :
    lieSubmodule P.contractUnits P.isClosed_contractUnits = P.nilradical := by
  have hP : P.regularLie ∈ R.pSpace := R.mem_pSpace.mpr P.dagger_regular
  change lieSubmodule (contractionSubgroup R.toUnits.range (expUnit 𝔸 (P.regularLie : 𝔸)))
    _ = P.nilradical
  rw [R.lieSubmodule_iwasawa_contraction hP, ← P.nilradical_comap_eq_iwasawaNilpotentSpace,
    Submodule.map_comap_eq, Submodule.range_subtype]
  have hle : P.nilradical ≤ R.lieAlgebra.toSubmodule :=
    iSup₂_le fun _ _ => inf_le_left
  exact inf_eq_right.mpr hle

/-- In the linear realization the exponential maps the nilradical onto the
contracting subgroup. -/
theorem expUnit_image_nilradical :
    expUnit 𝔸 '' (P.nilradical : Set 𝔸) = (P.contractUnits : Set 𝔸ˣ) := by
  have h := (bijOn_expUnit_contractionSubgroup R.isClosed_range P.regularUnit_mem_range).image_eq
  change expUnit 𝔸 '' (lieSubmodule P.contractUnits P.isClosed_contractUnits : Set 𝔸) =
    (P.contractUnits : Set 𝔸ˣ) at h
  rwa [P.lieSubmodule_contractUnits_eq_nilradical] at h

private theorem contractUnits_eq_of_nilradical_eq {P' : ParabolicPair R}
    (h : P'.nilradical = P.nilradical) : P'.contractUnits = P.contractUnits := by
  apply SetLike.coe_injective
  rw [← P'.expUnit_image_nilradical, ← P.expUnit_image_nilradical, h]

theorem ambientRegularPair_contractUnits :
    P.ambientRegularPair.contractUnits = P.contractUnits :=
  P.contractUnits_eq_of_nilradical_eq P.ambientRegularPair_nilradical

theorem ambientRegularPair_oppositeContractUnits :
    P.ambientRegularPair.oppositePair.contractUnits = P.oppositePair.contractUnits := by
  apply P.oppositePair.contractUnits_eq_of_nilradical_eq
  simp only [nilradical_oppositePair, ambientRegularPair_oppositeNilradical]

theorem ambientRegularPair_parabolicUnits :
    P.ambientRegularPair.parabolicUnits = P.parabolicUnits := by
  change P.leviUnits ⊔ P.ambientRegularPair.contractUnits = P.leviUnits ⊔ P.contractUnits
  rw [P.ambientRegularPair_contractUnits]

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem ambientRegularPair_coverContractingParabolic :
    P.ambientRegularPair.coverContractingParabolic p = P.coverContractingParabolic p := by
  unfold coverContractingParabolic
  rw [P.ambientRegularPair_parabolicUnits]

omit [IsTopologicalGroup E] in
theorem ambientRegularPair_coverN :
    P.ambientRegularPair.coverN p = P.coverN p := by
  unfold coverN
  rw [P.ambientRegularPair_nilradical]

theorem ambientRegularPair_coverKANCoordinates (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (g : E) :
    (P.ambientRegularPair.coverCompactCoordinate p hp (P.isMinimalParabolicPair_ambientRegularPair hP) g,
      P.ambientRegularPair.coverSplitCoordinate p hp (P.isMinimalParabolicPair_ambientRegularPair hP) g) =
    (P.coverCompactCoordinate p hp hP g, P.coverSplitCoordinate p hp hP g) := by
  obtain ⟨k, X, n, rfl⟩ := P.exists_coverKAN p hp hP g
  let n' : P.ambientRegularPair.coverN p :=
    ⟨n, (P.ambientRegularPair_coverN p).symm ▸ n.property⟩
  have hP' := P.isMinimalParabolicPair_ambientRegularPair hP
  apply Prod.ext
  · exact (P.ambientRegularPair.coverCompactCoordinate_coverKAN p hp hP' k X n').trans
      (P.coverCompactCoordinate_coverKAN p hp hP k X n).symm
  · exact (P.ambientRegularPair.coverSplitCoordinate_coverKAN p hp hP' k X n').trans
      (P.coverSplitCoordinate_coverKAN p hp hP k X n).symm

theorem ambientRegularPair_oppositeNilradicalLieSpace :
    P.ambientRegularPair.oppositePair.nilradicalLieSpace = P.oppositePair.nilradicalLieSpace := by
  simp only [nilradicalLieSpace, nilradical_oppositePair, ambientRegularPair_oppositeNilradical]

/-- Identify the opposite logarithmic coordinates by their common vector
in the group Lie algebra. -/
def ambientRegularPair_oppositeCoordinateEquiv :
    P.ambientRegularPair.oppositePair.nilradicalLieSpace ≃ₗ[ℝ] P.oppositePair.nilradicalLieSpace :=
  LinearEquiv.ofEq _ _ P.ambientRegularPair_oppositeNilradicalLieSpace

theorem ambientRegularPair_coverOppositeCompactCoordinate (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (Y : P.ambientRegularPair.oppositePair.nilradicalLieSpace) :
    P.ambientRegularPair.coverOppositeCompactCoordinate p hp
        (P.isMinimalParabolicPair_ambientRegularPair hP) Y =
      P.coverOppositeCompactCoordinate p hp hP
        (P.ambientRegularPair_oppositeCoordinateEquiv Y) := by
  have hY : ((P.ambientRegularPair_oppositeCoordinateEquiv Y) : R.lieAlgebra) =
      (Y : R.lieAlgebra) := LinearEquiv.coe_ofEq_apply _ Y
  unfold coverOppositeCompactCoordinate
  rw [hY]
  exact congrArg (QuotientGroup.mk ∘ Prod.fst)
    (P.ambientRegularPair_coverKANCoordinates p hp hP (R.coverExp p (Y : R.lieAlgebra)))

theorem ambientRegularPair_range_coverOppositeCompactCoordinate (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) :
    Set.range (P.ambientRegularPair.coverOppositeCompactCoordinate p hp
        (P.isMinimalParabolicPair_ambientRegularPair hP)) =
      Set.range (P.coverOppositeCompactCoordinate p hp hP) := by
  have he := funext (P.ambientRegularPair_coverOppositeCompactCoordinate p hp hP)
  rw [he]
  exact P.ambientRegularPair_oppositeCoordinateEquiv.surjective.range_comp
    (P.coverOppositeCompactCoordinate p hp hP)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [IsTopologicalGroup E] in
theorem ambientRegularPair_inducedSmooth
    (σ : P.coverM p →* (V →L[ℂ] V)) (ν : P.ComplexDual) :
    P.ambientRegularPair.inducedSmooth p σ ν = P.inducedSmooth p σ ν := by
  ext F
  change (IsSmoothAlong (R.coverOneParameter p) F ∧ _) ↔
    (IsSmoothAlong (R.coverOneParameter p) F ∧ _)
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h g m X n
    let n' : P.ambientRegularPair.coverN p :=
      ⟨n, (P.ambientRegularPair_coverN p).symm ▸ n.property⟩
    have hh := h g m X n'
    change F (g * (m : E) * P.coverA p X * (n : E)) =
      Complex.exp (-(ν X + (P.ambientRegularPair.rho X : ℂ))) • σ m⁻¹ (F g) at hh
    rwa [P.ambientRegularPair_rho] at hh
  · intro h g m X n
    let n' : P.coverN p := ⟨n, P.ambientRegularPair_coverN p ▸ n.property⟩
    change F (g * (m : E) * P.coverA p X * (n : E)) =
      Complex.exp (-(ν X + (P.ambientRegularPair.rho X : ℂ))) • σ m⁻¹ (F g)
    rw [P.ambientRegularPair_rho]
    exact h g m X n'

end Langlands.RealReductive.ParabolicPair
