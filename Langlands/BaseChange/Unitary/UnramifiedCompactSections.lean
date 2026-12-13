import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoidReduction
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction
import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalVector
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

noncomputable section

open scoped CategoryTheory.MonObj
open _root_.AlgebraicGeometry (IsAffineHom IsAffine isAffine_of_isAffineHom Smooth)
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

namespace CompactSections

variable {M : RationalBorelModel k B} {RM : RationalRootModel M R}

omit [LocallyCompactSpace G] in
theorem nonarch (M : RationalBorelModel k B) : NonarchimedeanGroup G := by
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : Smooth M.group.X.hom := M.reductive.smooth
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  let : T2Space k := BruhatTits.localField_t2Space k
  let : IsTopologicalGroup (rationalPoints M.group) := rationalPoint_isTopologicalGroup k M.group
  let : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  let : LocallyCompactSpace (rationalPoints M.group) := rationalPoint_locallyCompactSpace k M.group
  let : NonarchimedeanGroup (rationalPoints M.group) := by
    constructor
    intro V hV
    obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints M.group)).mp (BruhatTits.rationalPoint_isLocallyProfinite k M.group)).2 V hV
    exact ⟨K, hK⟩
  exact NonarchimedeanGroup.nonarchimedean_of_emb M.points.toMonoidHom M.topology.isOpenEmbedding

theorem isIwasawa (hI : UnramifiedBorelIwasawaDecomposition M)
    (hC : UnramifiedHyperspecialChamber R M RM) : B.IsIwasawa := by
  refine ⟨fun g => ?_, hC.1⟩
  obtain ⟨p, hp, κ, hκ, rfl⟩ := hI g
  exact ⟨κ⁻¹, B.level.subgroup.inv_mem hκ, by simpa using hp⟩

theorem spherical (M : RationalBorelModel k B) (hB : B.IsIwasawa)
    (χ : B.UnramifiedCharacter) : ∃ f, B.IsStandardSphericalVector χ f := by
  let := nonarch M
  exact ⟨_, hB.isStandardSphericalVector_sphericalVector χ⟩

theorem extend (M : RationalBorelModel k B) (hB : B.IsIwasawa)
    {χ : B.UnramifiedCharacter} (f : B.principalSeries χ) (ψ : B.UnramifiedCharacter) :
    ∃ f' : B.principalSeries ψ, ∀ κ : B.level.subgroup, B.eval ψ f' κ = B.eval χ f κ := by
  let := nonarch M
  let ν := ψ.toMonoidHom / χ.toMonoidHom
  have hν : ∀ m : B.borel.M, (m : G) ∈ B.level.subgroup → ν m = 1 := by
    intro m hm
    exact div_eq_one.mpr ((ψ.trivial_on_level hm).trans (χ.trivial_on_level hm).symm)
  obtain ⟨J, hJ⟩ := B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
    χ.smoothCharacter.toSmoothRep f
  let F : G → ℂ := fun g => B.eval χ f g * hB.iwasawaFunction ν g
  refine ⟨B.trivialRadical.smoothFunctionOf B.borel.halfModulus
    ψ.smoothCharacter.toSmoothRep.representation F ?_ (J ⊓ B.level.openSubgroup) ?_, ?_⟩
  · intro u m g
    have hi := hB.iwasawaFunction_mul_borel ν hν (B.borel.combine u m) g
    rw [B.borel.combine_val, B.borel.projection_combine] at hi
    have hf := B.trivialRadical.normalizedInductionFunctor_covariant_P
      χ.smoothCharacter.toSmoothRep f (B.borel.combine u m) g
    rw [B.borel.combine_val, B.borel.projection_combine] at hf
    change B.eval χ f ((u : G) * m * g) = (((1 : ℂˣ) : ℂ) * (B.borel.halfModulus m : ℂ)) *
      ((χ.toMonoidHom m : ℂ) * B.eval χ f g) at hf
    change F _ = (((1 : ℂˣ) : ℂ) * (B.borel.halfModulus m : ℂ)) • ((ψ.toMonoidHom m : ℂ) • F g)
    simp only [F, hi, hf, smul_eq_mul, Units.val_one, one_mul, ν, MonoidHom.div_apply,
      Units.val_div_eq_div_val]
    field_simp
  · intro x g
    dsimp only [F]
    rw [hB.iwasawaFunction_mul_level ν hν g x.property.2]
    exact congrArg (· * _) (hJ ⟨x, x.property.1⟩ g)
  · intro κ
    change F κ = _
    have he := hB.iwasawaFunction_mul_level ν hν 1 κ.property
    rw [one_mul, hB.iwasawaFunction_one ν hν] at he
    simp only [F, he, mul_one]

theorem commonLevel (hI : UnramifiedBorelIwasawaDecomposition M)
    {χ : B.UnramifiedCharacter} (f : B.principalSeries χ) :
    ∃ J : OpenSubgroup G, ∀ (ψ : B.UnramifiedCharacter) (g : B.principalSeries ψ),
      (∀ κ : B.level.subgroup, B.eval ψ g κ = B.eval χ f κ) →
        g ∈ fixedVectors (B.principalSeries ψ).representation J.toSubgroup := by
  obtain ⟨J, hJ⟩ := B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
    χ.smoothCharacter.toSmoothRep f
  refine ⟨J ⊓ B.level.openSubgroup, fun ψ g hg x => ?_⟩
  apply principalSeries_eq_of_eval_level hI
  intro κ
  exact (hg (κ * ⟨x, x.property.2⟩)).trans ((hJ ⟨x, x.property.1⟩ κ).trans (hg κ).symm)

theorem standard_iff (hI : UnramifiedBorelIwasawaDecomposition M)
    {χ : B.UnramifiedCharacter} {f : B.principalSeries χ} :
    B.IsStandardSphericalVector χ f ↔ ∀ κ : B.level.subgroup, B.eval χ f κ = 1 := by
  constructor
  · rintro ⟨h, hf⟩ κ
    have he := congrArg (fun g => B.eval χ g 1) (h κ)
    change B.eval χ f (1 * (κ : G)) = B.eval χ f 1 at he
    rwa [one_mul, hf] at he
  · intro h
    refine ⟨fun x => principalSeries_eq_of_eval_level hI fun κ => ?_, h 1⟩
    exact (h (κ * x)).trans (h κ).symm

end CompactSections

end Langlands.BaseChange.Unitary.PrincipalSeries
