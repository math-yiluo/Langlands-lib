import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityReduction
import Langlands.Covering.KazhdanPatterson.HeisenbergSmoothInduction
import Langlands.Covering.KazhdanPatterson.KPRankOneSquareIntegrability
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.BushnellKutzko.CoinductionAtFiniteIndex
import Langlands.Representation.Classification.ConstituentRelations

/-! # Genuine representations with prescribed central character in rank one -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open NormalizedTwoCocycle.Extension (projection inl)
open Subgroup (center inclusion)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

/-- A smooth central character faithful on the coefficient subgroup gives a smooth
irreducible representation of degree the square root of the central index. -/
theorem IsHeisenbergType.exists_smoothRep_finrank_sq {N : Type u} [Group N]
    [TopologicalSpace N] [NonarchimedeanGroup N] [T2Space N] {A : Subgroup N}
    (hN : IsHeisenbergType A) (χ : center N →* ℂˣ) (ho : IsOpen (χ.ker : Set (center N)))
    (hi : Function.Injective (χ.comp (inclusion hN.le_center))) :
    ∃ V : SmoothRep.{0,u,u} ℂ N, V.IsIrreducible ∧
      Classification.HasScalarCharacter V.representation (center N).subtype χ ∧
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V ^ 2 = (center N).index := by
  have : (center N).FiniteIndex := hN.isSpecialPair.finiteIndex
  have hZ : IsOpen (center N : Set N) := by
    apply (center N).isOpen_of_isClosed_of_finiteIndex
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨L, hL⟩ := exists_isLagrangian hN
  have : L.FiniteIndex := Subgroup.finiteIndex_of_le hL.center_le
  obtain ⟨θ, hθ, he⟩ := exists_extension_isOpen_ker hL.center_le
    (Subgroup.le_centralizer_iff_isMulCommutative.mp hL.le_centralizer) hZ χ ho
  have hi' : Function.Injective (θ.comp (inclusion (hN.le_of_isLagrangian hL))) := by
    rw [← he] at hi
    exact hi
  let V := SmoothRep.of (stoneVonNeumannRepresentation L θ) (isSmooth_coind_lagrangian hN hL θ hi' hθ)
  refine ⟨V, isIrreducible_stoneVonNeumannRepresentation hN hL θ hi', ?_,
    BushnellKutzko.finiteDimensional_coind_of_finiteIndex (characterRepresentation θ), ?_⟩
  · intro z f
    rw [← he]
    exact stoneVonNeumannRepresentation_apply_of_mem_center θ z.property (hL.center_le z.property) f
  · change Module.finrank ℂ (Representation.coindV L.subtype (characterRepresentation θ)) ^ 2 = _
    rw [BushnellKutzko.finrank_coind_of_finiteIndex, Module.finrank_self, mul_one,
      index_center_eq_sq hN hL]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F))

/-- Every central extension of `GL₁` by `μₙ` over a local field with `n` nonzero in the
field is of Heisenberg type. -/
theorem isHeisenbergType_rankOne (hn : (n : F) ≠ 0) : IsHeisenbergType (inl σ).range := by
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  refine ⟨?_, isCyclic_of_surjective _ (inl σ).rangeRestrict_surjective,
    Finite.of_surjective _ (inl σ).rangeRestrict_surjective, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact σ.inl_mem_center a
  · intro x y
    have hk : ⁅x, y⁆ ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      rw [← RankinSelberg.scalar_determinant_rankOne (projection σ x),
        ← RankinSelberg.scalar_determinant_rankOne (projection σ y)]
      exact (Commute.all _ _).map scalar
    exact ⟨_, σ.inl_kernelCoefficient ⟨_, hk⟩⟩
  · let Q := Fˣ ⧸ (powMonoidHom (α := Fˣ) n).range
    have : Finite Q := GaloisCohomology.Local.finite_quotient_range_powMonoidHom hn
    let f : σ.Extension →* Q := (QuotientGroup.mk' _).comp (determinant.comp (projection σ))
    have hker : f.ker ≤ center σ.Extension := by
      intro x hx
      obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hx)
      change a ^ n = determinant (projection σ x) at ha
      have hk : x * (scalarPowerLift σ n a)⁻¹ ∈ (projection σ).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, projection_scalarPowerLift, ha,
          RankinSelberg.scalar_determinant_rankOne, mul_inv_cancel]
      simpa only [inv_mul_cancel_right] using (center σ.Extension).mul_mem
        (σ.ker_projection_le_center hk) (scalarPowerLift_mem_center σ n (fun b => Subtype.ext b.property) a)
    have : f.ker.FiniteIndex := Subgroup.finiteIndex_ker f
    have : (center σ.Extension).FiniteIndex := Subgroup.finiteIndex_of_le hker
    exact Subgroup.finite_quotient_of_finiteIndex

/-- A genuine irreducible smooth representation in rank one with prescribed smooth
central character and the Stone–von Neumann degree. -/
def KPRankOneGenuineDegreeStatement : Prop :=
  ∀ (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (m : ℕ), (m : E) ≠ 0 →
  ∀ (G : CentralTwoCocycle (GeneralLinear 1 E) (rootsOfUnity m E))
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity m E))
    (χ : center G.Extension →* ℂˣ), (∀ a, χ ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    letI := D.topology
    IsOpen (χ.ker : Set (center G.Extension)) →
    ∃ L : KPGenuineSmoothRep.{u,u} G D.topology ε, L.obj.IsIrreducible ∧
      Classification.HasScalarCharacter L.obj.representation (center G.Extension).subtype χ ∧
      FiniteDimensional ℂ L.obj ∧ Module.finrank ℂ L.obj ^ 2 = (center G.Extension).index

/-- Apply the Heisenberg construction with the coefficient subgroup of the cover. -/
theorem kpRankOneGenuineDegree : KPRankOneGenuineDegreeStatement.{u} := by
  intro E _ _ _ _ m hm G D ε χ hχ
  let : TopologicalSpace G.Extension := D.topology
  let : T2Space (GeneralLinear 1 E) := LocalFieldTopology.generalLinear_t2Space E 1
  let : NonarchimedeanGroup (GeneralLinear 1 E) := LocalFieldTopology.generalLinear_nonarchimedean E 1
  let : T2Space G.Extension := D.t2Space
  let : NonarchimedeanGroup G.Extension := D.nonarchimedeanGroup
  intro ho
  have hG := isHeisenbergType_rankOne G hm
  have hi : Function.Injective (χ.comp (inclusion hG.le_center)) := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
    apply Subtype.ext
    apply congrArg (inl G)
    apply ε.property
    rw [← hχ, ← hχ]
    exact h
  obtain ⟨V, hirr, hact, hfin, hdeg⟩ := hG.exists_smoothRep_finrank_sq χ ho hi
  refine ⟨⟨V, ?_⟩, hirr, hact, hfin, hdeg⟩
  intro a v
  rw [← hχ]
  exact hact ⟨inl G a, G.inl_mem_center a⟩ v

end Langlands.KazhdanPatterson
