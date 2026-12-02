import Langlands.Covering.KazhdanPatterson.CoveredLeviCoinduction
import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Langlands.Covering.KazhdanPatterson.HeisenbergSmoothInduction
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.GroupTheory.MaximalCommutativeSubgroup
import Langlands.Representation.Induction.NormalizerPermutationTransport

/-!
# The preimage of the diagonal torus in a cover of `GL_r` is of Heisenberg type

Let `σ` be a central two-cocycle on `GL_r(F)` with values in the `n`-th roots of unity, with `n`
invertible in the nonarchimedean local field `F`, and let `T̃ = p⁻¹(T)` be the preimage of the
diagonal torus `T` in the cover `σ.Extension` (`leviPreimage (singletons r) σ`). This module
shows that `T̃`, with the image `A` of the coefficients, is of Heisenberg type
(`isHeisenbergType_leviPreimage_singletons`): `A` is finite, cyclic and central, every commutator
of `T̃` lies in `A` because `T` is commutative, and `T̃` modulo its centre is finite because the
`n`-th power of every element of `T̃` is central and `Fˣ / Fˣⁿ` is finite. A maximal commutative
subgroup of `T̃` is Lagrangian, and a character of it agreeing with a faithful character on the
coefficients is injective on `A`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup
open scoped commutatorElement
open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The diagonal matrix of a family of units, as a homomorphism `(Fˣ)^r → GL_r(F)`. -/
def torusDiagonal (F : Type u) [Field F] (r : ℕ) : (Fin r → Fˣ) →* GeneralLinear r F :=
  ((singletons r).leviEmbedding F).comp (singletonLevi F)

/-- The Levi element of the singleton shape whose block diagonal matrix is the projection of an
element of the torus preimage. -/
def torusLeviElement : leviPreimage (singletons r) σ →* (singletons r).Levi F :=
  (MonoidHom.ofInjective ((singletons r).leviEmbedding_injective F)).symm.toMonoidHom.comp
    (((projection σ).comp (leviPreimage (singletons r) σ).subtype).codRestrict _ fun y => y.2)

/-- The diagonal entries of the projection of an element of the torus preimage. -/
def torusUnits : leviPreimage (singletons r) σ →* (Fin r → Fˣ) :=
  (MonoidHom.pi fun i => GeneralLinear.determinant.comp (Pi.evalMonoidHom _ i)).comp
    (torusLeviElement σ)

/-- An element of the torus preimage projects to the diagonal matrix of its diagonal entries. -/
theorem torusDiagonal_torusUnits (y : leviPreimage (singletons r) σ) :
    torusDiagonal F r (torusUnits σ y) = projection σ y := by
  have h : singletonLevi F (torusUnits σ y) = torusLeviElement σ y :=
    GeneralLinear.BlockShape.singletonLevi_singletonLeviUnits F (torusLeviElement σ y)
  change (singletons r).leviEmbedding F (singletonLevi F (torusUnits σ y)) = _
  rw [h]
  exact MonoidHom.apply_ofInjective_symm ((singletons r).leviEmbedding_injective F) _

/-- A lift of a diagonal matrix lies in the torus preimage. -/
theorem mem_leviPreimage_singletons_of_projection_eq {x : σ.Extension} {s : Fin r → Fˣ}
    (hx : projection σ x = torusDiagonal F r s) : x ∈ leviPreimage (singletons r) σ :=
  ⟨singletonLevi F s, hx.symm⟩

/-- Elements of the torus preimage have commuting projections. -/
theorem commute_projection_leviPreimage_singletons (x y : leviPreimage (singletons r) σ) :
    Commute (projection σ x) (projection σ y) := by
  rw [← torusDiagonal_torusUnits σ x, ← torusDiagonal_torusUnits σ y]
  exact (Commute.all _ _).map _

/-- An element of the torus preimage in the projection kernel is central in the torus preimage. -/
theorem mem_center_leviPreimage_of_projection_eq_one {y : leviPreimage (singletons r) σ}
    (hy : projection σ y = 1) : y ∈ center (leviPreimage (singletons r) σ) :=
  mem_center_iff.mpr fun g =>
    Subtype.ext (mem_center_iff.mp (σ.ker_projection_le_center hy) (g : σ.Extension))

/-- The coefficients are central in the torus preimage. -/
theorem range_leviCoefficientInclusion_le_center :
    (leviCoefficientInclusion σ (singletons r)).range ≤ center (leviPreimage (singletons r) σ) := by
  rintro _ ⟨a, rfl⟩
  exact leviPreimageCoefficientInclusion_mem_center (singletons r) σ a

/-- Every commutator in the torus preimage is a coefficient: the torus is commutative. -/
theorem commutatorElement_mem_range_leviCoefficientInclusion
    (x y : leviPreimage (singletons r) σ) :
    ⁅x, y⁆ ∈ (leviCoefficientInclusion σ (singletons r)).range := by
  have hk : ((⁅x, y⁆ : leviPreimage (singletons r) σ) : σ.Extension) ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker,
      show ((⁅x, y⁆ : leviPreimage (singletons r) σ) : σ.Extension) = ⁅(x : σ.Extension), (y : σ.Extension)⁆ from
        map_commutatorElement (leviPreimage (singletons r) σ).subtype x y,
      map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact commute_projection_leviPreimage_singletons σ x y
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨a, ha⟩ := hk
  exact ⟨a, Subtype.ext ha⟩

/-- The coefficients are killed by `n`. -/
theorem pow_eq_one_of_mem_range_leviCoefficientInclusion {a : leviPreimage (singletons r) σ}
    (ha : a ∈ (leviCoefficientInclusion σ (singletons r)).range) : a ^ n = 1 := by
  obtain ⟨b, rfl⟩ := ha
  rw [← map_pow, show b ^ n = 1 from Subtype.ext b.property, map_one]

/-- The `n`-th power of every element of the torus preimage is central. -/
theorem pow_mem_center_leviPreimage_singletons (x : leviPreimage (singletons r) σ) :
    x ^ n ∈ center (leviPreimage (singletons r) σ) :=
  pow_mem_center_of_commutator_mem (range_leviCoefficientInclusion_le_center σ)
    (commutatorElement_mem_range_leviCoefficientInclusion σ)
    (fun _ ha => pow_eq_one_of_mem_range_leviCoefficientInclusion σ ha) x

/-- An element of the torus preimage whose diagonal entries are `n`-th powers is central. -/
theorem mem_center_of_torusUnits_eq_pow {y : leviPreimage (singletons r) σ} {s : Fin r → Fˣ}
    (hs : s ^ n = torusUnits σ y) : y ∈ center (leviPreimage (singletons r) σ) := by
  obtain ⟨x, hx⟩ := projection_surjective σ (torusDiagonal F r s)
  let xN : leviPreimage (singletons r) σ := ⟨x, mem_leviPreimage_singletons_of_projection_eq σ hx⟩
  have hk : (xN ^ n)⁻¹ * y ∈ center (leviPreimage (singletons r) σ) := by
    apply mem_center_leviPreimage_of_projection_eq_one
    rw [coe_mul, coe_inv, coe_pow, map_mul, map_inv, map_pow,
      show projection σ (xN : σ.Extension) = torusDiagonal F r s from hx,
      ← torusDiagonal_torusUnits σ y, ← map_pow, ← map_inv, ← map_mul, hs, inv_mul_cancel,
      map_one]
  simpa only [mul_inv_cancel_left] using
    mul_mem (pow_mem_center_leviPreimage_singletons σ xN) hk

section LocalField

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The torus preimage modulo its centre is finite: an element whose diagonal entries are all
`n`-th powers is central, and `Fˣ / Fˣⁿ` is finite. -/
theorem finite_quotient_center_leviPreimage_singletons (hn : (n : F) ≠ 0) :
    Finite (leviPreimage (singletons r) σ ⧸ center (leviPreimage (singletons r) σ)) := by
  have : Finite (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) :=
    GaloisCohomology.Local.finite_quotient_range_powMonoidHom hn
  let ψ : leviPreimage (singletons r) σ →* (Fin r → Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) :=
    (MonoidHom.compLeft (QuotientGroup.mk' _) (Fin r)).comp (torusUnits σ)
  have hker : ψ.ker ≤ center (leviPreimage (singletons r) σ) := by
    intro y hy
    have h : ∀ i, ∃ s : Fˣ, s ^ n = torusUnits σ y i := fun i =>
      (QuotientGroup.eq_one_iff _).mp (congrFun (MonoidHom.mem_ker.mp hy) i)
    choose s hs using h
    exact mem_center_of_torusUnits_eq_pow σ (s := s) (funext hs)
  have : Finite (Fin r → Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) := Pi.finite
  have : Finite (MonoidHom.range (G := leviPreimage (singletons r) σ)
      (N := Fin r → Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) ψ) := Subtype.finite
  have : ψ.ker.FiniteIndex :=
    Subgroup.finiteIndex_ker (G' := Fin r → Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) ψ
  have : (center (leviPreimage (singletons r) σ)).FiniteIndex := Subgroup.finiteIndex_of_le hker
  exact Subgroup.finite_quotient_of_finiteIndex

/-- Kazhdan–Patterson, §0.3: the preimage of the diagonal torus in the cover, with the image of
the coefficients, is of Heisenberg type. -/
theorem isHeisenbergType_leviPreimage_singletons (hn : (n : F) ≠ 0) :
    IsHeisenbergType (leviCoefficientInclusion σ (singletons r)).range := by
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  exact
    { le_center := range_leviCoefficientInclusion_le_center σ
      isCyclic := isCyclic_of_surjective _ (leviCoefficientInclusion σ (singletons r)).rangeRestrict_surjective
      finite := Finite.of_surjective _ (leviCoefficientInclusion σ (singletons r)).rangeRestrict_surjective
      commutator_mem := commutatorElement_mem_range_leviCoefficientInclusion σ
      finite_quotient := finite_quotient_center_leviPreimage_singletons σ hn }

end LocalField

/-- A maximal commutative subgroup of the torus preimage is Lagrangian. -/
theorem isLagrangian_of_isMaximalCommutative {Ω : Subgroup (leviPreimage (singletons r) σ)}
    (hΩ : GroupTheory.IsMaximalCommutative Ω) : IsLagrangian Ω :=
  (GroupTheory.isMaximalCommutative_iff_centralizer_eq Ω).mp hΩ

/-- A character of a subgroup containing the coefficients that agrees with a faithful character on
them is injective on the coefficients. -/
theorem injective_comp_inclusion_range_leviCoefficientInclusion
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {Ω : Subgroup (leviPreimage (singletons r) σ)}
    (hΩ : ∀ a, leviCoefficientInclusion σ (singletons r) a ∈ Ω) (ω : Ω →* ℂˣ)
    (hω : ∀ a, ω ⟨_, hΩ a⟩ = ε.val a)
    (hle : (leviCoefficientInclusion σ (singletons r)).range ≤ Ω) :
    Function.Injective (ω.comp (Subgroup.inclusion hle)) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
  have h' : ε.val a = ε.val b := by
    rw [← hω a, ← hω b]
    exact h
  rw [ε.property h']

end Langlands.KazhdanPatterson
