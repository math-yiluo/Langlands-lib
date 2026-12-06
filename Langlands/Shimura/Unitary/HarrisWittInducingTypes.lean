import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Shimura.Unitary.HarrisWittCartan
import Langlands.Shimura.Unitary.HarrisWittSimpleCoinvariants

/-! # Finiteness of the Levi types of Harris positive coinvariant quotients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

universe u

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Algebra.ParabolicCenterProjection (exists_centerProjection positiveRightIdeal)
open Langlands.Archimedean (IsIrreducibleLieRepresentation)
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I V : Type*} [DecidableEq I] [Fintype I] [AddCommGroup V] [Module ℂ V] (d : I) (r : ℕ)
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "𝔱" => harrisWittCartan d r
local notation "H" => harrisWittRegularElement d r
local notation "HL" => harrisWittLeviRegularElement d r
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "j" => harrisWittCartanLeviInclusion d r

omit [Fintype I] in
private theorem harrisWittHighestWeightFunctional_mem_fibre
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U 𝔱))
    (hp : ∀ z : Subalgebra.center ℂ (U 𝔤), (z : U 𝔤) -
        LieEnvelopingEquiv.map (𝔱).incl (p z : U 𝔱) ∈ positiveRightIdeal H)
    (κ : Subalgebra.center ℂ (U 𝔤) → ℂ)
    (hκ : ∀ z : Subalgebra.center ℂ (U 𝔤), lift ℂ π z = κ z • 1)
    (χ : Subalgebra.center ℂ (U 𝔱) →ₐ[ℂ] ℂ)
    (f : Module.Dual ℂ V)
    (hf : IsHighestWeightFunctional (harrisWittCartan_abelian d r) π (𝔱).incl H χ f) :
    χ ∈ characterFibre p κ := by
  let a := χ.comp ((AlgHom.id ℂ (U 𝔱)).codRestrict (Subalgebra.center ℂ (U 𝔱))
    fun u => AbelianEnveloping.mem_center (harrisWittCartan_abelian d r) u)
  have he (u : U 𝔱) (v : V) :
      f (lift ℂ π (LieEnvelopingEquiv.map (𝔱).incl u) v) = a u * f v := by
    induction u using envInduction generalizing v with
    | algebraMap c =>
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      exact f.map_smul c v
    | ι X =>
      rw [LieEnvelopingEquiv.map_generator, lift_ι_apply]
      exact hf.2.1 X v
    | mul u w hu hw =>
      rw [map_mul, map_mul, Module.End.mul_apply, hu, hw, map_mul, mul_assoc]
    | add u w hu hw =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, hu, hw, map_add, add_mul]
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hf.1 (LinearMap.ext hn)
  have hle : positiveRightIdeal H ≤ LinearMap.ker
      (f.comp ((LinearMap.applyₗ (R := ℂ) v).comp (lift ℂ π).toLinearMap)) := by
    rw [positiveRightIdeal, Submodule.span_le]
    rintro _ ⟨k, Y, hY, u, rfl⟩
    change f (lift ℂ π (ι ℂ Y * u) v) = 0
    rw [map_mul, Module.End.mul_apply, lift_ι_apply]
    exact hf.2.2 Y k hY _
  intro z
  have hz := hle (hp z)
  change f (lift ℂ π ((z : U 𝔤) - LieEnvelopingEquiv.map (𝔱).incl (p z : U 𝔱)) v) = 0 at hz
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero, hκ, he] at hz
  change f (κ z • v) = χ (p z) * f v at hz
  rw [map_smul] at hz
  exact (mul_right_cancel₀ hv hz).symm

/-- The simple Levi quotient of a Harris module admits a highest functional
whose Cartan character lies over the original infinitesimal character. -/
theorem exists_harrisWittSimpleCoinvariantHighestWeight
    (ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V)
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hirr : IsIrreducibleLieRepresentation π)
    (p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U 𝔱))
    (hp : ∀ z : Subalgebra.center ℂ (U 𝔤), (z : U 𝔤) -
        LieEnvelopingEquiv.map (𝔱).incl (p z : U 𝔱) ∈ positiveRightIdeal H)
    (κ : Subalgebra.center ℂ (U 𝔤) → ℂ)
    (hκ : ∀ z : Subalgebra.center ℂ (U 𝔤), lift ℂ π z = κ z • 1) :
    ∃ (P : Submodule ℂ (harrisWittCoinvariants d r π))
      (hP : ∀ X : 𝔩, P ≤ P.comap (harrisWittCoinvariantLie d r π X))
      (χ : Subalgebra.center ℂ (U 𝔱) →ₐ[ℂ] ℂ)
      (f : Module.Dual ℂ (harrisWittCoinvariants d r π ⧸ P)),
      FiniteDimensional ℂ (harrisWittCoinvariants d r π ⧸ P) ∧
      IsIrreducibleLieRepresentation (quotientLieAction (harrisWittCoinvariantLie d r π) P hP) ∧
      χ ∈ characterFibre p κ ∧
      IsHighestWeightFunctional (harrisWittCartan_abelian d r)
        (quotientLieAction (harrisWittCoinvariantLie d r π) P hP) j HL χ f := by
  obtain ⟨pS, hpS⟩ := exists_harrisWittCenterProjection d r
  obtain ⟨P, hP, ζ, hfin, hs, _, hζ⟩ :=
    exists_harrisWittSimpleCoinvariantCharacter d r ρ π hgk hirr pS hpS κ hκ
  let πQ := harrisWittCoinvariantLie d r π
  let πE := quotientLieAction πQ P hP
  have hinj : Function.Injective (j) := fun _ _ h =>
    Subtype.ext (congrArg (fun z : 𝔩 => (z : 𝔤)) h)
  let : FiniteDimensional ℂ 𝔤 :=
    (inferInstance : FiniteDimensional ℂ (ℂ × (I → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ)))
  obtain ⟨pL, hpL⟩ := exists_centerProjection (j) HL
    (span_integral_harrisWittLeviRegular_eigenvectors d r) hinj
    (harrisWittCartanLeviInclusion_range_iff d r)
  let := hfin
  let := hs.1
  obtain ⟨χ, f, _, hf⟩ := exists_highestWeightFunctional (harrisWittCartan_abelian d r) πE (j) HL
    (fun X => (harrisWittCartanLeviInclusion_range_iff d r _).mp ⟨X, rfl⟩)
    pL hpL ζ hζ
  refine ⟨P, hP, χ, f, hfin, hs, ?_, hf⟩
  let Q := lieActionSpan (π.comp (harrisWittPositive d r).incl)
  let q := P.mkQ.comp Q.mkQ
  have hq : Function.Surjective q := P.mkQ_surjective.comp Q.mkQ_surjective
  have hact (X : 𝔩) (v : V) : q (π (X : 𝔤) v) = πE X (q v) := rfl
  let F := f.comp q
  apply harrisWittHighestWeightFunctional_mem_fibre d r π p hp κ hκ χ F
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hf.1
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hq w
    exact DFunLike.congr_fun h v
  · intro X v
    change f (q (π (j X : 𝔩).1 v)) =
      χ (abelianCenterGenerator (harrisWittCartan_abelian d r) X) * f (q v)
    rw [hact (j X)]
    exact hf.2.1 X (q v)
  · intro X k hX v
    obtain ⟨Y, Z, he, hY⟩ := harrisWittRegular_positive_decomposition d r X k hX
    have hZ : Q.mkQ (π (Z : 𝔤) v) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).mpr (Submodule.mem_iSup_of_mem Z ⟨v, rfl⟩)
    have hZ' : F (π (Z : 𝔤) v) = 0 := by
      change f (P.mkQ (Q.mkQ (π (Z : 𝔤) v))) = 0
      rw [hZ, map_zero, map_zero]
    rw [he, map_add, LinearMap.add_apply, map_add, hZ', add_zero]
    change f (q (π (Y : 𝔤) v)) = 0
    rw [hact]
    exact hf.2.2 Y k hY (q v)

/-- A finite-dimensional simple representation of the split centralizer. -/
structure HarrisWittLeviType where
  Space : Type u
  [addCommGroup : AddCommGroup Space]
  [module : Module ℂ Space]
  [finiteDimensional : FiniteDimensional ℂ Space]
  action : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ Space
  irreducible : IsIrreducibleLieRepresentation action

attribute [instance] HarrisWittLeviType.addCommGroup HarrisWittLeviType.module
  HarrisWittLeviType.finiteDimensional

/-- For a fixed scalar centre action, there is a finite family of simple Levi
modules receiving a quotient of the positive coinvariants of every irreducible
Harris matrix module with that action. -/
theorem exists_harrisWittLeviTypeCover (κ : Subalgebra.center ℂ (U 𝔤) → ℂ) :
    ∃ S : Finset (HarrisWittLeviType.{u, _} d r),
      ∀ (W : Type u) [AddCommGroup W] [Module ℂ W]
        (ρ : Representation ℂ (harrisKInfinity (r + 2) I d) W)
        (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W),
        (harrisPair (r + 2) I d).IsGKModule ρ π → IsIrreducibleLieRepresentation π →
        (∀ z : Subalgebra.center ℂ (U 𝔤), lift ℂ π z = κ z • 1) →
        ∃ (T : HarrisWittLeviType.{u, _} d r), T ∈ S ∧ ∃ q : W →ₗ[ℂ] T.Space,
          Function.Surjective q ∧ (∀ (X : 𝔩) (w : W), q (π (X : 𝔤) w) = T.action X (q w)) ∧
          ∀ (Y : harrisWittPositive d r) (w : W), q (π (Y : 𝔤) w) = 0 := by
  classical
  let : FiniteDimensional ℂ 𝔤 :=
    (inferInstance : FiniteDimensional ℂ (ℂ × (I → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ)))
  obtain ⟨p, hpfin, hp⟩ := exists_harrisWittCartanCenterProjection d r
  let good : Set (Subalgebra.center ℂ (U 𝔱) →ₐ[ℂ] ℂ) :=
    {χ | χ ∈ characterFibre p κ ∧ ∃ (T : HarrisWittLeviType.{u, _} d r)
      (f : Module.Dual ℂ T.Space),
      IsHighestWeightFunctional (harrisWittCartan_abelian d r) T.action j HL χ f}
  have hgood : good.Finite := (finite_characterFibre p hpfin κ).subset fun _ h => h.1
  let : Fintype good := hgood.fintype
  let T (χ : good) : HarrisWittLeviType.{u, _} d r := χ.2.2.choose
  let hS := Set.finite_range T
  refine ⟨hS.toFinset, ?_⟩
  intro W _ _ ρ π hgk hirr hκ
  obtain ⟨P, hP, χ, f, hfin, hs, hχ, hf⟩ :=
    exists_harrisWittSimpleCoinvariantHighestWeight d r ρ π hgk hirr p hp κ hκ
  let := hfin
  let πQ := harrisWittCoinvariantLie d r π
  let πE := quotientLieAction πQ P hP
  let T₀ : HarrisWittLeviType.{u, _} d r :=
    { Space := harrisWittCoinvariants d r π ⧸ P, action := πE, irreducible := hs }
  let z : good := ⟨χ, hχ, T₀, f, hf⟩
  obtain ⟨f', hf'⟩ := z.2.2.choose_spec
  have hz : T z ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨z, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_of_matchingHighestWeightFunctionals πE (T z).action hs
    (T z).irreducible (j) HL (harrisWittCartan_abelian d r)
    (fun X => (harrisWittCartanLeviInclusion_range_iff d r X).mpr)
    (span_integral_harrisWittLeviRegular_eigenvectors d r) χ f f' hf hf'
  let Q := lieActionSpan (π.comp (harrisWittPositive d r).incl)
  let q := P.mkQ.comp Q.mkQ
  refine ⟨T z, hz, e.toLinearMap.comp q,
    e.surjective.comp (P.mkQ_surjective.comp Q.mkQ_surjective), ?_, ?_⟩
  · intro X w
    exact he X (q w)
  · intro Y w
    have h : Q.mkQ (π (Y : 𝔤) w) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).mpr (Submodule.mem_iSup_of_mem Y ⟨w, rfl⟩)
    change e (P.mkQ (Q.mkQ (π (Y : 𝔤) w))) = 0
    rw [h, map_zero, map_zero]

end Langlands.Shimura
