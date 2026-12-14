import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayRationalDual
import Langlands.AbelianScheme.LocalIsogenyRationalInverse
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement
import Langlands.AbelianScheme.Tate.WeilAlongHom0
import Langlands.AbelianScheme.Tate.WeilRationalPolarizationAlternationProof
import Langlands.AlgebraicGeometry.Picard.FiniteWeilAlternationProof
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # The form of a rational polarization in an away frame -/
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : AbelianScheme (Spec (CommRingCat.of k))}
    (P : Prerequisites.{u}) (W : DualWitness A)
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k))
    {p : ℕ} {g : ℕ} (dim : A.HasRelativeDimension g)
    (hu : ∀ n : ℕ, 0 < n → n.Coprime p → IsUnit (n : Γ(Spec (CommRingCat.of k), ⊤)))
    [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "D" => W.dual P
local notation "T" => Over.mk s
local notation "R" => Γ((T).left, ⊤)
local notation "J" => (fun n : ℕ => Nat.Coprime n p)
local notation "Af" => PrimeToFiniteAdeles p
local notation "MX" => GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
local notation "MY" => GroupScheme.Tate.primeToFiniteAdeleModule (D).toGrp T hAway
local notation "MZ" => TateTwist.Divisibility.primeToFiniteAdeleModule R hAway
local notation "Z" => TateTwist.Divisibility.RationalAway R p
local notation "X" => Tate.RationalAwayAt A s p
local notation "form" => awayAdelicWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.geometry W.inverseBundle W.evaluation compatibility T
local notation "rat" => rationalWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.geometry W.inverseBundle W.evaluation compatibility T

variable (lam : Hom0 A (W.dual P)) (hlam : W.IsRationalPolarization P lam)

include hlam in
omit [IsAlgClosed k] [IsAlgClosed Ω] [Fact p.Prime] in
private theorem polarization_bijective : Function.Bijective (Tate.rationalHomMap T J lam) := by
  obtain ⟨d, μ, hd, hμ, he⟩ := hlam
  let := hμ.1.isIso_rationalization_of_localRing
  have hbij : Function.Bijective (Tate.rationalHomMap T J (homToHom0 μ)) :=
    (Tate.rationalIso (A := A) (B := W.dual P) T J (asIso ((rationalization _).map μ))).bijective
  rw [he, map_smul] at hbij
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · intro x y heq
    apply hbij.1
    exact congrArg ((d : ℚ) • ·) heq
  · intro y
    obtain ⟨x, hx⟩ := hbij.2 ((d : ℚ) • y)
    change (d : ℚ) • Tate.rationalHomMap T J lam x = _ at hx
    exact ⟨x, by simpa only [inv_smul_smul₀ hdq] using congrArg (fun z => (d : ℚ)⁻¹ • z) hx⟩

include hlam in
omit [IsAlgClosed k] [IsAlgClosed Ω] [Fact p.Prime] in
private theorem polarization_alt (x : X) : rat lam J x x = 0 := by
  obtain ⟨d, μ, hd, hμ, he⟩ := hlam
  have hz : rat (Rationalization.ofHom μ) J x x = 0 := by
    rw [rationalWeilAlongHom0BilinearMap_ofHom]
    exact rationalWeilAlongPolarization_isAlt P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      compatibility relativeFiniteWeilAlternation W.hasDual W.geometry W.inverseBundle W.evaluation
      T μ hμ J x
  change rat (homToHom0 μ) J x x = 0 at hz
  have heq := congrArg (fun l : Hom0 A (W.dual P) => rat l J x x) he
  have heq' : rat ((d : ℚ) • lam) J x x = 0 := heq.symm.trans hz
  rw [rationalWeilAlongHom0BilinearMap_smul] at heq'
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simpa only [inv_smul_smul₀ hdq, smul_zero] using congrArg (fun z => (d : ℚ)⁻¹ • z) heq'

variable {V : Type*} [AddCommGroup V] [Module (PrimeToFiniteAdeles p) V]
    (η : letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp (Over.mk s) hAway
         V ≃ₗ[PrimeToFiniteAdeles p] Tate.RationalAwayAt A s p)
    (τ : letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk s).left, ⊤) hAway
         TateTwist.Divisibility.RationalAway Γ((Over.mk s).left, ⊤) p ≃ₗ[PrimeToFiniteAdeles p] PrimeToFiniteAdeles p)

/-- Pull the polarization pairing through a Tate frame, expressing the result
in an adelic coordinate on the Tate twist. -/
def framedForm : LinearMap.BilinForm Af V := by
  letI := MX
  letI := MZ
  exact ((form lam hAway).compl₁₂ η.toLinearMap η.toLinearMap).compr₂ τ.toLinearMap

local notation "B" => framedForm P W compatibility s hAway lam η τ

omit [IsAlgClosed k] [IsAlgClosed Ω] [Fact p.Prime] in
theorem framedForm_apply (x y : V) : (B) x y = τ (form lam hAway (η x) (η y)) := rfl

include hlam in
omit [IsAlgClosed k] [IsAlgClosed Ω] [Fact p.Prime] in
theorem framedForm_alt : (B).IsAlt := by
  intro x
  change τ (rat lam J (η x) (η x)) = 0
  rw [polarization_alt P W compatibility s lam hlam, map_zero]

include dim hu hlam in
theorem framedForm_perfect : (B).IsPerfPair := by
  let := MX
  let := MY
  let := MZ
  let f : X ≃ₗ[Af] Tate.RationalAwayAt (D) s p :=
    LinearEquiv.ofBijective (Tate.primeToFiniteAdeleHomMap T hAway lam)
      (polarization_bijective P W s lam hlam)
  let e := rationalDuality P W compatibility s dim hu hAway
  have hr : Function.Bijective (B).flip :=
    (η.symm.arrowCongr τ).bijective.comp (e.bijective.comp (f.bijective.comp η.bijective))
  refine ⟨?_, hr⟩
  have he : (B) = -(B).flip := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact ((framedForm_alt P W compatibility s hAway lam hlam η τ).neg_eq y x).symm
  rw [he]
  exact (Equiv.neg _).bijective.comp hr

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
