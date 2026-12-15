import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSingleFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAdelicProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAwayProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateRankProof
import Langlands.AbelianScheme.Tate.GeometricAdelicRankProof
import Langlands.AbelianScheme.Tate.AwayPlaceCoordinates

/-! # The single-factor Tate comparison -/
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open Langlands.Global.PrimeToFiniteAdeleCoordinates Filter
open private virtualTateChart from Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAwayProof
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M)

set_option maxHeartbeats 1000000 in
private theorem singleLocalFrame (hρ : Function.Injective ρ) (hg : ρ g = X.frobenius)
    (hc : ∀ f : End0 X.abelian, f ∈ ρ.range ↔ ∀ a, Commute (ρ a) f)
    (d : ℕ) (hd : X.abelian.HasRelativeDimension d) (ℓ : ℕ) [Fact ℓ.Prime] (hne : ℓ ≠ p) :
    let T := Over.mk (𝟙 (Spec (.of (LocalResidueClosure v.1))))
    2 * d = Module.finrank ℚ M ∧
      ∃ e : (ℚ_[ℓ] ⊗[ℚ] M) ≃ₗ[ℚ_[ℓ]] Rational X.abelian T ℓ,
        ∀ a x, rationalEndAction T ℓ X.abelian (ρ a) (e x) = e ((1 ⊗ₜ[ℚ] a) * x) := by
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  obtain ⟨alg, tower, scal, _⟩ := virtualAwaySplitting X ρ g hg
  let j : M ≃ₗ[M] C := LinearEquiv.ofBijective (Algebra.linearMap M C) (by
    constructor
    · intro a b he
      exact hρ ((scal a).symm.trans ((congrArg Subtype.val he).trans (scal b)))
    · intro y
      have hy := y.property
      rw [Subalgebra.mem_centralizer_iff] at hy
      obtain ⟨a, ha⟩ := (hc y.val).mpr fun a => hy _ ⟨a, rfl⟩
      exact ⟨a, Subtype.ext ((scal a).trans ha)⟩)
  have : FiniteDimensional M C := Module.Finite.equiv j
  have rank : Module.finrank M C = 1 * 1 := by rw [← j.finrank_eq, Module.finrank_self, one_mul]
  obtain ⟨fin, dim, F, hi, he, full⟩ := virtualTateChart X ρ g hg ℓ hne d hd
  obtain ⟨eq, chart⟩ := virtualEndRank (M := M) F 1 hi rank
  have H' : ∀ y, (∀ a : M, Commute (F (1 ⊗ₜ[ℚ] algebraMap M C a)) y) → y ∈ F.range := by
    intro y hy
    apply full y
    intro a
    have ha := hy a
    rw [he, one_smul, scal] at ha
    exact ha
  obtain ⟨u, hu⟩ := chart H'
  let i := (LinearEquiv.funUnique (Fin 1) ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] M)).symm
  refine ⟨dim.symm.trans ((eq.mp H').trans (one_mul _)), i.trans u, fun a x => ?_⟩
  have h := hu 1 a (i x)
  rw [he, one_smul, scal] at h
  exact h.symm

open Langlands.GroupScheme.Tate.AwayPlace in
private theorem evalSurj {S : Scheme.{0}} (A : AbelianScheme S) (T : Over S)
    (p : ℕ) (w : PrimeToFinitePlace p) : Function.Surjective (tateEval A.toGrp T p w) := by
  classical
  intro x
  let z := Pi.single (M := fun v : PrimeToFinitePlace p => Rational A T (placePrime p v)) w x
  have hz : ∀ᶠ v in cofinite, z v ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T (placePrime p v) := by
    filter_upwards [eventually_cofinite_ne w] with v hv
    simp only [z, Pi.single_eq_of_ne hv]
    exact Submodule.zero_mem _
  exact ⟨ofTate A.toGrp T p z hz, (tateEval_ofTate A.toGrp T p z hz w).trans (Pi.single_eq_same _ _)⟩

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def awayAction {S : Scheme.{0}} (A : AbelianScheme S) (T : Over S)
    {p : ℕ} {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
    letI := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower A.toGrp T hAway
    End0 A →ₐ[ℚ] Module.End (PrimeToFiniteAdeles p) (Tate.RationalAway A T p) := by
  letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower A.toGrp T hAway
  let f := Tate.rationalEndAction A T (fun n => n.Coprime p)
  exact
    { toFun := fun a =>
        { toFun := f a
          map_add' := map_add (f a)
          map_smul' := Tate.rationalHomMap_primeToFiniteAdeleAction T hAway a.asHom }
      map_zero' := by ext x; exact LinearMap.congr_fun (map_zero f) x
      map_one' := by ext x; exact LinearMap.congr_fun (map_one f) x
      map_add' := fun a b => by ext x; exact LinearMap.congr_fun (map_add f a b) x
      map_mul' := fun a b => by ext x; exact LinearMap.congr_fun (map_mul f a b) x
      commutes' := fun q => by ext x; exact LinearMap.congr_fun (f.commutes q) x }

set_option maxHeartbeats 2000000 in
theorem virtualSingleFrame {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) :
    VirtualSingleFrameStatement X ρ g hAway := by
  intro hρ hg hc
  let κ := LocalResidueClosure v.1
  let k₀ := ResidueField (CMIntegralTraitRing v.1)
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k₀
  let T := Over.mk (𝟙 (Spec (.of κ)))
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower X.abelian.toGrp T hAway
  have : ConnectedSpace X.abelian.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton X.abelian.X.hom
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ X.abelian.X.hom inferInstance inferInstance
  have dim : 2 * d = Module.finrank ℚ M := by
    obtain ⟨ℓ, hℓ, prime⟩ := Nat.exists_infinite_primes (p + 1)
    have : Fact ℓ.Prime := ⟨prime⟩
    exact (singleLocalFrame X ρ g hρ hg hc d hd ℓ (by omega)).1
  refine ⟨⟨d, hd, dim⟩, ?_⟩
  let R := (awayAction X.abelian T hAway).comp ρ
  apply virtualAdelicField R
  · have hu (n : ℕ) (_hn : 0 < n) (hnp : n.Coprime p) : IsUnit (n : Γ(Spec (.of κ), ⊤)) := by
      have hn : (n : κ) ≠ 0 := fun h => (Fact.out : p.Prime).coprime_iff_not_dvd.mp hnp.symm
        ((CharP.cast_eq_zero_iff κ p n).mp h)
      let f : κ →+* Γ(Spec (CommRingCat.of κ), ⊤) := (Scheme.ΓSpecIso (.of κ)).inv.hom
      rw [← map_natCast f n]
      exact (isUnit_iff_ne_zero.mpr hn).map f
    obtain ⟨e⟩ := ((Tate.geometricAdelicRank _ X.abelian d hd).2 p hu κ (𝟙 _)).2 h hAway
    rw [dim] at e
    exact ⟨((Module.finBasis ℚ M).baseChange (PrimeToFiniteAdeles p)).equivFun.trans e⟩
  intro w
  let ℓ := (placePrime p w).val
  have hne : ℓ ≠ p := by
    intro H
    have H' : ℓ.Coprime p := coprime_placePrime p w
    rw [H, Nat.coprime_self] at H'
    exact (Fact.out : p.Prime).ne_one H'
  obtain ⟨e, he⟩ := (singleLocalFrame X ρ g hρ hg hc d hd ℓ hne).2
  let π := GroupScheme.Tate.AwayPlace.tateEval X.abelian.toGrp T p w
  refine ⟨(e.symm.restrictScalars ℚ).toLinearMap.comp π, e.symm.surjective.comp
    (evalSurj X.abelian T p w), fun a x => ?_, fun a x => ?_⟩
  · change e.symm (π (a • x)) = padicEval p w a • e.symm (π x)
    rw [← map_smul]
    exact congrArg e.symm (GroupScheme.Tate.AwayPlace.tateEval_primeToFiniteAdeleAction
      X.abelian.toGrp T p (Fact.out : p.Prime).ne_zero hAway w a x)
  · change e.symm (π (R a x)) = _ * e.symm (π x)
    apply e.injective
    rw [e.apply_symm_apply, ← he, e.apply_symm_apply]
    exact Tate.AwayPlace.tateEval_homMap T p (ρ a).asHom w x

end Langlands.Shimura.PEL.KottwitzPointCount
