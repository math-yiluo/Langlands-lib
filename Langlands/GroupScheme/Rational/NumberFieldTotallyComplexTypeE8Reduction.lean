import Langlands.GroupScheme.Rational.NumberFieldTypeE8TotallyComplexInputs
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplitting
import Langlands.GroupScheme.Rational.SolvableCocycleDescent
import Langlands.GroupScheme.Rational.QuasiSplitCocycleTorusReductionProof
import Langlands.GroupScheme.Rational.SteinbergAssembly
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.QuasiSplitSplittingReduction
import Langlands.GroupScheme.Reductive.TitsIndexSeparableScalarExtension
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Absolute.GeometricBorelBaseChange
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Reduction of `H¹ = 1` for quasi-split `E_8` over totally complex fields

This module states and proves that `NumberFieldTotallyComplexQuasiSplitTypeE8Statement`
follows from four inputs: the order bound for maximal-torus cocycles in type `E_8`
(`TypeE8MaximalTorusCocycleOrderStatement`), the cyclotomic splitting of torsion torus
cocycles over number fields (`NumberFieldTorusCocycleCyclotomicSplittingStatement`), and the
vanishing on Galois covers of degree `2` or `3`
(`NumberFieldTotallyComplexTypeE8QuadraticCubicStatement`) and of degree `5`
(`NumberFieldTotallyComplexTypeE8QuinticStatement`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- `NumberFieldTotallyComplexQuasiSplitTypeE8Statement` follows from the maximal-torus order
bound in type `E_8`, the cyclotomic splitting of torsion torus cocycles over number fields,
and the vanishing of cocycles of quasi-split simply connected groups of type `E_8` on Galois
covers of degree `2`, `3` and `5` over totally complex number fields. -/
def NumberFieldTotallyComplexQuasiSplitTypeE8ReductionStatement : Prop :=
  TypeE8MaximalTorusCocycleOrderStatement.{u} →
    NumberFieldTorusCocycleCyclotomicSplittingStatement.{u} →
      NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u} →
        NumberFieldTotallyComplexTypeE8QuinticStatement.{u} →
          NumberFieldTotallyComplexQuasiSplitTypeE8Statement.{u}

section TypeE8

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Quasi-splitness persists along an algebraic extension of fields. -/
private theorem isQuasiSplit_baseChange {E : Type u} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (h : IsQuasiSplit G) :
    IsQuasiSplit ((GroupScheme.baseChange (algebraBaseMap K E)).obj G) := by
  obtain ⟨B, i, hi⟩ := h.exists_isGeometricBorelSubgroup
  exact ⟨h.isConnectedReductive.baseChange_of_algebraicExtension, _, _,
    hi.baseChange h.isConnectedReductive _⟩

private instance typeE8BaseChangeAffine (E : Type u) [Field E] [Algebra K E] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K E)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom _)
  infer_instance

private instance typeE8BaseChangeFiniteType (E : Type u) [Field E] [Algebra K E] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap K E)).obj G).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom _)
  infer_instance

/-- The vanishing on Galois covers of degree `2`, `3` and `5` applies to the base change of
the group to every finite intermediate field `F` of the separable closure: the Tits index
data and its `E_8` numbering are carried to `G_F`, and simple connectedness, absolute
almost-simplicity and quasi-splitness persist. -/
theorem typeE8PrimeCyclic_intermediateField
    (h23 : NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u})
    (h5 : NumberFieldTotallyComplexTypeE8QuinticStatement.{u})
    [NumberField K] [NumberField.IsTotallyComplex K]
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8) (hsc : IsSimplyConnected G)
    (habs : IsAbsolutelyAlmostSimple G) (hE8 : ∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b))
    (hqs : IsQuasiSplit G) (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
    (F₁ : Type u) [Field F₁] [Algebra F F₁] [FiniteDimensional F F₁] [IsGalois F F₁]
    (hdeg : Module.finrank F F₁ = 2 ∨ Module.finrank F F₁ = 3 ∨ Module.finrank F F₁ = 5)
    (ζ : Cocycle ((GroupScheme.baseChange (algebraBaseMap K F)).obj G)
      (GaloisCocycle.cover F F₁)) : ζ.IsTrivial := by
  have : NumberField F := NumberField.of_module_finite K F
  have : NumberField.IsTotallyComplex F := NumberField.isTotallyComplex_of_algebra K F
  have : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  have : IsSepClosure F (SeparableClosure K) := ⟨inferInstance, inferInstance⟩
  let : Algebra F (SeparableClosure F) := (separableClosure F (AlgebraicClosure F)).algebra
  let c : SeparableClosure F ≃ₐ[F] SeparableClosure K :=
    IsSepClosure.equiv F (SeparableClosure F) (SeparableClosure K)
  let X := d.separableScalarExtension F c
  let GF := (GroupScheme.baseChange (algebraBaseMap K F)).obj G
  have hscF : IsSimplyConnected GF := (isSimplyConnected_fieldExtension_iff G).mpr hsc
  have habsF : IsAbsolutelyAlmostSimple GF :=
    IsAbsolutelyAlmostSimple.baseChange_of_algebraicExtension habs
  have hE8F : ∀ a b, X.index.cartan a b =
      CartanMatrix.E 8 ((X.vertices.symm.trans e) a) ((X.vertices.symm.trans e) b) := by
    intro a b
    have h := X.cartan_eq (X.vertices.symm a) (X.vertices.symm b)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, hE8]
    rfl
  rcases hdeg with h2 | h3 | h5'
  · exact h23 F GF X.index (X.vertices.symm.trans e) hscF habsF hE8F
      (isQuasiSplit_baseChange hqs) F₁ (Or.inl h2) ζ
  · exact h23 F GF X.index (X.vertices.symm.trans e) hscF habsF hE8F
      (isQuasiSplit_baseChange hqs) F₁ (Or.inr h3) ζ
  · exact h5 F GF X.index (X.vertices.symm.trans e) hscF habsF hE8F
      (isQuasiSplit_baseChange hqs) F₁ h5' ζ

end TypeE8

/-- A prime factor of `φ(N)`, for `N` whose prime factors are `2`, `3` or `5`, is `2`, `3` or
`5`: it divides `N` or `p - 1 ∈ {1, 2, 4}` for a prime factor `p` of `N`. -/
theorem prime_dvd_totient_of_smooth235 {N q : ℕ}
    (hN : ∀ p : ℕ, p.Prime → p ∣ N → p = 2 ∨ p = 3 ∨ p = 5) (hq : q.Prime)
    (h : q ∣ N.totient) : q = 2 ∨ q = 3 ∨ q = 5 := by
  rcases GaloisCocycle.prime_dvd_totient hq h with h1 | ⟨p, hp, hpN, hqp⟩
  · exact hN q hq h1
  · left
    have hq4 : q ∣ 4 := by
      rcases hN p hp hpN with rfl | rfl | rfl
      · exact absurd (Nat.le_of_dvd one_pos hqp) hq.one_lt.not_ge
      · exact hqp.trans (by norm_num)
      · exact hqp
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (n := 2) (by simpa using hq4))

/-- **The reduction.** Every cocycle `ξ` of a quasi-split simply connected group `G` of type
`E_8` over a totally complex number field `K` on a finite Galois cover `Spec L → Spec K` is
trivial, given the four inputs. Steinberg's torus reduction (`quasiSplitCocycleTorusReduction`)
replaces `ξ`, after a finite Galois refinement `Spec M₀ → Spec L` and a twist, by the image of
a cocycle of a closed torus, and that torus lies in a maximal torus `T'`. The torus cocycle
`τ` in `T'` has a trivial `2^a 3^b 5^c`-th power, so it becomes trivial over `K⟮ζ⟯` for a
primitive `N`-th root of unity `ζ` with `N` divisible only by `2`, `3` and `5`. The degree of
`K⟮ζ⟯/K` divides `φ(N)`, whose prime factors are again `2`, `3` and `5`, and its Galois group
is abelian; the descent `isTrivial_of_cyclotomic_of_baseChangePullback_isTrivial` along a tower
of cyclic steps of degree `2`, `3` and `5` then shows that the image of `τ` in `G` is trivial,
hence so is `ξ`. -/
theorem numberFieldTotallyComplexQuasiSplitTypeE8_of_inputs :
    NumberFieldTotallyComplexQuasiSplitTypeE8ReductionStatement.{u} := by
  intro h1 h2 h23 h5 K _ _ _ G _ _ d e hsc habs hE8 hqs L _ _ _ _ ξ
  obtain ⟨R⟩ := quasiSplitCocycleTorusReduction K G hsc.isSemisimple hqs L ξ
  let : Field R.carrier := R.field
  let : Algebra K R.carrier := R.algebra
  have : FiniteDimensional K R.carrier := R.finiteDimensional
  have : IsGalois K R.carrier := R.isGalois
  let T : CommGroupScheme (Spec (CommRingCat.of K)) :=
    { R.torus with comm := R.isTorus.isCommMonObj }
  let i : T.toGrp ⟶ G := R.inclusion
  obtain ⟨T', j, hj, f, hf⟩ :=
    exists_maximalTorus_extension_of_finiteType G i R.isTorus R.isClosedSubgroup
  let τ₀ : Cocycle T.toGrp (GaloisCocycle.cover K R.carrier) := R.torusCocycle
  let τ : Cocycle T'.toGrp (GaloisCocycle.cover K R.carrier) := τ₀.map f
  obtain ⟨a, b, c, habc⟩ := h1 K G d e hsc habs hE8 T' j hj R.carrier τ
  obtain ⟨N, hN, hNp, hsplit⟩ :=
    h2 K T' hj.1 R.carrier τ (2 ^ a * 3 ^ b * 5 ^ c) (by positivity) habc
  have hN235 : ∀ q : ℕ, q.Prime → q ∣ N → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hq hqN
    rcases (Nat.Prime.dvd_mul hq).mp (hNp q hq hqN) with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp (hq.dvd_of_dvd_pow h)))
  have : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) N
  have hτ : (τ.baseChangePullback (algebraBaseMap K K⟮ζ⟯)).IsTrivial :=
    hsplit K⟮ζ⟯ (AdjoinSimple.gen K ζ) (IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ)
  have hτG : (τ.map j).IsTrivial :=
    GaloisCocycle.isTrivial_of_cyclotomic_of_baseChangePullback_isTrivial
      (fun q => q = 2 ∨ q = 3 ∨ q = 5)
      (fun F _ F₁ _ _ _ _ _ hdeg ζ' =>
        typeE8PrimeCyclic_intermediateField h23 h5 d e hsc habs hE8 hqs F F₁ hdeg ζ')
      (fun q hq hqN => prime_dvd_totient_of_smooth235 hN235 hq hqN) hζ
      R.carrier (τ.map j) (Cocycle.isTrivial_baseChangePullback_map τ j _ hτ)
  let : IsClosedImmersion R.inclusion.hom.hom.left := R.isClosedSubgroup
  let : Mono R.inclusion.hom.hom := Over.mono_of_mono_left _
  have hfj : f.hom.hom ≫ j.hom.hom = R.inclusion.hom.hom := congrArg (fun z => z.hom.hom) hf
  have hl : ((ξ.refine R.refinement).twist R.cochain).IsTrivial := by
    refine Cocycle.IsTrivial.congr (fun a b => ?_) hτG
    change (R.torusCocycle.toFun a b ≫ f.hom.hom) ≫ j.hom.hom = _
    rw [Category.assoc, hfj]
    exact Cocycle.lift_toFun _ R.inclusion R.factorization a b
  exact (@Cocycle.isTrivial_refine_iff _ _ _ _ ξ R.refinement R.quasiCompact_refinement
    R.flat_refinement R.surjective_refinement).mp hl.of_twist

end Langlands.GroupScheme
