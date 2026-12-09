import Langlands.Shimura.PEL.HarrisKottwitzIntegralModelStatements
import Langlands.Shimura.PEL.HarrisKottwitzIntegralLevelPropagation
import Langlands.Shimura.PEL.HarrisKottwitzIntegralLevelMapFiniteEtaleProof
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalSpreading
import Langlands.Shimura.PEL.HarrisKottwitzIntegralGenericSmooth

/-! # Integral Harris moduli schemes at almost all primes from a model over `S`-integers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain
open scoped NumberField

set_option autoImplicit false

namespace Langlands.Shimura

/-- A property of morphisms respecting isomorphisms holds for the structure morphism of an
object over `T` if and only if it holds for that of an isomorphic object. -/
theorem overIso_hom_iff (P : MorphismProperty Scheme.{0}) [P.RespectsIso] {T : Scheme.{0}}
    {Z Z' : Over T} (e : Z ≅ Z') : P Z.hom ↔ P Z'.hom := by
  rw [← Over.w e.hom]
  exact MorphismProperty.cancel_left_of_respectsIso P e.hom.left Z'.hom

/-- Base change of the structure morphism `X ⟶ T`, viewed as a morphism to the terminal
object `𝟙 T` of `Over T`, followed by the projection `pullback (𝟙 T) g ⟶ T'`, is the second
projection of `pullback X.hom g`. -/
theorem overPullback_map_toBase_comp_snd {T T' : Scheme.{0}} (g : T' ⟶ T) (X : Over T) :
    ((Over.pullback g).map (Over.homMk X.hom : X ⟶ Over.mk (𝟙 T))).left ≫
      pullback.snd (𝟙 T) g = pullback.snd X.hom g := by
  simp

/-- A property of morphisms respecting isomorphisms holds for the base change along `g` of the
morphism `X ⟶ 𝟙 T` in `Over T` if and only if it holds for the second projection of
`pullback X.hom g`. -/
theorem overPullback_map_toBase_iff (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    {T T' : Scheme.{0}} (g : T' ⟶ T) (X : Over T) :
    P ((Over.pullback g).map (Over.homMk X.hom : X ⟶ Over.mk (𝟙 T))).left ↔
      P (pullback.snd X.hom g) := by
  rw [← overPullback_map_toBase_comp_snd g X]
  exact (MorphismProperty.cancel_right_of_respectsIso P _ _).symm

/-- A property of morphisms respecting isomorphisms holds for the second projection of the
pullback along a composite `a ≫ b` if and only if it holds for the second projection of the
pullback along `a` of the second projection of the pullback along `b`. -/
theorem pullback_snd_comp_iff (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    {T T' T'' : Scheme.{0}} (a : T'' ⟶ T') (b : T' ⟶ T) (X : Over T) :
    P (pullback.snd X.hom (a ≫ b)) ↔ P (pullback.snd (pullback.snd X.hom b) a) :=
  overIso_hom_iff P ((Over.pullbackComp a b).app X)

end Langlands.Shimura

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.Global Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.PrimeLocalIntegers
open Langlands.Shimura.CompactOpenLevel (inverseOpposite)
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel (SmallCMLevel)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {τ₀ : L →+* ℂ} [Algebra L K]
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (P : Prerequisites.{0}) (h : Global.RationalProfiniteIntegerAdeleComparison)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- **A model over `S`-integers.** For every small rational level `U₀` there are a finite set
`S` of finite places of `K` and a scheme `X` locally of finite type and quasi-compact over the
`S`-integers of `K` with the following property. Let `p` be a rational prime not below `S`,
and let a prime-local datum, a hyperspecial level `Kp` of it and a subgroup `Kaway` of the
prime-to-`p` points be given such that `U₀` is `Kp × Kaway` (the splitting condition of
`IntegralModelAlmostAllPrimesStatement`) and the order of the datum is the localization at `p`
of the global Harris order. Then the base change of `X` to `𝒪_K ⊗ ℤ_(p)` is the scheme of a
representation of the integral Harris moduli functor at some sufficiently small tame level. -/
def IntegralGlobalModelStatement : Prop :=
  letI := D.finite
  letI : Module.Finite ℚ A := Module.Finite.trans K A
  ∀ U₀ : SmallCMLevel D, ∃ (S : Finset (Global.FinitePlace K))
    (X : Over (Spec (CommRingCat.of ((S : Set (Global.FinitePlace K)).integer K)))),
    LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧
      ∀ (p : ℕ) [Fact p.Prime] (hp : p ∉ primesBelow K S)
        (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
        (Dat : HarrisKottwitzPrimeLocalDatum D C p) (Kp : PrimeLocalHyperspecialLevel D C p Dat)
        (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p)),
        (inverseOpposite U₀.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p
              (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (Kp.level.subgroup.comap (D.rationalInvolution.dividingLocalMap p
            ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway →
        Dat.order.toSubmodule = Submodule.span (PrimeLocalIntegers p)
          (D.harrisHodgePELIntegralOrder C : Set A) →
        ∃ (U : TameLevel D p) (_ : TameLevelSufficientlySmall D p U)
          (R : IntegralRepresentation Dat P hAway compatibility U),
          Nonempty (R.scheme.obj ≅ (Over.pullback (Spec.map (CommRingCat.ofHom
            (integerToPrimeLocal K S p hp)))).obj X)

/-- **Proper generic fibres in the division case.** If the algebra is a division algebra, then
for every prime `p` and every prime-local datum admitting a hyperspecial level, the generic
fibre of every representing scheme of the integral Harris moduli functor at a sufficiently
small tame level is proper over `K`. -/
def IntegralGenericProperStatement : Prop :=
  letI := D.finite
  letI : Module.Finite ℚ A := Module.Finite.trans K A
  D.IsDivision → ∀ (p : ℕ) [Fact p.Prime]
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (Dat : HarrisKottwitzPrimeLocalDatum D C p),
    Nonempty (PrimeLocalHyperspecialLevel D C p Dat) →
    ∀ U : TameLevel D p, TameLevelSufficientlySmall D p U →
      ∀ R : IntegralRepresentation Dat P hAway compatibility U,
        IsProper (pullback.snd R.structureMap (primeLocalGenericMap K p))

omit [IsTotallyComplex K] in
/-- For `p` not below `S`, the morphism `Spec K ⟶ Spec` of the `S`-integers factors as
`Spec K ⟶ Spec (𝒪_K ⊗ ℤ_(p)) ⟶ Spec` of the `S`-integers. -/
theorem primeLocalGenericMap_comp_integerToPrimeLocal (S : Finset (Global.FinitePlace K))
    (p : ℕ) [Fact p.Prime] (hp : p ∉ primesBelow K S) :
    primeLocalGenericMap K p ≫ Spec.map (CommRingCat.ofHom (integerToPrimeLocal K S p hp)) =
      Spec.map (CommRingCat.ofHom
        ((S : Set (Global.FinitePlace K)).integer K).toSubring.subtype) := by
  simp only [primeLocalGenericMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  exact primeLocalRingOfIntegersToField_integerToPrimeLocal hp x

variable {D C P h compatibility}

/-- A property of morphisms respecting isomorphisms and stable under base change holds for
the generic fibre of the model as soon as it holds for the generic fibre of one of the
representing schemes it gives. -/
theorem generic_of_representation (Q : MorphismProperty Scheme.{0})
    [Q.IsStableUnderBaseChange]
    {S : Finset (Global.FinitePlace K)}
    (X : Over (Spec (CommRingCat.of ((S : Set (Global.FinitePlace K)).integer K)))) {p : ℕ}
    [Fact p.Prime] (hp : p ∉ primesBelow K S) {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p} {U : TameLevel D p}
    (R : IntegralRepresentation Dat P hAway compatibility U)
    (e : R.scheme.obj ≅ (Over.pullback (Spec.map (CommRingCat.ofHom
      (integerToPrimeLocal K S p hp)))).obj X)
    (hR : Q (pullback.snd R.structureMap (primeLocalGenericMap K p))) :
    Q ((Over.pullback (Spec.map (CommRingCat.ofHom
      ((S : Set (Global.FinitePlace K)).integer K).toSubring.subtype))).map
        (Over.homMk X.hom : X ⟶ Over.mk (𝟙 _))).left := by
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := Q)
  rw [overPullback_map_toBase_iff Q, ← primeLocalGenericMap_comp_integerToPrimeLocal S p hp,
    pullback_snd_comp_iff Q]
  exact (overIso_hom_iff Q ((Over.pullback (primeLocalGenericMap K p)).mapIso e)).1 hR

/-- A property of morphisms respecting isomorphisms holds for the structure morphism of a
representing scheme given by the model as soon as it holds for the base change of the model
to `𝒪_K ⊗ ℤ_(p)`. -/
theorem representation_of_model (Q : MorphismProperty Scheme.{0})
    [Q.IsStableUnderBaseChange]
    {S : Finset (Global.FinitePlace K)}
    (X : Over (Spec (CommRingCat.of ((S : Set (Global.FinitePlace K)).integer K)))) {p : ℕ}
    [Fact p.Prime] (hp : p ∉ primesBelow K S) {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p} {U : TameLevel D p}
    (R : IntegralRepresentation Dat P hAway compatibility U)
    (e : R.scheme.obj ≅ (Over.pullback (Spec.map (CommRingCat.ofHom
      (integerToPrimeLocal K S p hp)))).obj X)
    (hX : Q ((Over.pullback (Spec.map (CommRingCat.ofHom (integerToPrimeLocal K S p hp)))).map
        (Over.homMk X.hom : X ⟶ Over.mk (𝟙 _))).left) :
    Q R.structureMap := by
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := Q)
  rw [overPullback_map_toBase_iff Q] at hX
  exact (overIso_hom_iff Q e).2 hX

variable (D C P h compatibility)

/-- **Integral models at almost all primes from a model over `S`-integers.** Existence and
finiteness of the integral representing schemes at every prime, a model over `S`-integers
(`IntegralGlobalModelStatement`) and, in the division case, proper generic fibres
(`IntegralGenericProperStatement`) give `IntegralModelAlmostAllPrimesStatement`. -/
theorem integralModelAlmostAllPrimes_of_globalModel
    (hExist : ∀ (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
      (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p),
      IntegralRepresentabilityExistenceStatement Dat P hAway compatibility)
    (hModel : IntegralGlobalModelStatement D C P h compatibility)
    (hProper : IntegralGenericProperStatement D C P h compatibility) :
    IntegralModelAlmostAllPrimesStatement D C P h compatibility := by
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  have : IsCMField K := IsCMField.ofCMExtension E K
  intro U₀
  obtain ⟨S, X, hft, hqc, hX⟩ := hModel U₀
  let B := Spec (CommRingCat.of ((S : Set (Global.FinitePlace K)).integer K))
  let Y : Over B := Over.mk (𝟙 B)
  let f : X ⟶ Y := Over.homMk X.hom
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 B))
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (𝟙 B))
  by_cases hdata : ∃ (p : ℕ) (_ : Fact p.Prime) (hp : p ∉ primesBelow K S)
      (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
      (Dat : HarrisKottwitzPrimeLocalDatum D C p) (Kp : PrimeLocalHyperspecialLevel D C p Dat)
      (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p)),
      (inverseOpposite U₀.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p
            (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (Kp.level.subgroup.comap (D.rationalInvolution.dividingLocalMap p
          ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway ∧
      Dat.order.toSubmodule = Submodule.span (PrimeLocalIntegers p)
        (D.harrisHodgePELIntegralOrder C : Set A)
  swap
  · refine ⟨primesBelow K S, fun p _ hp hAway Dat Kp Kaway hsplit hOrder => ?_⟩
    exact (hdata ⟨p, inferInstance, hp, hAway, Dat, Kp, Kaway, hsplit, hOrder⟩).elim
  obtain ⟨p₀, _, hp₀, hAway₀, Dat₀, Kp₀, Kaway₀, hsplit₀, hOrder₀⟩ := hdata
  obtain ⟨U', hU', R₀, ⟨e₀⟩⟩ := hX p₀ hp₀ hAway₀ Dat₀ Kp₀ Kaway₀ hsplit₀ hOrder₀
  have : LocallyOfFiniteType R₀.structureMap :=
    ((hExist p₀ Dat₀ hAway₀ U' hU').2 R₀).2.1
  have hgen : Smooth ((Over.pullback (Spec.map (CommRingCat.ofHom
      ((S : Set (Global.FinitePlace K)).integer K).toSubring.subtype))).map f).left :=
    generic_of_representation (@Smooth) X hp₀ R₀ e₀
      (IntegralRepresentation.smooth_genericFibre P hAway₀ compatibility Kp₀ R₀)
  obtain ⟨N, hN, hsmooth⟩ := exists_primesBelow_smooth S X Y f hgen
  have hproperN : ∃ N' : Finset ℕ, ∃ hN' : primesBelow K S ⊆ N', D.IsDivision →
      ∀ (p : ℕ) [Fact p.Prime] (hp : p ∉ N'),
        IsProper ((Over.pullback (Spec.map (CommRingCat.ofHom
          (integerToPrimeLocal K S p fun hq => hp (hN' hq))))).map f).left := by
    by_cases hD : D.IsDivision
    · have hgenP : IsProper ((Over.pullback (Spec.map (CommRingCat.ofHom
          ((S : Set (Global.FinitePlace K)).integer K).toSubring.subtype))).map f).left :=
        generic_of_representation (@IsProper) X hp₀ R₀ e₀
          (hProper hD p₀ hAway₀ Dat₀ ⟨Kp₀⟩ U' hU' R₀)
      obtain ⟨N', hN', hproper⟩ := exists_primesBelow_isProper S X Y f hgenP
      exact ⟨N', hN', fun _ => hproper⟩
    · exact ⟨primesBelow K S, subset_refl _, fun hD' => absurd hD' hD⟩
  obtain ⟨N', hN', hproper⟩ := hproperN
  refine ⟨N ∪ N', fun p _ hp hAway Dat Kp Kaway hsplit hOrder => ?_⟩
  have hpN : p ∉ N := fun hq => hp (Finset.mem_union_left _ hq)
  have hpN' : p ∉ N' := fun hq => hp (Finset.mem_union_right _ hq)
  have hpS : p ∉ primesBelow K S := fun hq => hpN (hN hq)
  obtain ⟨U₁, h₁, R₁, ⟨e⟩⟩ := hX p hpS hAway Dat Kp Kaway hsplit hOrder
  have hR₁ : Smooth R₁.structureMap :=
    representation_of_model (@Smooth) X hpS R₁ e (hsmooth p hpN)
  exact ⟨integralRepresentability_of_smooth_at_level (hExist p Dat hAway) h₁ R₁ hR₁,
    integralLevelMapFiniteEtale Dat P hAway compatibility,
    integralDivisionProper_of_isProper_at_level (hExist p Dat hAway) h₁ R₁ fun hD =>
      representation_of_model (@IsProper) X hpS R₁ e (hproper hD p hpN')⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
