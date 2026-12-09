import Langlands.Shimura.PEL.HarrisKottwitzIntegralModelAssembly

/-! # Integral Harris representations by base change from `S`-integers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped NumberField

set_option autoImplicit false

namespace Langlands.Shimura

/-- The category of locally Noetherian schemes over `Spec R`. For `R = 𝒪_K ⊗ ℤ_(p)` this is
`PrimeLocalBases K p`. -/
abbrev LocallyNoetherianOver (R : Type) [CommRing R] :=
  ObjectProperty.FullSubcategory
    (fun Y : Over (Spec (CommRingCat.of R)) => IsLocallyNoetherian Y.left)

namespace LocallyNoetherianOver

variable {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')

/-- A locally Noetherian scheme over `Spec R'` regarded over `Spec R` through `Spec φ`. -/
def restrict : LocallyNoetherianOver R' ⥤ LocallyNoetherianOver R :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.map (Spec.map (CommRingCat.ofHom φ)))
    (fun T => T.property)

/-- The base change to `Spec R'` of a scheme locally of finite type over `Spec R`, for `R'`
Noetherian. -/
def baseChange [IsNoetherianRing R'] (X : LocallyNoetherianOver R)
    [LocallyOfFiniteType X.obj.hom] : LocallyNoetherianOver R' :=
  ⟨(Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj X.obj,
    LocallyOfFiniteType.isLocallyNoetherian
      (pullback.snd X.obj.hom (Spec.map (CommRingCat.ofHom φ)))⟩

/-- Points of the base change with values in `T` are points of `X` with values in `T`
regarded over `Spec R`. -/
def baseChangeHomEquiv [IsNoetherianRing R'] (X : LocallyNoetherianOver R)
    [LocallyOfFiniteType X.obj.hom] (T : LocallyNoetherianOver R') :
    (T ⟶ baseChange φ X) ≃ ((restrict φ).obj T ⟶ X) where
  toFun u := ObjectProperty.homMk
    (((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom φ))).homEquiv T.obj X.obj).symm u.hom)
  invFun v := ObjectProperty.homMk
    (((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom φ))).homEquiv T.obj X.obj) v.hom)
  left_inv u := ObjectProperty.hom_ext _
    (((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom φ))).homEquiv T.obj X.obj).apply_symm_apply
      u.hom)
  right_inv v := ObjectProperty.hom_ext _
    (((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom φ))).homEquiv T.obj X.obj).symm_apply_apply
      v.hom)

/-- The functor of points of the base change is the functor of points of `X` restricted along
`restrict φ`. -/
def baseChangeYonedaIso [IsNoetherianRing R'] (X : LocallyNoetherianOver R)
    [LocallyOfFiniteType X.obj.hom] :
    uliftYoneda.{1}.obj (baseChange φ X) ≅ (restrict φ).op ⋙ uliftYoneda.{1}.obj X :=
  NatIso.ofComponents
    (fun T => Equiv.toIso
      (Equiv.ulift.trans ((baseChangeHomEquiv φ X T.unop).trans Equiv.ulift.symm)))
    (by
      intro T T' f
      ext ⟨x⟩
      apply ULift.ext
      exact ObjectProperty.hom_ext _
        ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom φ))).homEquiv_naturality_left_symm
          f.unop.hom x.hom))

end LocallyNoetherianOver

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
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {τ₀ : L →+* ℂ} [Algebra L K]
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}

/-- **Representations by base change.** Let `X` be locally Noetherian and locally of finite
type over the `S`-integers of `K` and represent a functor `F` on locally Noetherian schemes over
the `S`-integers. If, for a prime `p` not below `S`, the restriction of `F` to schemes over
`𝒪_K ⊗ ℤ_(p)` is the integral Harris moduli functor at the tame level `U`, then the base change
of `X` to `𝒪_K ⊗ ℤ_(p)` represents the integral Harris moduli functor at `U`. -/
def IntegralRepresentation.ofBaseChange {p : ℕ} [Fact p.Prime]
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}} {U : TameLevel D p}
    {S : Finset (Global.FinitePlace K)} (hp : p ∉ primesBelow K S)
    (X : LocallyNoetherianOver ((S : Set (Global.FinitePlace K)).integer K))
    [LocallyOfFiniteType X.obj.hom]
    {F : (LocallyNoetherianOver ((S : Set (Global.FinitePlace K)).integer K))ᵒᵖ ⥤ Type 1}
    (eX : uliftYoneda.{1}.obj X ≅ F)
    (α : (LocallyNoetherianOver.restrict (integerToPrimeLocal K S p hp)).op ⋙ F ≅
      integralLevelFunctor Dat P hAway compatibility U) :
    IntegralRepresentation Dat P hAway compatibility U where
  scheme := LocallyNoetherianOver.baseChange (integerToPrimeLocal K S p hp) X
  represents := LocallyNoetherianOver.baseChangeYonedaIso _ X ≪≫
    Functor.isoWhiskerLeft _ eX ≪≫ α

variable (D C P h) in
/-- **A moduli problem over `S`-integers that is uniform in `p`.** For every small rational
level `U₀` there are a finite set `S` of finite places of `K`, a scheme `X` locally of finite
type and quasi-compact over the `S`-integers of `K`, and a functor `F` on locally Noetherian
schemes over the `S`-integers represented by `X`, with the following property. Let `p` be a
prime not below `S`, and let a prime-local datum, a hyperspecial level `Kp` of it and a subgroup
`Kaway` of the prime-to-`p` points satisfy the two hypotheses of
`IntegralModelAlmostAllPrimesStatement` (the splitting of `U₀` as `Kp × Kaway`, and the order
of the datum being the localization at `p` of the global Harris order). Then the restriction of
`F` to locally Noetherian schemes over `𝒪_K ⊗ ℤ_(p)` is isomorphic to the integral Harris moduli
functor at some sufficiently small tame level. -/
def IntegralUniformModuliStatement (compatibility : RelativeFiniteWeilTransitionStatement.{0}) :
    Prop :=
  letI := D.finite
  letI : Module.Finite ℚ A := Module.Finite.trans K A
  ∀ U₀ : SmallCMLevel D, ∃ (S : Finset (Global.FinitePlace K))
    (X : LocallyNoetherianOver ((S : Set (Global.FinitePlace K)).integer K))
    (F : (LocallyNoetherianOver ((S : Set (Global.FinitePlace K)).integer K))ᵒᵖ ⥤ Type 1),
    LocallyOfFiniteType X.obj.hom ∧ QuasiCompact X.obj.hom ∧
      Nonempty (uliftYoneda.{1}.obj X ≅ F) ∧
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
        ∃ U : TameLevel D p, TameLevelSufficientlySmall D p U ∧
          Nonempty ((LocallyNoetherianOver.restrict (integerToPrimeLocal K S p hp)).op ⋙ F ≅
            integralLevelFunctor Dat P hAway compatibility U)

variable (D C P h) in
/-- A moduli problem over `S`-integers that is uniform in `p` gives a model over `S`-integers:
the representing scheme `X` itself, whose base changes represent the integral Harris moduli
functors by `IntegralRepresentation.ofBaseChange`. -/
theorem integralGlobalModel_of_uniformModuli
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (hUniform : IntegralUniformModuliStatement D C P h compatibility) :
    IntegralGlobalModelStatement D C P h compatibility := by
  intro U₀
  obtain ⟨S, X, F, hX, hQ, ⟨eX⟩, hcmp⟩ := hUniform U₀
  refine ⟨S, X.obj, hX, hQ, ?_⟩
  intro p _ hp hAway Dat Kp Kaway hsplit hOrder
  obtain ⟨U, hUs, ⟨α⟩⟩ := hcmp p hp hAway Dat Kp Kaway hsplit hOrder
  exact ⟨U, hUs, IntegralRepresentation.ofBaseChange hp X eX α, ⟨Iso.refl _⟩⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
