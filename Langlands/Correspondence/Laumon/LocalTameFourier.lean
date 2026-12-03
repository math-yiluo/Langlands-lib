import Langlands.Correspondence.Laumon.GmUnitMaps
import Langlands.Correspondence.Laumon.IsolatedNearbyCycles
import Langlands.Correspondence.Laumon.TameFourier
import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.ArithmeticKummerLisse
import Langlands.Correspondence.Laumon.CondensedLisseVanishing
import Langlands.Correspondence.Laumon.FieldMonodromy
import Langlands.Correspondence.Laumon.TameCoverFibres
import Langlands.Correspondence.Laumon.UnramifiedLines
import WeilConjectures.TateTwist.ProEtale

/-!
# Laumon's tame local Fourier transforms

The infinity chart in Laumon (2.5.3) gives an arithmetic generic direct-image identity
and a nearby-stalk vanishing for the zero-extended Kummer and Fourier kernel.
Laumon's Proposition (2.5.3.1) gives the local Fourier transforms of the trivial and Kummer
characters, and (2.5.3) the rank, tameness and vanishing for tame lisse inputs.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Chart

local notation "Line" => AffineSpace PUnit

variable (k : Type u) [Field k]

local notation "S" => endTrait k FourierEnd.dualInfinity
local notation "η" => puncturedEnd k FourierEnd.dualInfinity
local notation "jη" => puncturedEndToTrait k FourierEnd.dualInfinity

/-- The source and target affine charts, both with underlying scheme `𝔸¹ × S'`.
Their respective coordinates are `t` and `y`. -/
abbrev tameInfinityChart : Scheme.{u} := Line S

/-- The projection of the affine chart to the arithmetic target trait. -/
abbrev tameInfinityProjection : tameInfinityChart k ⟶ S := Line S ↘ S

/-- The arithmetic generic fibre of either chart. -/
abbrev tameInfinityGenericChart : Scheme.{u} := Line η

private def scaleAffineLine {Y : Scheme.{u}} (a : Γ(Y, ⊤)) : Line Y ⟶ Line Y :=
  AffineSpace.homOfVector (Line Y ↘ Y) fun i =>
    AffineSpace.coord Y i * (Line Y ↘ Y).appTop a

private def targetUniformizerSection : Γ(S, ⊤) :=
  (Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity)

/-- The morphism on the affine chart of the blow-up, `(t,t') ↦ (tt',t')`. -/
def tameInfinityBlowUpMap : tameInfinityChart k ⟶ tameInfinityChart k :=
  scaleAffineLine (targetUniformizerSection k)

/-- The restriction of the blow-up morphism to the arithmetic generic fibre. -/
def tameInfinityBlowUpGenericMap : tameInfinityGenericChart k ⟶ tameInfinityGenericChart k :=
  scaleAffineLine ((jη).appTop (targetUniformizerSection k))

/-- The chart over `η'` is the pullback of the chart over `S'`. -/
theorem tameInfinityGenericChart_isPullback :
    IsPullback (AffineSpace.map PUnit jη) (Line η ↘ η) (tameInfinityProjection k) jη :=
  AffineSpace.isPullback_map jη

/-- The generic blow-up map is obtained by base change. -/
theorem tameInfinityBlowUpGenericMap_comp :
    tameInfinityBlowUpGenericMap k ≫ AffineSpace.map PUnit jη =
      AffineSpace.map PUnit jη ≫ tameInfinityBlowUpMap k := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, tameInfinityBlowUpGenericMap,
      scaleAffineLine, AffineSpace.homOfVector_over, Category.assoc, tameInfinityBlowUpMap,
      scaleAffineLine, AffineSpace.homOfVector_over, AffineSpace.map_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      tameInfinityBlowUpGenericMap, scaleAffineLine, AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, tameInfinityBlowUpMap, scaleAffineLine,
      AffineSpace.homOfVector_appTop_coord, map_mul, AffineSpace.map_appTop_coord]
    have h := congrArg (fun f : Line η ⟶ S =>
      AffineSpace.coord η i * f.appTop (targetUniformizerSection k))
      (AffineSpace.map_over (n := PUnit) jη).symm
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h

private def productCoordinate : Γ(tameInfinityChart k, ⊤) :=
  AffineSpace.coord S PUnit.unit * (tameInfinityProjection k).appTop (targetUniformizerSection k)

/-- The open `tt' ≠ 0` of the source chart. -/
def tameInfinityKernelOpen : (tameInfinityChart k).Opens :=
  (tameInfinityChart k).basicOpen (productCoordinate k)

private theorem productCoordinate_isUnit :
    IsUnit ((tameInfinityKernelOpen k).ι.appTop (productCoordinate k)) := by
  apply Scheme.isUnit_of_basicOpen_eq_top
  rw [← Scheme.preimage_basicOpen_top]
  exact (tameInfinityKernelOpen k).ι_preimage_self

private def sourceCoordinateOnOpen : Γ(tameInfinityKernelOpen k, ⊤) :=
  (tameInfinityKernelOpen k).ι.appTop (AffineSpace.coord S PUnit.unit)

private theorem sourceCoordinateOnOpen_isUnit :
    IsUnit (sourceCoordinateOnOpen k) := by
  have h := productCoordinate_isUnit k
  rw [productCoordinate, map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private abbrev kernelOpenToBase : (tameInfinityKernelOpen k).toScheme ⟶ Spec (.of k) :=
  (tameInfinityKernelOpen k).ι ≫ tameInfinityProjection k ≫
    Spec.map (CommRingCat.ofHom (endConstantHom k))

private def kernelOpenToGm : (tameInfinityKernelOpen k).toScheme ⟶ gmOpen k :=
  gmUnitHom k (kernelOpenToBase k) (sourceCoordinateOnOpen k) (sourceCoordinateOnOpen_isUnit k)

/-- The point `(t,s') = (0,s')` on the strict source chart, or `(y,s') = (0,s')` on the
strict target chart with the coordinate renamed. -/
def tameInfinityStrictPoint : Spec (.of (strictResidueRing k)) ⟶
    strictChartSpecial (endStrictRingHom k) (tameInfinityProjection k) :=
  rationalStrictChartPoint
    (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (endResidue k))) fun _ => 0)
    (AffineSpace.homOfVector_over _ _)

local notation "pS" => tameInfinityProjection k
local notation "ι" => endStrictRingHom k

set_option maxHeartbeats 600000 in
/-- The strict nearby-cycles model, with the input on the arithmetic generic fibre.
In `i^* Rj_* ε^*`, the map `ε` goes from the geometric generic fibre to the
arithmetic generic chart. -/
def tameInfinityGenericNearbyModel :
    NearbyCyclesModel (tameInfinityGenericChart k) (strictChartSpecial ι pS) where
  total := (traitNearbyModel ι pS).total
  generic := (traitNearbyModel ι pS).generic
  i := (traitNearbyModel ι pS).i
  j := (traitNearbyModel ι pS).j
  ε := (tameInfinityGenericChart_isPullback k).lift
    ((traitNearbyModel ι pS).ε ≫ strictChartProjection ι pS)
    (pullback.snd (strictChartGenericPoint ι pS)
        (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))) (by
    change (pullback.fst (strictChartGenericPoint ι pS) _ ≫
        pullback.fst (strictChartStructure ι pS) (strictTraitGenericPoint k) ≫
        strictChartProjection ι pS) ≫ pS = _
    simp only [strictChartProjection, Category.assoc]
    rw [pullback.condition (f := pS) (g := Spec.map (CommRingCat.ofHom ι)),
      pullback.condition_assoc (f := strictChartStructure ι pS) (g := strictTraitGenericPoint k),
      pullback.condition_assoc (f := strictChartGenericPoint ι pS)
        (g := Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k)
          (endGenericClosure k))))]
    simp only [strictTraitGenericPoint, puncturedEndToTrait, ← Spec.map_comp]
    let e := CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))
    let g := CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))
    let h := CommRingCat.ofHom (endRing k).subtype
    have hg : Spec.map (CommRingCat.ofHom ι ≫ CommRingCat.ofHom (endStrictRing k).subtype ≫ e) =
        Spec.map g ≫ Spec.map h := by
      rw [← Spec.map_comp]
      rfl
    let q := pullback.snd (strictChartGenericPoint ι pS) (Spec.map e)
    exact (congrArg (q ≫ ·) hg).trans (Category.assoc q (Spec.map g) (Spec.map h)).symm)

end Chart

section Kernels

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
  (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "η" => puncturedEnd k FourierEnd.dualInfinity

/-- The kernel `Kχ(t) ⊗ Lψ(1/(tt'))` extended by zero from the open `tt' ≠ 0`. -/
def tameInfinityKernel :=
  letI : (tameInfinityKernelOpen k).toScheme.Over (Spec (.of k)) := ⟨kernelOpenToBase k⟩
  let artinSchreier := condensedArtinSchreierSheafOf Λ k (tameInfinityKernelOpen k).toScheme
    (condensedFourierCharacter k ℓ ψ) (↑((productCoordinate_isUnit k).unit⁻¹))
  D(((tameInfinityKernelOpen k).ι)_!open⟦Λ⟧).obj
    ((tensorRight ((DerivedCategory.singleFunctor _ 0).obj artinSchreier)).obj
      (L((kernelOpenToGm k)^*⟦Λ⟧).obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ))))

/-- The actual generic direct image `Rh_{η',*}(K|_{η'})` of the zero-extended kernel. -/
def tameInfinityGenericDirectImage :=
  R((tameInfinityBlowUpGenericMap k)_*⟦Λ⟧).obj
    (L((AffineSpace.map PUnit (puncturedEndToTrait k .dualInfinity))^*⟦Λ⟧).obj
      (tameInfinityKernel k ℓ n hζ₀ χ ψ))

/-- The zero extension `j_{y,!}(Kχ(y) ⊗ Lψ(1/y))` on the arithmetic `y`-line. -/
def tameInfinityLineFactor :=
  let hy : IsUnit (puncturedCoordinate k) := gmCoordinate_isUnit k
  let artinSchreier := condensedArtinSchreierSheafOf Λ k (fourierPuncturedLine k).left
    (condensedFourierCharacter k ℓ ψ) (↑(hy.unit⁻¹))
  D((puncturedLineInclusion k)_!open⟦Λ⟧).obj
    ((tensorRight ((DerivedCategory.singleFunctor _ 0).obj artinSchreier)).obj
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)))

/-- The two factors of the generic formula, pulled back along `pr_y` and `pr_{η'}`. -/
def tameInfinityGenericProduct :=
  let prY := AffineSpace.map PUnit
    (Spec.map (CommRingCat.ofHom ((endRing k).subtype.comp (endConstantHom k))))
  let prEta := tameInfinityGenericChart k ↘ η
  (tensorRight
    (L((prEta ≫ puncturedEndToGm k .dualInfinity)^*⟦Λ⟧).obj
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)))).obj
    (L((prY)^*⟦Λ⟧).obj (tameInfinityLineFactor k ℓ n hζ₀ χ ψ))

end Kernels

/-- The arithmetic generic direct image for Laumon (2.5.3.1), pp. 165–166. -/
def TameFourierGenericDirectImageStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)),
    χ ≠ 1 → ψ ≠ 1 →
    Nonempty (tameInfinityGenericDirectImage k ℓ n hζ₀ χ ψ ≅
      tameInfinityGenericProduct k ℓ n hζ₀ χ ψ)

/-- Nearby-stalk vanishing for the generic direct image at `(y,s') = (0,s')`,
and for the original kernel at the source infinity pair. See Laumon (2.5.3.1)–(2.5.3.2),
pp. 165–167, and SGA 4½, *Th. finitude*, Corollary 2.16. -/
def TameFourierInfinityNearbyVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)),
    χ ≠ 1 → ψ ≠ 1 →
    let Λ := Profinite.padicAlgClRingObj ℓ
    IsZero (L((tameInfinityStrictPoint k)^*⟦Λ⟧).obj
        (((tameInfinityGenericNearbyModel k).nearbyCycles Λ).obj
          (tameInfinityGenericDirectImage k ℓ n hζ₀ χ ψ))) ∧
      IsZero (arithmeticNearbyStalk Λ (ι := endStrictRingHom k) (f := tameInfinityProjection k)
        (tameInfinityKernel k ℓ n hζ₀ χ ψ) (tameInfinityStrictPoint k))

section TameInputs

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- The map `η_e → 𝔾_m` of a punctured end trait that sends the coordinate of `𝔾_m` to the
uniformizer `t` of the end. -/
def endUniformizerToGm (e : FourierEnd) : puncturedEnd k e ⟶ gmOpen k :=
  gmSpecHom ((endRing k).subtype.comp (endConstantHom k))
    (Units.mk0 _ (endUniformizer_coe_ne_zero k e))

/-- A lisse sheaf on a punctured end trait is tame when the wild inertia of the end field acts
trivially on its geometric stalk. -/
def IsTameEndLisse {e : FourierEnd} (V : ProEtale.LisseSheaf ℓ (puncturedEnd k e)) : Prop :=
  ∀ σ ∈ endWildInertia k, ∀ v,
    fieldMonodromy ℓ (endField k) (endGenericClosure k) V σ v = v

/-- The degree-zero cohomology of the geometric generic stalk of a complex `C` on a punctured end
trait. It is computed as the degree-zero stalk at the closed point of the nearby cycles of
`j_! C` for the identity chart of the end trait. -/
abbrev endGenericStalk (e : FourierEnd) (C : DΛ[puncturedEnd k e]) :=
  nearbyStalkCohomology Λ (ι := endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
    (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C)
    (rationalStrictChartPoint (f := 𝟙 (Spec (.of (endRing k)))) (endClosedPoint k)
      (Category.comp_id _)) 0

/-- The action of the arithmetic Galois group of the end field on `endGenericStalk`, induced by
the canonical action on nearby cycles. -/
abbrev endGenericStalkAction (e : FourierEnd) (C : DΛ[puncturedEnd k e])
    (σ : Gal(endGenericClosure k/endField k)) :
    endGenericStalk k ℓ e C ⟶ endGenericStalk k ℓ e C :=
  (DerivedCategory.homologyFunctor _ 0).map
    (rationalNearbyStalkAction Λ (f := 𝟙 (Spec (.of (endRing k))))
      (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) (endClosedPoint k) (Category.comp_id _) σ)

variable [Fintype k] (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

/-- The Kummer line `K_χ` on `𝔾_m`, as a lisse sheaf. -/
def kummerLisseSheaf (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) : ProEtale.LisseSheaf ℓ (gmOpen k) :=
  ⟨(ProEtale.adicSheafEquivCondensedMod ℓ (gmOpen k)).inverse.obj (kummerLine k ℓ n hζ₀ χ),
    ProEtale.isAdicLisseSheaf_inverse_obj_of_isLocallyFree (isLocallyFree_kummerLine k ℓ n hζ₀ χ)⟩

/-- The tame character `K_χ(t)` on the punctured end trait `η_e` with uniformizer `t`. -/
def endKummerSheaf (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    ProEtale.LisseSheaf ℓ (puncturedEnd k e) :=
  (kummerLisseSheaf k ℓ n hζ₀ χ).upperStar ℓ (endUniformizerToGm k e)

/-- The complex `K_χ(t') ⊗ G(χ', ψ)` on the punctured end trait `η'_e`, where `G(χ', ψ)` is the
Gauss line of `χ'`, pulled back from `Spec k`. -/
def endKummerGaussComplex [Fact (ringChar k ≠ ℓ)] (e : FourierEnd)
    (χ χ' : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    DΛ[puncturedEnd k e] :=
  (tensorRight (L((puncturedEndToBase k e)^*⟦Λ⟧).obj (gaussLine k ℓ n hζ₀ χ' ψ))).obj
    (lisseComplex ℓ (puncturedEnd k e) (endKummerSheaf k ℓ n hζ₀ e χ)).obj

end TameInputs

/-- Two modules with families of endomorphisms indexed by `G` are isomorphic by an isomorphism
that intertwines the two families. -/
def IsEquivariantlyIsomorphic {R : Type*} [Ring R] {G : Type*} {M N : ModuleCat.{u + 1} R}
    (ρ : G → (M ⟶ M)) (ρ' : G → (N ⟶ N)) : Prop :=
  ∃ e : M ≅ N, ∀ g, ρ g ≫ e.hom = e.hom ≫ ρ' g

/-- The local Fourier transforms of the trivial character and of a nontrivial Kummer character,
Laumon (2.5.3.1), p. 165. -/
def LocalFourierTameCharacterStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ S : LocalFourierSystem k,
    (IsEquivariantlyIsomorphic
        (localFourierZeroInfinityAction ℓ ψ S (ProEtale.LisseSheaf.unit ℓ))
        (endGenericStalkAction k ℓ .dualInfinity
          (lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj) ∧
      IsEquivariantlyIsomorphic
        (localFourierInfinityZeroAction ℓ ψ S (ProEtale.LisseSheaf.unit ℓ))
        (endGenericStalkAction k ℓ .dualZero
          (ProEtale.tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1))) ∧
      IsZero (localFourierInfinityInfinity ℓ ψ (ProEtale.LisseSheaf.unit ℓ))) ∧
    ∀ (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
      (χ : AddChar (ZMod n) (PadicAlgCl ℓ)), χ ≠ 1 →
      IsEquivariantlyIsomorphic
          (localFourierZeroInfinityAction ℓ ψ S (endKummerSheaf k ℓ n hζ₀ .zero χ))
          (endGenericStalkAction k ℓ .dualInfinity
            (endKummerGaussComplex k ℓ n hζ₀ .dualInfinity χ χ ψ)) ∧
        IsEquivariantlyIsomorphic
          (localFourierInfinityZeroAction ℓ ψ S (endKummerSheaf k ℓ n hζ₀ .infinity χ))
          (endGenericStalkAction k ℓ .dualZero
            (endKummerGaussComplex k ℓ n hζ₀ .dualZero χ χ⁻¹ ψ)) ∧
        IsZero (localFourierInfinityInfinity ℓ ψ (endKummerSheaf k ℓ n hζ₀ .infinity χ))

/-- The local Fourier transforms of a tame lisse input, Laumon (2.5.3), pp. 165–167:
`F^(0,∞')` and `F^(∞,0')` are finite, tame and of the rank of the input, and `F^(∞,∞')`
vanishes. -/
def LocalFourierTameVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ S : LocalFourierSystem k,
    (∀ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero), IsTameEndLisse k ℓ V →
      Module.Finite (MonObj.Γ (Profinite.padicAlgClRingObj ℓ)) (localFourierZeroInfinity ℓ ψ V) ∧
      Module.finrank (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))
          (localFourierZeroInfinity ℓ ψ V) =
        Module.finrank (PadicAlgCl ℓ)
          (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V) ∧
      ∀ σ ∈ endWildInertia k, localFourierZeroInfinityAction ℓ ψ S V σ = 𝟙 _) ∧
    ∀ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity), IsTameEndLisse k ℓ V →
      Module.Finite (MonObj.Γ (Profinite.padicAlgClRingObj ℓ)) (localFourierInfinityZero ℓ ψ V) ∧
      Module.finrank (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))
          (localFourierInfinityZero ℓ ψ V) =
        Module.finrank (PadicAlgCl ℓ)
          (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V) ∧
      (∀ σ ∈ endWildInertia k, localFourierInfinityZeroAction ℓ ψ S V σ = 𝟙 _) ∧
      IsZero (localFourierInfinityInfinity ℓ ψ V)

end Langlands.Henniart.Laumon
