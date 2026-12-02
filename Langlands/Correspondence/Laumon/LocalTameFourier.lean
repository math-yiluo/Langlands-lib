import Langlands.Correspondence.Laumon.GmUnitMaps
import Langlands.Correspondence.Laumon.IsolatedNearbyCycles
import Langlands.Correspondence.Laumon.TameFourier

/-!
# Laumon's tame local Fourier transforms

The infinity chart in Laumon (2.5.3) gives an arithmetic generic direct-image identity
and a nearby-stalk vanishing for the zero-extended Kummer and Fourier kernel.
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

end Langlands.Henniart.Laumon
