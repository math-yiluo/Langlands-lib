import Langlands.Correspondence.Laumon.TraitSpecialization
import Langlands.Correspondence.Laumon.StationaryPhase
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated

/-!
# Comparison and concentration for the local Fourier transforms

The comparison is over the chosen strict target trait. The global kernels are the shifted kernels
`B̄_K[1]` of `finiteFourierChartKernel` and `infiniteFourierChartKernel`, the global representative
restricts to the local lisse input in degree `−1`, and the local kernel is unshifted. The two
shifts are carried by an explicit shift comparison of the local vanishing-cycles triangles, so
global degree `n` corresponds to local degree `n + 2` and global degree `−1` to the degree-one stalk
of the local transform. Laumon (1987), (2.4.2.1)–(2.4.2.2), printed pp. 162–163 and (2.5.1),
printed p. 165. The finite-origin comparison uses Fu (2014), Lemma 4.1, pp. 112–113.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Charts

variable (k : Type u) [Field k]

/-- The projective-line map of an end trait lies over `Spec k`. -/
theorem endTraitToProjectiveLine_over (e : FourierEnd) :
    endTraitToProjectiveLine k e ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) =
      endTraitBase k := by
  have hinf : infinityChart (Spec (.of k)) ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) =
      affineLine k ↘ Spec (.of k) := by
    rw [infinityChart, Category.assoc, Category.assoc, ProjectiveSpace.standardOpenIso_inv_ι_over,
      AffineSpace.reindex_over]
  cases e <;> simp only [endTraitToProjectiveLine, Category.assoc, ProjectiveLine.affineChart_over,
    hinf, endTraitToChart_over]

/-- The source end of a local Fourier phase on the original projective line. -/
def LocalFourierPhase.sourceEnd : LocalFourierPhase → FourierEnd
  | .zeroInfinity => .zero
  | .infinityZero | .infinityInfinity => .infinity

/-- The target line in which the target trait of the phase is based. -/
abbrev LocalFourierPhase.globalTarget : LocalFourierPhase → Over (Spec (.of k))
  | .infinityZero => fourierLine k
  | .zeroInfinity | .infinityInfinity => fourierDualCompletion k

/-- The global target chart map of the local target trait. -/
abbrev LocalFourierPhase.globalTargetMap : (φ : LocalFourierPhase) →
    endTrait k .dualZero ⟶ (φ.globalTarget k).left
  | .infinityZero => finiteFourierTargetTrait k k 0
  | .zeroInfinity | .infinityInfinity => infiniteFourierTargetTrait k

/-- Each target chart map is over `Spec k`. -/
theorem LocalFourierPhase.globalTargetMap_over (φ : LocalFourierPhase) :
    φ.globalTargetMap k ≫ (φ.globalTarget k).hom = endTraitBase k := by
  cases φ with
  | zeroInfinity | infinityInfinity =>
    change (endTraitToProjectiveLine k .dualInfinity ≫
      (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _) = endTraitBase k
    rw [Category.comp_id, endTraitToProjectiveLine_over]
  | infinityZero =>
    change (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      ((endConstantHom k).comp (algebraMap k k))
      (endConstantHom k 0 + endUniformizer k .dualZero))) ≫ (affineLine.isoSpecPolynomial k).inv) ≫
        (affineLine k ↘ Spec (.of k)) = endTraitBase k
    rw [Category.assoc, affineLine.isoSpecPolynomial_inv_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, endTraitBase]
    congr 2
    ext c
    simp

variable (φ : LocalFourierPhase)

/-- The global projective-line family used for the phase. -/
abbrev LocalFourierPhase.globalProjection := (Scheme.overProjectiveLineProj (φ.globalTarget k)).left

/-- The global chart pulled back to the target trait. -/
abbrev LocalFourierPhase.globalChart := fourierTraitProjection (φ.globalProjection k)
  (φ.globalTargetMap k)

/-- The two end-chart maps determine the morphism from the product of end traits into the global
chart over the target trait. -/
def localFourierGlobalChartMap : localFourierProduct k ⟶
    pullback (φ.globalProjection k) (φ.globalTargetMap k) :=
  let a := localFourierSource k ≫ endTraitToProjectiveLine k φ.sourceEnd
  let b := localFourierChart k ≫ φ.globalTargetMap k
  let sq := ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom
  have h : a ≫ (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) = b ≫ (φ.globalTarget k).hom := by
    dsimp only [a, b]
    rw [Category.assoc, endTraitToProjectiveLine_over, Category.assoc,
      LocalFourierPhase.globalTargetMap_over]
    exact pullback.condition
  pullback.lift (sq.lift a b h) (localFourierChart k) (sq.lift_snd a b h)

/-- The map of charts is over the identity of the target trait. -/
theorem localFourierGlobalChartMap_comp :
    localFourierGlobalChartMap k φ ≫ φ.globalChart k = localFourierChart k :=
  pullback.lift_snd _ _ _

/-- The image of the rational closed pair in the global chart. -/
abbrev localFourierGlobalPoint := localFourierClosedPoint k ≫ localFourierGlobalChartMap k φ

/-- The image of the closed pair lies above the rational closed point of the target trait. -/
theorem localFourierGlobalPoint_comp : localFourierGlobalPoint k φ ≫ φ.globalChart k =
    endClosedPoint k := by
  rw [localFourierGlobalPoint, Category.assoc, localFourierGlobalChartMap_comp,
    localFourierClosedPoint_chart]

/-- The geometric point in the global strict chart corresponding to the pair of closed points. -/
abbrev localFourierGlobalStrictPoint :=
  rationalStrictChartPoint (localFourierGlobalPoint k φ) (localFourierGlobalPoint_comp k φ)

/-- The local closed pair lies over the image of the closed pair in the global strict chart. -/
theorem localFourierStrictPoint_comp :
    localFourierStrictPoint k ≫ strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ) = localFourierGlobalStrictPoint k φ := by
  apply pullback.hom_ext
  · simp only [localFourierStrictPoint, localFourierGlobalStrictPoint, localFourierGlobalPoint,
      rationalStrictChartPoint, strictChartSpecialMap, strictChartMap, pullback.map,
      Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · simp only [localFourierStrictPoint, localFourierGlobalStrictPoint, rationalStrictChartPoint,
      strictChartSpecialMap, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]

/-- The open `η ×_k s̄'` complementary to the closed pair in the strict special fibre. -/
abbrev localFourierPuncturedSpecial := strictChartSpecialMap (endStrictRingHom k)
  (LocalFourierPhase.inclusion k .infinityZero) (f₂ := localFourierChart k) rfl

end Charts

section Shift

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The nearby cycles of the chart commute with the shifts: the composite of the shift
compatibilities of `Lε^*`, `Rj_*` and `Li^*`. -/
def chartNearbyShiftIso
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) (n : ℤ) :
    ((traitNearbyModel ι f).nearbyCycles Λ).obj (K⟦n⟧) ≅
      (((traitNearbyModel ι f).nearbyCycles Λ).obj K) ⟦n⟧ :=
  L(((traitNearbyModel ι f).i)^*⟦Λ⟧).mapIso
      (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).mapIso
          ((L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).commShiftIso n).app K) ≪≫
        (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).commShiftIso n).app _) ≪≫
    (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).commShiftIso n).app _

/-- A comparison `θ : Φ(K[n]) ⟶ Φ(K)[n]` of vanishing cycles with the shift: it is invertible and
it is the third component of a morphism from the vanishing-cycles triangle of `K[n]` to the shift
of that of `K` whose first two components are the shift compatibilities of `Li^*` and of `Ψ`. -/
def IsChartVanishingShift
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) (n : ℤ)
    (θ : chartVanishingCycles Λ f (K⟦n⟧) ⟶ (chartVanishingCycles Λ f K) ⟦n⟧) : Prop :=
  IsIso θ ∧
    ∃ τ : chartVanishingTriangle Λ f (K⟦n⟧) ⟶
        (Triangle.shiftFunctor _ n).obj (chartVanishingTriangle Λ f K),
      τ.hom₁ = (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).commShiftIso n).hom.app K ∧
        τ.hom₂ = (chartNearbyShiftIso Λ f K n).hom ∧ τ.hom₃ = θ

/-- The stalk coefficient complexes commute with the shifts: the composite of the shift
compatibilities of `Lx^*`, the derived pushforward to `Spec ℤ` and the derived sections. -/
def pointStalkShiftIso
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    {F : Type u} {_ : CommRing F} (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ) :
    pointStalkComplex Λ f (C⟦n⟧) x ≅ (pointStalkComplex Λ f C x) ⟦n⟧ :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.mapIso
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).mapIso ((L((x)^*⟦Λ⟧).commShiftIso n).app C) ≪≫
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).commShiftIso n).app _) ≪≫
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.commShiftIso n).app _

end Shift

section Statements

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ιₜ" => endStrictRingHom k
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "A₀" => affineLine k
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "VType" => ProEtale.LisseSheaf ℓ η₀

variable (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

/-- The shifted global kernel on the target chart of a phase, as a functor of the input: the
pullback of the extended kernel `B̄_K[1]`. On objects it is `finiteFourierChartKernel ℓ ψ 0` for
the phase `(∞,0')` and `infiniteFourierChartKernel ℓ ψ` for the two others. -/
def localFourierGlobalKernelFunctor : (φ : LocalFourierPhase) →
    Dᵇc(A₀)⟦Λ⟧ ⥤ DΛ[pullback (φ.globalProjection k) (φ.globalTargetMap k)]
  | .infinityZero => fourierKernelZeroExtension k ℓ ψ ⋙ (boundedConstructible _).ι ⋙
      shiftFunctor _ (1 : ℤ) ⋙
      L((pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k 0))^*⟦Λ⟧)
  | .zeroInfinity | .infinityInfinity => extendedFourierKernel k ℓ ψ ⋙ (boundedConstructible _).ι ⋙
      shiftFunctor _ (1 : ℤ) ⋙
      L((pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))^*⟦Λ⟧)

/-- The local kernel construction applied to a complex on the source trait `T`: pullback to `U_φ`,
tensor product with the Artin–Schreier factor, extension by zero to `T ×_k T'`. The functor
`localFourierKernel` is its composite with `Dj_!`. -/
def localFourierTraitKernel : DΛ[T₀] ⥤ DΛ[localFourierProduct k] :=
  L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) ⋙
    tensorRight (L((φ.planeMap k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj) ⋙
    D((φ.inclusion k)_!open⟦Λ⟧)

/-- `localFourierKernel` is the zero extension to `T` followed by `localFourierTraitKernel`. -/
theorem localFourierKernel_eq :
    localFourierKernel ℓ ψ φ = D((j₀)_!open⟦Λ⟧) ⋙ localFourierTraitKernel ℓ ψ φ := rfl

/-- The restriction of a global input to the source trait: to `T` along `endTraitToChart` for the
finite source, and the zero extension of the restriction to `η` along `puncturedEndToLine` for the
infinite source. -/
def localFourierSourceRestriction : (φ : LocalFourierPhase) → Dᵇc(A₀)⟦Λ⟧ ⥤ DΛ[T₀]
  | .zeroInfinity => (boundedConstructible _).ι ⋙ L((endTraitToChart k .zero)^*⟦Λ⟧)
  | .infinityZero | .infinityInfinity => (boundedConstructible _).ι ⋙
      L((puncturedEndToLine k .infinity)^*⟦Λ⟧) ⋙ D((j₀)_!open⟦Λ⟧)

/-- A natural identification of the pullback of the shifted global kernel along the map of charts
with the local kernel of the source restriction shifted by `[-1]`, shifted by `[2]`
(coordinates, extension by zero and the two shifts). -/
abbrev LocalFourierKernelIdentification :=
  localFourierGlobalKernelFunctor ℓ ψ φ ⋙ L((localFourierGlobalChartMap k φ)^*⟦Λ⟧) ≅
    localFourierSourceRestriction ℓ φ ⋙ shiftFunctor _ (-1 : ℤ) ⋙ localFourierTraitKernel ℓ ψ φ ⋙
      shiftFunctor _ (2 : ℤ)

/-- The strict shifted global kernel of `K`, on the global chart over the strict target. -/
abbrev localFourierGlobalStrictKernel (K : Dᵇc(A₀)⟦Λ⟧) :=
  strictChartPullback Λ ιₜ (φ.globalChart k) ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K)

/-- The global vanishing cycles of the shifted kernel of `K` over the chosen strict trait. On
objects they are `finiteFourierChartVanishingCycles ℓ ψ 0 K` and
`infiniteFourierChartVanishingCycles ℓ ψ K`. -/
abbrev localFourierGlobalVanishingCycles (K : Dᵇc(A₀)⟦Λ⟧) :=
  vanishingCycles Λ (ι := ιₜ) (φ.globalChart k) ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K)

/-- The strict local kernel of `V`. -/
abbrev localFourierLocalStrictKernel (V : VType) :=
  strictChartPullback Λ ιₜ (localFourierChart k) ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))

/-- The identification on the strict local chart induced by a natural kernel identification and
an identification `d : R(K)[-1] ≅ Dj_! V` of the shifted source restriction. -/
def localFourierStrictKernelIso (bc : LocalFourierKernelIdentification ℓ ψ φ)
    (K : Dᵇc(A₀)⟦Λ⟧) {Y : DΛ[T₀]} (d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) :
    L((strictChartMap ιₜ (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧).obj
        (localFourierGlobalStrictKernel ℓ ψ φ K) ⟶
      (strictChartPullback Λ ιₜ (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧ :=
  (leftDerivedUpperStarCompOfEq Λ (strictChartMap_projection ιₜ (localFourierGlobalChartMap k φ)
      (localFourierGlobalChartMap_comp k φ))).inv.app _ ≫
    (leftDerivedUpperStarComp Λ (strictChartProjection ιₜ (localFourierChart k))
      (localFourierGlobalChartMap k φ)).hom.app _ ≫
    L((strictChartProjection ιₜ (localFourierChart k))^*⟦Λ⟧).map
      ((bc.app K).hom ≫ ((localFourierTraitKernel ℓ ψ φ).map d) ⟦(2 : ℤ)⟧') ≫
    (L((strictChartProjection ιₜ (localFourierChart k))^*⟦Λ⟧).commShiftIso (2 : ℤ)).hom.app _

/-- A morphism from the pullback of the global vanishing-cycles triangle of `K` along the map of
strict special fibres to the local vanishing-cycles triangle of the pulled-back global kernel. -/
abbrev LocalFourierChartExchange (K : Dᵇc(A₀)⟦Λ⟧) :=
  (L((strictChartSpecialMap ιₜ (localFourierGlobalChartMap k φ)
      (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧)).mapTriangle.obj
      (chartVanishingTriangle Λ (φ.globalChart k) (localFourierGlobalStrictKernel ℓ ψ φ K)) ⟶
    chartVanishingTriangle Λ (localFourierChart k)
      (L((strictChartMap ιₜ (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧).obj (localFourierGlobalStrictKernel ℓ ψ φ K))

/-- The weakly étale exchange of vanishing-cycles triangles: its first two components are the
special-fibre pullback comparison and the nearby-cycles pullback exchange of the morphism of
strict chart models, and its third component is invertible. -/
def IsLocalFourierChartExchange (K : Dᵇc(A₀)⟦Λ⟧) (t : LocalFourierChartExchange ℓ ψ φ K) :
    Prop :=
  let m := traitNearbyModelMap ιₜ (localFourierGlobalChartMap k φ)
    (localFourierGlobalChartMap_comp k φ)
  t.hom₁ = (pullbackSquareComparison Λ m.commSq_i).hom.app
      (localFourierGlobalStrictKernel ℓ ψ φ K) ∧
    t.hom₂ = (m.pullbackExchange Λ).app (localFourierGlobalStrictKernel ℓ ψ φ K) ∧
    IsIso t.hom₃

/-- The comparison of vanishing cycles on the strict local special fibre induced by the exchange,
the kernel identification with a map `d` of shifted source restrictions, and a shift comparison
`θ` of the local vanishing cycles. -/
def localFourierChartComparison (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ φ) (K : Dᵇc(A₀)⟦Λ⟧) {Y : DΛ[T₀]}
    (d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y)
    (t : LocalFourierChartExchange ℓ ψ φ K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ ιₜ (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := ιₜ) (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧) :
    L((strictChartSpecialMap ιₜ (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (vanishingCycles Λ (ι := ιₜ) (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧ :=
  t.hom₃ ≫ T.1.map Λ (localFourierStrictKernelIso ℓ ψ φ bc K d) ≫ θ

/-- The comparison intertwines the arithmetic actions on the strict local special fibre: the
action of the global system pulled back along the map of special fibres, through the pullback
comparison of the square of special fibres and their Galois automorphisms, corresponds to the
shift by `[2]` of the action of the local system. -/
def IsLocalFourierChartEquivariant (S : VanishingCyclesMaps ιₜ (φ.globalChart k))
    (T : LocalFourierSystem k) (K : Dᵇc(A₀)⟦Λ⟧) (B : DΛ[localFourierProduct k])
    (Θ : L((strictChartSpecialMap ιₜ (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (vanishingCycles Λ (ι := ιₜ) (localFourierChart k) B) ⟦(2 : ℤ)⟧) : Prop :=
  ∀ σ : Gal(endGenericClosure k/endField k),
    ∃ sq : CommSq (strictChartSpecialMap ιₜ (localFourierGlobalChartMap k φ)
          (localFourierGlobalChartMap_comp k φ))
        (strictChartSpecialGalois (localFourierChart k) σ (strictRingGalois_comp_endStrictRingHom σ))
        (strictChartSpecialGalois (φ.globalChart k) σ (strictRingGalois_comp_endStrictRingHom σ))
        (strictChartSpecialMap ιₜ (localFourierGlobalChartMap k φ)
          (localFourierGlobalChartMap_comp k φ)),
      L((strictChartSpecialGalois (localFourierChart k) σ
          (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map Θ ≫
        (L((strictChartSpecialGalois (localFourierChart k) σ
          (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).commShiftIso (2 : ℤ)).hom.app _ ≫
        (T.1.act Λ B σ (strictRingGalois_comp_endStrictRingHom σ)) ⟦(2 : ℤ)⟧' =
      (pullbackSquareComparison Λ sq).hom.app (localFourierGlobalVanishingCycles ℓ ψ φ K) ≫
        L((strictChartSpecialMap ιₜ (localFourierGlobalChartMap k φ)
          (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧).map
          (S.act Λ ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K) σ
            (strictRingGalois_comp_endStrictRingHom σ)) ≫ Θ

/-- A representative of the lisse input `V` in the perverse normalization: the restriction of `K`
to `T` is `V_![1]` (finite source), or the restriction of `K` to `η` is `V[1]` (infinite
source). -/
def LocalFourierRepresentative (K : Dᵇc(A₀)⟦Λ⟧) (V : VType) :
    LocalFourierPhase → Type (u + 1)
  | .zeroInfinity => L((endTraitToChart k .zero)^*⟦Λ⟧).obj K.obj ≅
      (D((j₀)_!open⟦Λ⟧).obj (localFourierInput ℓ V)) ⟦(1 : ℤ)⟧
  | .infinityZero | .infinityInfinity =>
      L((puncturedEndToLine k .infinity)^*⟦Λ⟧).obj K.obj ≅ (localFourierInput ℓ V) ⟦(1 : ℤ)⟧

/-- The identification of the source restriction with `V_![1]` induced by a representative. -/
def LocalFourierRepresentative.sourceIso {K : Dᵇc(A₀)⟦Λ⟧} {V : VType} :
    {φ : LocalFourierPhase} → LocalFourierRepresentative ℓ K V φ →
      ((localFourierSourceRestriction ℓ φ).obj K ≅
        (D((j₀)_!open⟦Λ⟧).obj (localFourierInput ℓ V)) ⟦(1 : ℤ)⟧)
  | .zeroInfinity, e => e
  | .infinityZero, e => D((j₀)_!open⟦Λ⟧).mapIso e ≪≫
      (D((j₀)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).app _
  | .infinityInfinity, e => D((j₀)_!open⟦Λ⟧).mapIso e ≪≫
      (D((j₀)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).app _

/-- The identification `R(K)[-1] ≅ V_!` of the shifted source restriction induced by a
representative. -/
def LocalFourierRepresentative.shiftedSourceIso {K : Dᵇc(A₀)⟦Λ⟧} {V : VType}
    {φ : LocalFourierPhase} (e : LocalFourierRepresentative ℓ K V φ) :
    ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ≅
      D((j₀)_!open⟦Λ⟧).obj (localFourierInput ℓ V) :=
  (shiftFunctor _ (-1 : ℤ)).mapIso (e.sourceIso ℓ) ≪≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app _

/-- Laumon's Lemme (2.4.2.1), printed p. 162, on each of the three pointed charts. The map of
charts is weakly étale. There are compatible systems on the global and local charts and a natural
identification of the pulled-back shifted global kernel with the shifted local kernel of the
source restriction such that, for every input `K`, the weakly étale exchange of the vanishing
cycles of `B̄_K[1]` has an invertible third component. For every representative of a lisse `V`
in the perverse normalization and some shift comparison of the local vanishing cycles, the
induced comparison with `RΦ` of the unshifted local kernel shifted by `[2]` is an isomorphism
intertwining the arithmetic actions on the strict special fibre. -/
def LocalFourierChartComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase),
    WeaklyEtale (localFourierGlobalChartMap k φ) ∧
    ∃ (S : VanishingCyclesMaps (endStrictRingHom k) (φ.globalChart k)) (T : LocalFourierSystem k)
      (bc : LocalFourierKernelIdentification ℓ ψ φ),
      S.IsSystem ∧
      ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        ∃ t : LocalFourierChartExchange ℓ ψ φ K,
          IsLocalFourierChartExchange ℓ ψ φ K t ∧
          ∀ (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
            (e : LocalFourierRepresentative ℓ K V φ),
            ∃ θ, IsChartVanishingShift (Profinite.padicAlgClRingObj ℓ) (localFourierChart k)
                (localFourierLocalStrictKernel ℓ ψ φ V) 2 θ ∧
              IsIso (localFourierChartComparison ℓ ψ φ T bc K (e.shiftedSourceIso ℓ).hom t θ) ∧
              IsLocalFourierChartEquivariant ℓ ψ φ S T K
                ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))
                (localFourierChartComparison ℓ ψ φ T bc K (e.shiftedSourceIso ℓ).hom t θ)

/-- Support at the closed pair, degree-one concentration, and continuous finite-model
monodromy for the unshifted local Fourier kernel. -/
def IsLocalFourierConcentrated (S : LocalFourierSystem k) (V : VType) : Prop :=
  let C := localFourierInput ℓ V
  let P := localFourierVanishingCycles ℓ ψ φ C
  IsZero (L((localFourierPuncturedSpecial k)^*⟦Λ⟧).obj P) ∧
  (∀ n : ℤ, n ≠ 1 → IsZero ((DerivedCategory.homologyFunctor _ n).obj P)) ∧
  IsContinuousFiniteModelStalk ℓ (localFourierStalk ℓ ψ φ C) (localFourierStalkAction ℓ ψ φ S C)

/-- Proposition (2.4.2.2), printed p. 163, with the arithmetic finite-model conclusion. -/
def LocalFourierConcentrationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∃ S : LocalFourierSystem k,
      ∀ (φ : LocalFourierPhase) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
        IsLocalFourierConcentrated ℓ ψ φ S V

/-- Exactness on a triangle of degree-zero lisse inputs, using the induced morphisms of local
Fourier stalks. -/
def IsLocalFourierExact (S : LocalFourierSystem k) : Prop :=
  ∀ (V₁ V₂ V₃ : VType)
    (a : localFourierInput ℓ V₁ ⟶ localFourierInput ℓ V₂)
    (b : localFourierInput ℓ V₂ ⟶ localFourierInput ℓ V₃)
    (c : localFourierInput ℓ V₃ ⟶ (localFourierInput ℓ V₁) ⟦(1 : ℤ)⟧),
    Triangle.mk a b c ∈ distTriang _ →
      let F₁ := (localFourierStalkMap ℓ ψ φ S a).hom
      let F₂ := (localFourierStalkMap ℓ ψ φ S b).hom
      Function.Injective F₁ ∧ Function.Surjective F₂ ∧ LinearMap.range F₁ = LinearMap.ker F₂

/-- Exactness of the three local Fourier transforms (Laumon (2.5.1), printed p. 165). -/
def LocalFourierExactStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∃ S : LocalFourierSystem k, ∀ φ : LocalFourierPhase, IsLocalFourierExact ℓ ψ φ S

/-- The restriction of a global complex to the arithmetic origin trait. -/
abbrev localFourierOriginRestriction (K : Dᵇc(A₀)⟦Λ⟧) :=
  L((endTraitToChart k .zero)^*⟦Λ⟧).obj K.obj

/-- The arithmetic action on the stalk complex of the shifted global vanishing cycles at the image
of the closed pair. -/
abbrev localFourierGlobalStalkAction (S : VanishingCyclesMaps ιₜ (φ.globalChart k))
    (K : Dᵇc(A₀)⟦Λ⟧) (σ : Gal(endGenericClosure k/endField k)) :=
  rationalPointStalkAction Λ (localFourierGlobalVanishingCycles ℓ ψ φ K)
    (S.act Λ ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K))
    (localFourierGlobalPoint k φ) (localFourierGlobalPoint_comp k φ) σ

/-- The finite-origin phase for a perverse `K`: the generic cone of the specialization triangle of
its origin restriction is `V[1]` for a lisse `V`, and the map from degree `−1` of the stalk of
the global vanishing cycles at the origin of the infinity chart to the stalk defining
`F^(0,∞')(V)`, obtained from the chart comparison with the specialization quotient, the stalk
shift and the degree shift, is an equivariant isomorphism. -/
def IsLocalFourierOriginPhase
    (S : VanishingCyclesMaps ιₜ (LocalFourierPhase.globalChart k .zeroInfinity))
    (T : LocalFourierSystem k) (U : VanishingCyclesMaps ιₜ (𝟙 (endTrait k .zero)))
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity) (K : Dᵇc(A₀)⟦Λ⟧) : Prop :=
  ∃ (h : IsIso (traitSectionsRestriction Λ (localFourierOriginRestriction ℓ K)))
    (h₀ : IsIso (traitSpecializationExtension Λ (localFourierOriginRestriction ℓ K) h))
    (V : VType)
    (c : traitSpecializationGenericCone Λ (localFourierOriginRestriction ℓ K) h ≅
      (localFourierInput ℓ V) ⟦(1 : ℤ)⟧)
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧),
    IsTraitSpecializationTriangle Λ U (localFourierOriginRestriction ℓ K) h h₀ ∧
    IsLocalFourierChartExchange ℓ ψ .zeroInfinity K t ∧
    IsChartVanishingShift Λ (localFourierChart k) (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)
      2 θ ∧
    let q : (localFourierOriginRestriction ℓ K) ⟦(-1 : ℤ)⟧ ⟶
        D((j₀)_!open⟦Λ⟧).obj (localFourierInput ℓ V) :=
      (traitSpecializationQuotient Λ (localFourierOriginRestriction ℓ K) h h₀ ≫
          D((j₀)_!open⟦Λ⟧).map c.hom) ⟦(-1 : ℤ)⟧' ≫
        ((D((j₀)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).hom.app _) ⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).hom.app _
    let Θ := localFourierChartComparison ℓ ψ .zeroInfinity T bc K q t θ
    let m := (leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k .zeroInfinity)).hom.app _ ≫
      L((localFourierStrictPoint k)^*⟦Λ⟧).map Θ
    let d := (DerivedCategory.homologyFunctor _ (-1)).map (pointComplexMap Λ m) ≫
      (DerivedCategory.homologyFunctor _ (-1)).map
        (pointStalkShiftIso Λ (localFourierChart k)
          (localFourierVanishingCycles ℓ ψ .zeroInfinity (localFourierInput ℓ V))
          (localFourierStrictPoint k) 2).hom ≫
      ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).hom.app _
    IsIso d ∧
      ∀ σ : Gal(endGenericClosure k/endField k),
        (DerivedCategory.homologyFunctor _ (-1)).map
            (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ) ≫ d =
          d ≫ localFourierZeroInfinityAction ℓ ψ T V σ

/-- The finite-origin phase for a perverse input, from Fu's specialization comparison and
Laumon's infinite stationary phase (Laumon (2.3.3.1), p. 161). -/
def LocalFourierOriginPhaseFromVanishingCyclesStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∃ (S : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity))
      (T : LocalFourierSystem k)
      (U : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (endTrait k .zero)))
      (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity),
      S.IsSystem ∧ U.IsSystem ∧
      ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K) →
          IsLocalFourierOriginPhase ℓ ψ S T U bc K

end Statements

end Langlands.Henniart.Laumon
