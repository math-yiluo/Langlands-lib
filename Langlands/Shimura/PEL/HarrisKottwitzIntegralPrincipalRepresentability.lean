import Langlands.AbelianScheme.PolarizedFiniteLevel.FineModuliAffineBaseChange
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityProof
import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalPrincipalLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalCongruenceTopology
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionTensorBaseChange

/-! # Integral Harris moduli at principal tame level -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Tate (Index)
open Langlands.Shimura.PEL

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open HarrisKottwitzPrimeLocalTuple
open PrimeLocalBases (component componentInclusion componentHomTo)
open Langlands.AlgebraicGeometry (componentDesc componentι componentι_componentDesc
  component_hom_ext componentMap componentHomTo_ι)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {d : ℕ} (hd : 0 < d) (hp : d.Coprime p) (k : Index (fun m => m.Coprime p))

local notation "R" => PrimeLocalRingOfIntegers K p
local notation "Tests" => PrimeLocalBases K p

variable (M : AffineFineModuli (PrimeLocalRingOfIntegers K p) P
    (Module.finrank ℚ E * n ^ 2) d k.val)

local notation "Y" =>
  Dat.primeLocalPrincipalLocus M.scheme.hom hAway compatibility hd hp k M.universal

/-- The principal locus viewed over the prime-local base. -/
def primeLocalPrincipalScheme : Tests :=
  ⟨(Over.map M.scheme.hom).obj Y, inferInstanceAs (IsLocallyNoetherian (Y).left)⟩

local notation "G" => Dat.primeLocalPrincipalScheme hAway compatibility hd hp k M

/-- The finite forgetful morphism to the ordinary polarized moduli scheme. -/
def primeLocalPrincipalSchemeProjection : (G).obj ⟶ M.scheme :=
  Over.homMk (Y).hom rfl

local notation "π" => Dat.primeLocalPrincipalSchemeProjection hAway compatibility hd hp k M

/-- The principal scheme is finite over the affine-base fine ordinary scheme. -/
theorem primeLocalPrincipalSchemeProjection_isFinite : IsFinite (π).left :=
  Dat.primeLocalPrincipalLocus_isFinite M.scheme.hom hAway compatibility hd hp k M.universal

local notation "OverM" => ObjectProperty.FullSubcategory
  (fun T : Over M.scheme.left => IsLocallyNoetherian T.left)

private abbrev ordinaryTest (T : Tests) (u : T.obj ⟶ M.scheme) : OverM :=
  ⟨Over.mk u.left, T.property⟩

private def liftOverOrdinary {T : Tests} (f : T ⟶ G) (u : T.obj ⟶ M.scheme)
    (hu : f.hom ≫ π = u) : (ordinaryTest k M T u).obj ⟶ Y :=
  Over.homMk f.hom.left (congrArg (fun q : T.obj ⟶ M.scheme => q.left) hu)

private def liftOverBase {T : Tests} (u : T.obj ⟶ M.scheme) (v : (ordinaryTest k M T u).obj ⟶ Y) :
    T ⟶ G :=
  ObjectProperty.homMk (Over.homMk v.left (calc
    v.left ≫ ((Y).hom ≫ M.scheme.hom) = (v.left ≫ (Y).hom) ≫ M.scheme.hom :=
      (Category.assoc _ _ _).symm
    _ = u.left ≫ M.scheme.hom := congrArg (fun f => f ≫ M.scheme.hom) (Over.w v)
    _ = T.obj.hom := Over.w u))

private theorem liftOverBase_projection {T : Tests} (u : T.obj ⟶ M.scheme)
    (v : (ordinaryTest k M T u).obj ⟶ Y) :
    (liftOverBase Dat hAway compatibility hd hp k M u v).hom ≫ π = u :=
  Over.OverMorphism.ext (Over.w v)

private def datumOfLift {T : Tests} (u : T.obj ⟶ M.scheme) (v : (ordinaryTest k M T u).obj ⟶ Y) :
    PrincipalOrdinaryDatum Dat P T.obj.hom hAway compatibility hp k :=
  Dat.primeLocalPrincipalLocusDatum M.scheme.hom hAway compatibility hd hp k M.universal
    (ordinaryTest k M T u) v (Over.w u)

local notation "fromLift" => datumOfLift Dat hAway compatibility hd hp k M
local notation "toOrdinary" => liftOverOrdinary Dat hAway compatibility hd hp k M

private def datumOfMap {T : Tests} (f : T ⟶ G) :
    PrincipalOrdinaryDatum Dat P T.obj.hom hAway compatibility hp k :=
  fromLift (f.hom ≫ π) (toOrdinary f (f.hom ≫ π) rfl)

local notation "presentation" => datumOfMap Dat hAway compatibility hd hp k M

private theorem datumOfMap_eq {T : Tests} (f : T ⟶ G)
    (u : T.obj ⟶ M.scheme) (hu : f.hom ≫ π = u) :
    presentation f = fromLift u (toOrdinary f u hu) := by
  subst u
  rfl

variable {U : TameLevel D p} (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)

local notation "Class" T:max => WithAwayLevel.Classes (Dat := Dat) (P := P) (s := (T).obj.hom)
  (hAway := hAway) (compatibility := compatibility) U
local notation "connectedPull" => WithAwayLevel.connectedClassTowerPullback Dat P hAway compatibility

private def connectedPoint {T : Tests} [ConnectedSpace T.obj.left] (f : T ⟶ G) : Class T :=
  Quotient.mk _ ((presentation f).toHarris hU)

local notation "point" => connectedPoint Dat hAway compatibility hd hp k M hU

private theorem connectedPoint_comp {T T' : Tests}
    [ConnectedSpace T.obj.left] [ConnectedSpace T'.obj.left] (b : T' ⟶ T) (f : T ⟶ G) :
    point (b ≫ f) = (connectedPull b).app U (point f) := by
  let u := f.hom ≫ π
  let u' := b.hom ≫ u
  have hu' : (b ≫ f).hom ≫ π = u' := Category.assoc b.hom f.hom π
  let v := toOrdinary f u rfl
  let v' := toOrdinary (b ≫ f) u' hu'
  let b₀ : ordinaryTest k M T' u' ⟶ ordinaryTest k M T u :=
    ObjectProperty.homMk (Over.homMk b.hom.left rfl)
  have hv : v' = b₀.hom ≫ v := Over.OverMorphism.ext rfl
  have e : (fromLift u' (b₀.hom ≫ v)).Iso
      ((fromLift u v).pullbackOver b.hom.left (Over.w b.hom)) :=
    Dat.primeLocalPrincipalLocusDatum_compIso M.scheme.hom hAway compatibility
      hd hp k M.universal b₀ v (Over.w u') (Over.w u) (Over.w b.hom)
  change Quotient.mk _ ((presentation (b ≫ f)).toHarris hU) =
    Quotient.mk _ (((presentation f).toHarris hU).pullbackOver b.hom.left (Over.w b.hom))
  rw [datumOfMap_eq Dat hAway compatibility hd hp k M (b ≫ f) u' hu',
    datumOfMap_eq Dat hAway compatibility hd hp k M f u rfl,
    ← PrincipalOrdinaryDatum.toHarris_pullbackOver]
  change Quotient.mk _ ((fromLift u' v').toHarris hU) =
    Quotient.mk _ (((fromLift u v).pullbackOver b.hom.left (Over.w b.hom)).toHarris hU)
  rw [hv]
  exact Quotient.sound ⟨PrincipalOrdinaryDatum.Iso.toHarris (s := T'.obj.hom) hU e⟩

variable (hg : 0 < Module.finrank ℚ E * n ^ 2)
    (hLarge : (cubicProjectiveDimension (Module.finrank ℚ E * n ^ 2) d + 1) *
      (6 ^ (Module.finrank ℚ E * n ^ 2) * d * Nat.factorial (Module.finrank ℚ E * n ^ 2)) < k.val)
    (hDegree : Dat.IsNormalizedDegreeIndex P hAway compatibility d)

include hg hLarge in
private theorem connectedPoint_injective (T : Tests) [ConnectedSpace T.obj.left] :
    Function.Injective (fun f : T ⟶ G => point f) := by
  intro f f' he
  have hIso : Nonempty ((presentation f).Iso (presentation f')) :=
    PrincipalOrdinaryDatum.nonempty_iso_of_toHarris hU hd (Quotient.exact he).some
  have hu : f.hom ≫ π = f'.hom ≫ π :=
    (M.classifies T.obj).injective (Datum.classOf_eq hIso.some.polarizedIso)
  let u := f'.hom ≫ π
  let v := toOrdinary f u hu
  let v' := toOrdinary f' u rfl
  rw [datumOfMap_eq Dat hAway compatibility hd hp k M f u hu,
    datumOfMap_eq Dat hAway compatibility hd hp k M f' u rfl] at hIso
  change Nonempty ((fromLift u v).Iso (fromLift u v')) at hIso
  obtain ⟨e⟩ := hIso
  have hId : e.polarizedIso = PolarizedIso.refl (M.universal.pullback u.left) :=
    e.polarizedIso.eq_refl_of_cubicFieldEmbedding cubicFieldEmbedding hg hd hLarge
      (awayIndex_isUnit T.obj.hom k)
  have hAction : (fromLift u v).action = (fromLift u v').action := by
    apply RingHom.ext
    intro z
    apply CategoryTheory.End.ext
    have h := e.intertwines z
    rw [hId] at h
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  have hRel : v = v' := Dat.primeLocalPrincipalLocusDatum_action_injective
    M.scheme.hom hAway compatibility hd hp k M.universal (ordinaryTest k M T u) (Over.w u) hAction
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact congrArg (fun z => z.left) hRel

include hDegree in
private theorem connectedPoint_surjective (T : Tests) [ConnectedSpace T.obj.left] :
    Function.Surjective (fun f : T ⟶ G => point f) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro z
  obtain ⟨x, ⟨e⟩⟩ := PrincipalOrdinaryDatum.exists_toHarris_iso (hp := hp) hU hDegree z
  obtain ⟨u, hu⟩ := (M.classifies T.obj).surjective x.ordinary.classOf
  obtain ⟨j⟩ := Quotient.exact hu.symm
  obtain ⟨v, ⟨e'⟩⟩ := Dat.exists_primeLocalPrincipalLocusDatum M.scheme.hom hAway compatibility
    hd hp k M.universal (ordinaryTest k M T u) (Over.w u) x j
  have e₀ : x.Iso (fromLift u v) := e'
  let f := liftOverBase Dat hAway compatibility hd hp k M u v
  have hf : f.hom ≫ π = u := liftOverBase_projection Dat hAway compatibility hd hp k M u v
  have hv : toOrdinary f u hf = v := Over.OverMorphism.ext rfl
  refine ⟨f, ?_⟩
  change Quotient.mk _ ((presentation f).toHarris hU) = Quotient.mk _ z
  rw [datumOfMap_eq Dat hAway compatibility hd hp k M f u hf, hv]
  exact Quotient.sound ⟨(PrincipalOrdinaryDatum.Iso.toHarris (s := T.obj.hom) hU e₀).symm.trans e⟩

local notation "F" => integralLevelFunctor Dat P hAway compatibility U

private def pointOfMap (T : Tests) (f : T ⟶ G) : (F).obj (op T) :=
  fun c => point (componentInclusion T c ≫ f)

local notation "pointAt" => pointOfMap Dat hAway compatibility hd hp k M hU

private theorem pointOfMap_comp {T T' : Tests} (b : T' ⟶ T) (f : T ⟶ G) :
    pointAt T' (b ≫ f) = (F).map b.op (pointAt T f) := by
  funext c
  let e := componentMap b.hom.left c
  let b₀ := componentHomTo b c e rfl
  have hι : b₀ ≫ componentInclusion T e = componentInclusion T' c ≫ b := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact componentHomTo_ι b.hom.left c e rfl
  calc
    pointAt T' (b ≫ f) c = point (b₀ ≫ (componentInclusion T e ≫ f)) :=
      congrArg (fun a : component T' c ⟶ G => point a)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun a => a ≫ f) hι.symm).trans (Category.assoc _ _ _)))
    _ = (connectedPull b₀).app U (pointAt T f e) :=
      connectedPoint_comp Dat hAway compatibility hd hp k M hU b₀ _
    _ = (F).map b.op (pointAt T f) c :=
      (WithAwayLevel.classTowerPullback_app_eq Dat P hAway compatibility b U
        (pointAt T f) c e rfl).symm

include hg hLarge hDegree in
private theorem pointOfMap_bijective (T : Tests) : Function.Bijective (pointAt T) := by
  constructor
  · intro f f' he
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply component_hom_ext T.obj.left
    intro c
    have hc : point (componentInclusion T c ≫ f) = point (componentInclusion T c ≫ f') :=
      congrFun he c
    have hm := connectedPoint_injective Dat hAway compatibility hd hp k M hU
      hg hLarge (component T c) hc
    exact congrArg (fun a : component T c ⟶ G => a.hom.left) hm
  · intro x
    have hq (c : _root_.ConnectedComponents T.obj.left) :=
      connectedPoint_surjective Dat hAway compatibility hd hp k M hU hDegree (component T c) (x c)
    choose q hq using hq
    let f₀ := componentDesc T.obj.left (fun c => (q c).hom.left)
    have hf₀ : f₀ ≫ (G).obj.hom = T.obj.hom := by
      apply component_hom_ext T.obj.left
      intro c
      calc
        componentι T.obj.left c ≫ (f₀ ≫ (G).obj.hom) =
            (componentι T.obj.left c ≫ f₀) ≫ (G).obj.hom := (Category.assoc _ _ _).symm
        _ = (q c).hom.left ≫ (G).obj.hom := congrArg (fun a => a ≫ (G).obj.hom)
            (componentι_componentDesc T.obj.left _ c)
        _ = componentι T.obj.left c ≫ T.obj.hom := Over.w (q c).hom
    let f : T ⟶ G := ObjectProperty.homMk (Over.homMk f₀ hf₀)
    refine ⟨f, ?_⟩
    funext c
    have hc : componentInclusion T c ≫ f = q c := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact componentι_componentDesc T.obj.left _ c
    exact (congrArg (fun a : component T c ⟶ G => point a) hc).trans (hq c)

/-- The principal locus represents the integral presheaf at its principal tame level. -/
def primeLocalPrincipalRepresentation :
    IntegralRepresentation Dat P hAway compatibility U :=
  ⟨G, NatIso.ofComponents (fun T => (Equiv.ulift.trans (Equiv.ofBijective
    (pointAt T.unop) (pointOfMap_bijective Dat hAway compatibility hd hp k M hU
      hg hLarge hDegree T.unop))).toIso) (by
    intro T T' b
    ext f
    exact pointOfMap_comp Dat hAway compatibility hd hp k M hU b.unop f.down)⟩

/-- The principal representative is separated and of finite type over the prime-local base. -/
theorem primeLocalPrincipalRepresentation_properties :
    let r := Dat.primeLocalPrincipalRepresentation hAway compatibility hd hp k M hU hg hLarge hDegree
    IsSeparated r.structureMap ∧ LocallyOfFiniteType r.structureMap ∧ QuasiCompact r.structureMap := by
  change IsSeparated ((Y).hom ≫ M.scheme.hom) ∧
    LocallyOfFiniteType ((Y).hom ≫ M.scheme.hom) ∧ QuasiCompact ((Y).hom ≫ M.scheme.hom)
  let : IsFinite (Y).hom :=
    Dat.primeLocalPrincipalLocus_isFinite M.scheme.hom hAway compatibility hd hp k M.universal
  let : QuasiCompact M.scheme.hom := M.quasiCompact
  exact ⟨inferInstance, inferInstance, inferInstance⟩

local notation "HasAffineNeighborhoods" =>
  Langlands.AlgebraicGeometry.PointTopology.HasFiniteAffineNeighborhoods

/-- Every finite set in a principal representative has a common affine open neighborhood. -/
theorem primeLocalPrincipalRepresentation_hasFiniteAffineNeighborhoods :
    HasAffineNeighborhoods (Dat.primeLocalPrincipalRepresentation hAway compatibility
      hd hp k M hU hg hLarge hDegree).scheme.obj.left := by
  let : IsImmersion M.embedding := M.isImmersion
  let : IsFinite (π).left :=
    Dat.primeLocalPrincipalSchemeProjection_isFinite hAway compatibility hd hp k M
  exact Langlands.AlgebraicGeometry.PointTopology.hasFiniteAffineNeighborhoods_of_affine (π).left
    (Langlands.AlgebraicGeometry.PointTopology.hasFiniteAffineNeighborhoods_of_projectiveImmersion
      R M.dim M.embedding)

/-- Every tame level contains a principal level represented by a separated finite type scheme
whose finite sets of points lie in affine opens. -/
theorem exists_integralPrincipalRepresentation_le (U₀ : TameLevel D p) :
    ∃ W : TameLevel D p, W.subgroup ≤ U₀.subgroup ∧
      (∃ k : Index (fun m => m.Coprime p), W.subgroup = Dat.awayPrincipalCongruence k.val) ∧
      ∃ r : IntegralRepresentation Dat P hAway compatibility W,
        IsSeparated r.structureMap ∧ LocallyOfFiniteType r.structureMap ∧
        QuasiCompact r.structureMap ∧ HasAffineNeighborhoods r.scheme.obj.left := by
  let g := Module.finrank ℚ E * n ^ 2
  have hg₀ : 0 < g := Nat.mul_pos Module.finrank_pos
    (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  obtain ⟨d₀, hd₀, hp₀, hDegree₀⟩ := Dat.exists_pos_isNormalizedDegreeIndex P hAway compatibility
  obtain ⟨N, hN⟩ := exists_affineFineModuli R (P := P) (d := d₀)
    largeLevelRepresentability (hd := hd₀) hg₀
  let b := (cubicProjectiveDimension g d₀ + 1) * (6 ^ g * d₀ * Nat.factorial g)
  obtain ⟨k₀, W, hbound, hW, hle⟩ :=
    Dat.exists_awayPrincipalLevel_le hAway U₀ (max N (max 3 (b + 1)))
  have hN₀ : N ≤ k₀.val := (le_max_left _ _).trans hbound
  have h₃ : 3 ≤ k₀.val := (le_max_left _ _).trans ((le_max_right N _).trans hbound)
  have hLarge₀ : b < k₀.val := Nat.lt_of_succ_le
    ((le_max_right 3 _).trans ((le_max_right N _).trans hbound))
  let q : Localization.Away (k₀.val : ℤ) →+* R :=
    IsLocalization.Away.lift (k₀.val : ℤ) (g := Int.castRingHom R) (by
      simpa using (PrimeLocalIntegers.isUnit_natCast p k₀.property.2).map
        (algebraMap (PrimeLocalIntegers p) R))
  obtain ⟨M₀⟩ := hN hN₀ h₃ q
  let r := Dat.primeLocalPrincipalRepresentation hAway compatibility hd₀ hp₀ k₀ M₀ hW
    hg₀ hLarge₀ hDegree₀
  obtain ⟨hs, hf, hq⟩ := Dat.primeLocalPrincipalRepresentation_properties hAway compatibility
    hd₀ hp₀ k₀ M₀ hW hg₀ hLarge₀ hDegree₀
  exact ⟨W, hle, ⟨k₀, hW⟩, r, hs, hf, hq,
    Dat.primeLocalPrincipalRepresentation_hasFiniteAffineNeighborhoods hAway compatibility
      hd₀ hp₀ k₀ M₀ hW hg₀ hLarge₀ hDegree₀⟩

#print axioms primeLocalPrincipalSchemeProjection_isFinite
#print axioms liftOverBase_projection
#print axioms datumOfMap_eq
#print axioms connectedPoint_comp
#print axioms connectedPoint_injective
#print axioms connectedPoint_surjective
#print axioms pointOfMap_comp
#print axioms pointOfMap_bijective
#print axioms primeLocalPrincipalRepresentation_properties
#print axioms primeLocalPrincipalRepresentation_hasFiniteAffineNeighborhoods
#print axioms exists_integralPrincipalRepresentation_le

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
