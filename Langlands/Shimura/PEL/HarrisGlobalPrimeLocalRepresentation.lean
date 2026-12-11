import Langlands.Shimura.PEL.HarrisGlobalPrincipalOrdinary
import Langlands.Shimura.PEL.HarrisKottwitzIntegralPrincipalRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzIntegralModelBaseChange
import Langlands.Shimura.PEL.HarrisCMOrdinaryMarkedAction

/-! # The global moduli scheme over a prime-local base -/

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

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.AbelianScheme

/-- Restriction of a relative endomorphism along a composite is the composite of the
restrictions. -/
theorem relativeEndRestrict_comp_apply {S : Scheme.{0}} (B : Langlands.AbelianScheme S)
    {T T' T'' : Over S} (a : T'' ⟶ T') (c : T' ⟶ T)
    (v : CategoryTheory.End ((Langlands.AbelianScheme.baseChange T.hom).obj B)) :
    relativeEndRestrict B (a ≫ c) v = relativeEndRestrict B a (relativeEndRestrict B c v) :=
  congrArg (fun F => F.hom v) ((relativeEndRingFunctor B).map_comp c.op a.op)

end Langlands.AbelianScheme

namespace Langlands.Shimura.CentralSimpleUnitaryData.GlobalModuli

open HarrisPolarizedWeilLevel (relativeBaseChangeComparisonIso_hom_eq_pullbackCompIso)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {T₀ : Finset (Global.FinitePlace K)}
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))
    (P : Prerequisites.{0}) {d : ℕ} (ℓ₀ : ℕ) (k : ℕ)
    (M : AffineFineModuli ((T₀ : Set (Global.FinitePlace K)).integer K) P
      (Module.finrank ℚ E * n ^ 2) d (ℓ₀ ^ k))
    (hd : 0 < d) [Fact ℓ₀.Prime] (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Lat : Submodule ℤ A) (T' : Finset Nat.Primes) (b : Fin (2 * (Module.finrank ℚ E * n ^ 2)) → A)
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))

local notation "𝔒" => D.harrisHodgePELIntegralOrder C
local notation "Glob" => GlobalModuli.scheme D C f P ℓ₀ k M hd compatibility Lat T' b
local notation "proj" => GlobalModuli.projection D C f P ℓ₀ k M hd compatibility Lat T' b
local notation "fiber" => GlobalModuli.fiberEquiv D C f P ℓ₀ k M hd compatibility Lat T' b hT' hℓ₀

omit [IsTotallyReal E] [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K] in
/-- Over a locally Noetherian base, the polarized comparison of the direct and successive
pullbacks of the universal datum intertwines relative restriction of endomorphisms with
ordinary pullback. -/
theorem universal_pullbackCompIso_intertwines {Tm : Over M.scheme.left} {S' : Scheme.{0}}
    (c : S' ⟶ Tm.left) (v : CategoryTheory.End (M.universal.pullback Tm.hom).abelian) :
    (relativeEndRestrict M.universal.abelian (Over.homMk c rfl : Over.mk (c ≫ Tm.hom) ⟶ Tm)
        v).asHom ≫ (M.universal.pullbackCompIso Tm.hom c).abelianIso.hom =
      (M.universal.pullbackCompIso Tm.hom c).abelianIso.hom ≫
        (Langlands.AbelianScheme.baseChange c).map v.asHom := by
  let m : Index (fun _ => True) := ⟨ℓ₀ ^ k, pow_pos (Fact.out : ℓ₀.Prime).pos k, trivial⟩
  have he := relativeBaseChangeComparisonIso_hom_eq_pullbackCompIso P m (a := M.universal)
    (T := Tm) c
  rw [← he]
  exact relativeEndRestrict_comparison_intertwines M.universal.abelian _ v

omit [IsScalarTower ℚ K A] in
/-- **Naturality of the points of the global moduli scheme.** The action attached by
`GlobalModuli.fiberEquiv` to the composite of a lift with a morphism of test schemes is the
restriction of the action attached to the lift. -/
theorem fiberEquiv_comp
    {T T₁ : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))}
    [IsLocallyNoetherian T.left] [IsLocallyNoetherian T₁.left] (β : T₁ ⟶ T)
    (x : T ⟶ M.scheme) (ψ : {φ : T ⟶ Glob // φ ≫ proj = x}) :
    (fiber (β ≫ x) ⟨β ≫ ψ.1, by rw [Category.assoc, ψ.2]⟩).1 =
      (relativeEndRestrict M.universal.abelian
        (Over.homMk β.left rfl : Over.mk (β ≫ x).left ⟶ Over.mk x.left)).comp (fiber x ψ).1 := by
  rw [fiberEquiv_apply_coe, fiberEquiv_apply_coe]
  have hz : (liftEquiv D C f P ℓ₀ k M hd compatibility Lat T' b (β ≫ x)
        ⟨β ≫ ψ.1, by rw [Category.assoc, ψ.2]⟩).1 =
      (Over.homMk β.left rfl : Over.mk (β ≫ x).left ⟶ Over.mk x.left) ≫
        (liftEquiv D C f P ℓ₀ k M hd compatibility Lat T' b x ψ).1 := by
    apply Over.OverMorphism.ext
    change (β ≫ ψ.1).left ≫ _ = β.left ≫ (ψ.1.left ≫ _)
    rw [Over.comp_left, Category.assoc]
  rw [hz]
  exact RingHom.ext fun v => relativeEndRestrict_comp_apply _ _ _ _

end Langlands.Shimura.CentralSimpleUnitaryData.GlobalModuli

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open HarrisKottwitzPrimeLocalTuple
open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates Langlands.PrimeLocalIntegers
open PrimeLocalBases (component componentInclusion componentHomTo)
open Langlands.AlgebraicGeometry (componentDesc componentι componentι_componentDesc
  component_hom_ext componentMap componentHomTo_ι)

private local instance {R : Type} [CommRing R] (Y : LocallyNoetherianOver R) :
    IsLocallyNoetherian Y.obj.left := Y.property

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (hOrder : Dat.order.toSubmodule =
      Submodule.span (PrimeLocalIntegers p) (D.harrisHodgePELIntegralOrder C : Set A))
    {T₀ : Finset (Global.FinitePlace K)} (hp : p ∉ primesBelow K T₀)
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))
    (hf : MvPolynomial.map ((T₀ : Set (Global.FinitePlace K)).integer K).toSubring.subtype f =
      D.integralBasisReflexDeterminant C)

attribute [local instance] withIntegralBasisReferenceLattice

variable (P : Prerequisites.{0}) {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {d : ℕ} (hd : 0 < d) (hdp : d.Coprime p)
    (hidx : (Dat.withIntegralBasis hOrder hp f hf).IsNormalizedDegreeIndex P hAway compatibility d)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (M : AffineFineModuli ((T₀ : Set (Global.FinitePlace K)).integer K) P
      (Module.finrank ℚ E * n ^ 2) d ((placePrime p v₀ : ℕ) ^ N))
    (T' : Finset Nat.Primes)
    (hT'u : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit (((placePrime p v₀ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hT'p : ∀ ℓ ∈ T', (ℓ : ℕ).Coprime p)
    (hT' : ∀ ℓ : Nat.Primes, ℓ ∉ T' → IsAuxiliaryFramePrime D C ℓ ∧ ¬ (ℓ : ℕ) ∣ d)
    (b : Fin (2 * (Module.finrank ℚ E * n ^ 2)) → A)
    (hb : b = fun i => (Module.finBasis ℤ (Dat.withIntegralBasis hOrder hp f hf).referenceLattice
      ((finCongr (Dat.withIntegralBasis hOrder hp f hf).referenceLattice_finrank).symm i) : A))

local notation "𝓡" => ((T₀ : Set (Global.FinitePlace K)).integer K)
local notation "DatI" => Dat.withIntegralBasis hOrder hp f hf
local notation "eH" => Dat.integerOrderEquivHarris hOrder hp f hf
local notation "Glob" => GlobalModuli.scheme D C f P (placePrime p v₀ : ℕ) N M hd compatibility
  (D.harrisHodgePELIntegralLattice C) T' b
local notation "proj" => GlobalModuli.projection D C f P (placePrime p v₀ : ℕ) N M hd
  compatibility (D.harrisHodgePELIntegralLattice C) T' b
local notation "fiber" => GlobalModuli.fiberEquiv D C f P (placePrime p v₀ : ℕ) N M hd
  compatibility (D.harrisHodgePELIntegralLattice C) T' b hT'u hℓ₀
local notation "res" => LocallyNoetherianOver.restrict (integerToPrimeLocal K T₀ p hp)
local notation "kI" => (⟨(placePrime p v₀ : ℕ) ^ N, pow_pos (placePrime p v₀).prop.pos N,
  (coprime_placePrime p v₀).pow_left N⟩ : Index (fun m => m.Coprime p))

/-- The principal ordinary datum over a locally Noetherian scheme `T` over `𝒪_K ⊗ ℤ_(p)`
attached to a lift `ψ` to the global moduli scheme of a map `x` to the fine moduli scheme: the
pullback of the universal datum along `x`, with the action of the integer order of
`withIntegralBasis` corresponding to the action classified by `ψ`. -/
private def globalDatumOfLift {T : PrimeLocalBases K p} (x : ((res).obj T).obj ⟶ M.scheme)
    (ψ : {φ : ((res).obj T).obj ⟶ Glob // φ ≫ proj = x}) :
    PrincipalOrdinaryDatum (DatI) P T.obj.hom hAway compatibility hdp kI where
  ordinary := M.universal.pullback x.left
  action := (fiber x ψ).1.comp (eH).toRingEquiv.toRingHom
  compatible := (Dat.exists_hasIntegralFullLevelLift_of_globalModuliCondition hOrder hp f hf P
    T.obj.hom hAway compatibility hd hdp hidx v₀ N T' hT' b hb (M.universal.pullback x.left)
    (fiber x ψ).1 (fiber x ψ).2).fst
  liftable := (Dat.exists_hasIntegralFullLevelLift_of_globalModuliCondition hOrder hp f hf P
    T.obj.hom hAway compatibility hd hdp hidx v₀ N T' hT' b hb (M.universal.pullback x.left)
    (fiber x ψ).1 (fiber x ψ).2).snd

local notation "datum" => globalDatumOfLift Dat hOrder hp f hf P hAway compatibility hd hdp hidx
  v₀ N M T' hT'u hℓ₀ hT' b hb

private def globalDatumOfMap {T : PrimeLocalBases K p} (φ : ((res).obj T).obj ⟶ Glob) :
    PrincipalOrdinaryDatum (DatI) P T.obj.hom hAway compatibility hdp kI :=
  datum (φ ≫ proj) ⟨φ, rfl⟩

local notation "datumOfMap" => globalDatumOfMap Dat hOrder hp f hf P hAway compatibility hd hdp
  hidx v₀ N M T' hT'u hℓ₀ hT' b hb

private theorem globalDatumOfMap_eq {T : PrimeLocalBases K p} (φ : ((res).obj T).obj ⟶ Glob)
    (x : ((res).obj T).obj ⟶ M.scheme) (hx : φ ≫ proj = x) :
    datumOfMap φ = datum x ⟨φ, hx⟩ := by
  subst hx
  rfl

/-- The datum attached to a lift of a composite with a morphism of test schemes is isomorphic
to the pullback of the datum attached to the lift. -/
private def globalDatumCompIso {T T₁ : PrimeLocalBases K p} (β : T₁ ⟶ T)
    (x : ((res).obj T).obj ⟶ M.scheme) (ψ : {φ : ((res).obj T).obj ⟶ Glob // φ ≫ proj = x})
    (ψ₁ : {φ : ((res).obj T₁).obj ⟶ Glob // φ ≫ proj = ((res).map β).hom ≫ x})
    (hψ : ψ₁.1 = ((res).map β).hom ≫ ψ.1) :
    (datum (((res).map β).hom ≫ x) ψ₁).Iso
      ((datum x ψ).pullbackOver β.hom.left (Over.w β.hom)) where
  polarizedIso := M.universal.pullbackCompIso x.left β.hom.left
  intertwines z := by
    obtain ⟨φ₁, hφ₁⟩ := ψ₁
    subst hψ
    have h1 := GlobalModuli.fiberEquiv_comp D C f P (placePrime p v₀ : ℕ) N M hd compatibility
      (D.harrisHodgePELIntegralLattice C) T' b hT'u hℓ₀ ((res).map β).hom x ψ
    change ((fiber (((res).map β).hom ≫ x) ⟨((res).map β).hom ≫ ψ.1, _⟩).1 (eH z)).asHom ≫ _ =
      _ ≫ (baseChangeEnd β.hom.left (M.universal.pullback x.left).abelian
        ((fiber x ψ).1 (eH z))).asHom
    rw [h1]
    exact GlobalModuli.universal_pullbackCompIso_intertwines P _ N M (Tm := Over.mk x.left)
      β.hom.left _

variable {U : TameLevel D p}
    (hU : U.subgroup =
      (Dat.withIntegralBasis hOrder hp f hf).awayPrincipalCongruence ((placePrime p v₀ : ℕ) ^ N))

local notation "connectedPull" => WithAwayLevel.connectedClassTowerPullback (DatI) P hAway
  compatibility
local notation "Xglob" => (⟨Glob, inferInstance⟩ : LocallyNoetherianOver 𝓡)

private def globalConnectedPoint {T : PrimeLocalBases K p} [ConnectedSpace T.obj.left]
    (φ : (res).obj T ⟶ Xglob) :
    WithAwayLevel.Classes (Dat := DatI) (P := P) (s := T.obj.hom) (hAway := hAway)
      (compatibility := compatibility) U :=
  Quotient.mk _ ((datumOfMap φ.hom).toHarris hU)

local notation "point" => globalConnectedPoint Dat hOrder hp f hf P hAway compatibility hd hdp
  hidx v₀ N M T' hT'u hℓ₀ hT' b hb hU

private theorem globalConnectedPoint_comp {T T₁ : PrimeLocalBases K p}
    [ConnectedSpace T.obj.left] [ConnectedSpace T₁.obj.left] (β : T₁ ⟶ T)
    (φ : (res).obj T ⟶ Xglob) :
    point ((res).map β ≫ φ) = (connectedPull β).app U (point φ) := by
  let x := φ.hom ≫ proj
  have hx : ((res).map β ≫ φ).hom ≫ proj = ((res).map β).hom ≫ x := Category.assoc _ _ _
  have e := globalDatumCompIso Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T'
    hT'u hℓ₀ hT' b hb β x ⟨φ.hom, rfl⟩ ⟨((res).map β ≫ φ).hom, hx⟩ rfl
  change Quotient.mk _ ((datumOfMap ((res).map β ≫ φ).hom).toHarris hU) =
    Quotient.mk _ (((datumOfMap φ.hom).toHarris hU).pullbackOver β.hom.left (Over.w β.hom))
  rw [globalDatumOfMap_eq Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T' hT'u
    hℓ₀ hT' b hb ((res).map β ≫ φ).hom (((res).map β).hom ≫ x) hx,
    ← PrincipalOrdinaryDatum.toHarris_pullbackOver]
  exact Quotient.sound ⟨PrincipalOrdinaryDatum.Iso.toHarris (s := T₁.obj.hom) (k := kI) hU e⟩

variable (hg : 0 < Module.finrank ℚ E * n ^ 2)
    (hLarge : (cubicProjectiveDimension (Module.finrank ℚ E * n ^ 2) d + 1) *
      (6 ^ (Module.finrank ℚ E * n ^ 2) * d * Nat.factorial (Module.finrank ℚ E * n ^ 2)) <
        (placePrime p v₀ : ℕ) ^ N)

include hg hLarge in
/-- Two lifts of the same map to the fine moduli scheme whose data are isomorphic agree. -/
private theorem globalLift_eq_of_iso {T : PrimeLocalBases K p} (x : ((res).obj T).obj ⟶ M.scheme)
    (ψ ψ' : {φ : ((res).obj T).obj ⟶ Glob // φ ≫ proj = x}) (e : (datum x ψ).Iso (datum x ψ')) :
    ψ = ψ' := by
  have hId : e.polarizedIso = PolarizedIso.refl (M.universal.pullback x.left) :=
    e.polarizedIso.eq_refl_of_cubicFieldEmbedding cubicFieldEmbedding hg hd hLarge
      (awayIndex_isUnit T.obj.hom kI)
  have hAction : (fiber x ψ).1.comp (eH).toRingEquiv.toRingHom =
      (fiber x ψ').1.comp (eH).toRingEquiv.toRingHom := by
    apply RingHom.ext
    intro z
    apply CategoryTheory.End.ext
    have h2 := e.intertwines z
    rw [hId] at h2
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at h2
    exact (Category.comp_id _).symm.trans (h2.trans (Category.id_comp _))
  have hfib : (fiber x ψ).1 = (fiber x ψ').1 := by
    rw [← Dat.comp_integerOrderEquivHarris_comp_symm hOrder hp f hf (fiber x ψ).1,
      ← Dat.comp_integerOrderEquivHarris_comp_symm hOrder hp f hf (fiber x ψ').1, hAction]
  exact (fiber x).injective (Subtype.ext hfib)

include hg hLarge in
private theorem globalConnectedPoint_injective (T : PrimeLocalBases K p)
    [ConnectedSpace T.obj.left] :
    Function.Injective (fun φ : (res).obj T ⟶ Xglob => point φ) := by
  intro φ φ' he
  have hIso : Nonempty ((datumOfMap φ.hom).Iso (datumOfMap φ'.hom)) :=
    PrincipalOrdinaryDatum.nonempty_iso_of_toHarris (k := kI) hU hd (Quotient.exact he).some
  have hx : φ.hom ≫ proj = φ'.hom ≫ proj :=
    (M.classifies ((res).obj T).obj).injective (Datum.classOf_eq hIso.some.polarizedIso)
  let x := φ'.hom ≫ proj
  rw [globalDatumOfMap_eq Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T' hT'u
      hℓ₀ hT' b hb φ.hom x hx,
    globalDatumOfMap_eq Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T' hT'u
      hℓ₀ hT' b hb φ'.hom x rfl] at hIso
  have hψ := globalLift_eq_of_iso Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T'
    hT'u hℓ₀ hT' b hb hg hLarge x ⟨φ.hom, hx⟩ ⟨φ'.hom, rfl⟩ hIso.some
  exact ObjectProperty.hom_ext _ (congrArg Subtype.val hψ)

include hT'p in
/-- Every principal ordinary datum over `T` is isomorphic to the datum attached to a lift of
some map to the fine moduli scheme. -/
private theorem exists_globalLift_iso {T : PrimeLocalBases K p}
    (y : PrincipalOrdinaryDatum (DatI) P T.obj.hom hAway compatibility hdp kI) :
    ∃ (x : ((res).obj T).obj ⟶ M.scheme) (ψ : {φ : ((res).obj T).obj ⟶ Glob // φ ≫ proj = x}),
      Nonempty (y.Iso (datum x ψ)) := by
  obtain ⟨x, hx⟩ := (M.classifies ((res).obj T).obj).surjective y.ordinary.classOf
  obtain ⟨j⟩ := Quotient.exact hx.symm
  let w := y.transport j
  have hc := Dat.globalModuliCondition_of_hasIntegralFullLevelLift hOrder hp f hf P T.obj.hom
    hAway compatibility hdp v₀ N T' hT'p b hb (M.universal.pullback x.left) w.action
    w.compatible w.liftable
  let ψ := (fiber x).symm ⟨w.action.comp (eH).symm.toRingEquiv.toRingHom, hc⟩
  have hfib : (fiber x ψ).1 = w.action.comp (eH).symm.toRingEquiv.toRingHom :=
    congrArg Subtype.val ((fiber x).apply_symm_apply ⟨_, hc⟩)
  have hAct : (fiber x ψ).1.comp (eH).toRingEquiv.toRingHom = w.action := by
    rw [hfib]
    exact Dat.comp_integerOrderEquivHarris_symm_comp hOrder hp f hf w.action
  refine ⟨x, ψ, ⟨⟨j, fun c => ?_⟩⟩⟩
  change _ = _ ≫ (((fiber x ψ).1.comp (eH).toRingEquiv.toRingHom) c).asHom
  rw [hAct]
  exact (y.transportIso j).intertwines c

include hT'p in
private theorem globalConnectedPoint_surjective (T : PrimeLocalBases K p)
    [ConnectedSpace T.obj.left] :
    Function.Surjective (fun φ : (res).obj T ⟶ Xglob => point φ) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro z
  obtain ⟨y, ⟨e⟩⟩ := PrincipalOrdinaryDatum.exists_toHarris_iso (hp := hdp) (k := kI) hU hidx z
  obtain ⟨x, ψ, ⟨e₀⟩⟩ := exists_globalLift_iso Dat hOrder hp f hf P hAway compatibility hd hdp
    hidx v₀ N M T' hT'u hℓ₀ hT'p hT' b hb y
  let φ : (res).obj T ⟶ Xglob := ObjectProperty.homMk ψ.1
  refine ⟨φ, ?_⟩
  change Quotient.mk _ ((datumOfMap φ.hom).toHarris hU) = Quotient.mk _ z
  rw [globalDatumOfMap_eq Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T' hT'u
    hℓ₀ hT' b hb φ.hom x ψ.2]
  exact Quotient.sound ⟨(PrincipalOrdinaryDatum.Iso.toHarris (s := T.obj.hom) (k := kI) hU
    e₀).symm.trans e⟩

local notation "F" => integralLevelFunctor (DatI) P hAway compatibility U

private def globalPointOfMap (T : PrimeLocalBases K p) (φ : (res).obj T ⟶ Xglob) :
    (F).obj (op T) :=
  fun c => point ((res).map (componentInclusion T c) ≫ φ)

local notation "pointAt" => globalPointOfMap Dat hOrder hp f hf P hAway compatibility hd hdp
  hidx v₀ N M T' hT'u hℓ₀ hT' b hb hU

private theorem globalPointOfMap_comp {T T₁ : PrimeLocalBases K p} (β : T₁ ⟶ T)
    (φ : (res).obj T ⟶ Xglob) :
    pointAt T₁ ((res).map β ≫ φ) = (F).map β.op (pointAt T φ) := by
  funext c
  let e := componentMap β.hom.left c
  let β₀ := componentHomTo β c e rfl
  have hι : β₀ ≫ componentInclusion T e = componentInclusion T₁ c ≫ β := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact componentHomTo_ι β.hom.left c e rfl
  have hm : (res).map (componentInclusion T₁ c) ≫ (res).map β ≫ φ =
      (res).map β₀ ≫ (res).map (componentInclusion T e) ≫ φ := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hι]
  calc
    pointAt T₁ ((res).map β ≫ φ) c =
        point ((res).map β₀ ≫ ((res).map (componentInclusion T e) ≫ φ)) :=
      congrArg (fun a => point a) hm
    _ = (connectedPull β₀).app U (pointAt T φ e) :=
      globalConnectedPoint_comp Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T'
        hT'u hℓ₀ hT' b hb hU β₀ _
    _ = (F).map β.op (pointAt T φ) c :=
      (WithAwayLevel.classTowerPullback_app_eq (DatI) P hAway compatibility β U
        (pointAt T φ) c e rfl).symm

include hg hLarge hT'p in
private theorem globalPointOfMap_bijective (T : PrimeLocalBases K p) :
    Function.Bijective (pointAt T) := by
  constructor
  · intro φ φ' he
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply component_hom_ext T.obj.left
    intro c
    have hc : point ((res).map (componentInclusion T c) ≫ φ) =
        point ((res).map (componentInclusion T c) ≫ φ') :=
      congrFun he c
    have hm := globalConnectedPoint_injective Dat hOrder hp f hf P hAway compatibility hd hdp
      hidx v₀ N M T' hT'u hℓ₀ hT' b hb hU hg hLarge (component T c) hc
    exact congrArg (fun a => a.hom.left) hm
  · intro y
    have hq (c : _root_.ConnectedComponents T.obj.left) :=
      globalConnectedPoint_surjective Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M
        T' hT'u hℓ₀ hT'p hT' b hb hU (component T c) (y c)
    choose q hq using hq
    let f₀ := componentDesc T.obj.left (fun c => (q c).hom.left)
    have hf₀ : f₀ ≫ (Glob).hom = ((res).obj T).obj.hom := by
      apply component_hom_ext T.obj.left
      intro c
      calc
        componentι T.obj.left c ≫ (f₀ ≫ (Glob).hom) =
            (componentι T.obj.left c ≫ f₀) ≫ (Glob).hom := (Category.assoc _ _ _).symm
        _ = (q c).hom.left ≫ (Glob).hom := congrArg (fun a => a ≫ (Glob).hom)
            (componentι_componentDesc T.obj.left _ c)
        _ = componentι T.obj.left c ≫ ((res).obj T).obj.hom :=
            (Over.w (q c).hom).trans (Category.assoc _ _ _)
    let φ : (res).obj T ⟶ Xglob := ObjectProperty.homMk (Over.homMk f₀ hf₀)
    refine ⟨φ, ?_⟩
    funext c
    have hc : (res).map (componentInclusion T c) ≫ φ = q c := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact componentι_componentDesc T.obj.left _ c
    exact (congrArg (fun a => point a) hc).trans (hq c)

/-- **The global moduli scheme over a prime-local base.** Let `p` be a prime not below `T₀`.
Restricted to locally Noetherian schemes over `𝒪_K ⊗ ℤ_(p)`, the functor of points of the global
moduli scheme is isomorphic to the integral Harris moduli functor of `withIntegralBasis` at the
tame level `U` whose subgroup is the principal congruence subgroup of level `ℓ₀ ^ N`, where `ℓ₀`
is the prime below a retained place `v₀`, provided that `ℓ₀ ^ N` exceeds the rigidity bound,
`d` is prime to `p` and a normalized degree index of `withIntegralBasis`, the primes of `T'` are
prime to `p`, every prime outside `T'` is an auxiliary frame prime not dividing `d`, and `b` is
the reference basis of the integral Harris lattice. -/
def globalPrimeLocalLevelFunctorIso :
    (res).op ⋙ uliftYoneda.{1}.obj Xglob ≅ integralLevelFunctor (DatI) P hAway compatibility U :=
  NatIso.ofComponents (fun T => (Equiv.ulift.trans (Equiv.ofBijective
    (pointAt T.unop) (globalPointOfMap_bijective Dat hOrder hp f hf P hAway compatibility hd hdp
      hidx v₀ N M T' hT'u hℓ₀ hT'p hT' b hb hU hg hLarge T.unop))).toIso) (by
    intro T T₁ β
    ext φ
    exact globalPointOfMap_comp Dat hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M T'
      hT'u hℓ₀ hT' b hb hU β.unop φ.down)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
