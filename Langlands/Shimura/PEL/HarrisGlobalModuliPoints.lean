import Langlands.Shimura.PEL.HarrisGlobalModuliScheme
import Langlands.Shimura.PEL.PrimeWeilFrameIso

/-! # Points of the global Harris moduli scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.AlgebraicGeometry

/-- A scheme over `Spec R` inherits every unit of `R` among the natural numbers. -/
theorem isUnit_natCast_of_over {R : Type} [CommRing R] {Y : Scheme.{0}}
    (s : Y ⟶ Spec (CommRingCat.of R)) {m : ℕ} (h : IsUnit (m : R)) :
    IsUnit ((m : ℕ) : Γ(Y, ⊤)) := by
  have h' := (h.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).map s.appTop.hom
  simpa only [map_natCast] using h'

/-- A set lies in a finite infimum of clopen sets exactly when it lies in each of them. -/
theorem subset_coe_finset_inf_clopens {X : Type*} [TopologicalSpace X] {I : Type*}
    (s : Finset I) (F : I → Clopens X) (U : Set X) :
    U ⊆ (s.inf F : Clopens X) ↔ ∀ i ∈ s, U ⊆ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.inf_insert, Clopens.coe_inf, Set.subset_inter_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

end Langlands.AlgebraicGeometry

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable {P : Prerequisites.{0}} {S : Scheme.{0}} {g d n : ℕ}

/-- Pulling back a section tuple directly to `T'` and transporting along the canonical
direct-to-successive comparison gives the successive pullback through `T`. -/
theorem mapTuple_relativeBaseChangeComparisonIso {A : AbelianScheme S} {T T' : Over S}
    (z : T' ⟶ T) (v : SectionTuple A g n) :
    mapTuple (relativeBaseChangeComparisonIso A z).hom (pullbackTuple T'.hom v) =
      pullbackTuple z.left (pullbackTuple T.hom v) := by
  obtain ⟨X, b, rfl⟩ := Over.mk_surjective T
  obtain ⟨Y, e, rfl⟩ := Over.mk_surjective T'
  obtain ⟨c, hc, rfl⟩ := Over.homMk_surjective z
  change Y ⟶ X at c
  change c ≫ b = e at hc
  subst e
  rw [relativeBaseChangeComparisonIso_homMk]
  exact pullbackTuple_comp b c v

/-- The direct pullback of a polarization to `T'` agrees, through the canonical
direct-to-successive comparison, with its successive pullback through `T`. -/
theorem DualWitness.pullbackMap_relativeBaseChangeComparisonIso {A : AbelianScheme S}
    (W : DualWitness A) (lam : A ⟶ W.dual P) {T T' : Over S} (z : T' ⟶ T)
    (WT : DualWitness ((baseChange T.hom).obj A))
    (WD : DualWitness ((baseChange T'.hom).obj A))
    (WS : DualWitness ((baseChange z.left).obj ((baseChange T.hom).obj A))) :
    W.pullbackMap P T'.hom WD lam =
      (relativeBaseChangeComparisonIso A z).hom ≫
        WT.pullbackMap P z.left WS (W.pullbackMap P T.hom WT lam) ≫
          WD.map P WS (relativeBaseChangeComparisonIso A z).hom := by
  obtain ⟨X, b, rfl⟩ := Over.mk_surjective T
  obtain ⟨Y, e, rfl⟩ := Over.mk_surjective T'
  obtain ⟨c, hc, rfl⟩ := Over.homMk_surjective z
  change Y ⟶ X at c
  change c ≫ b = e at hc
  subst e
  rw [relativeBaseChangeComparisonIso_homMk]
  exact W.pullbackMap_comp P b c WT WD WS lam

/-- For a morphism `z : T' ⟶ T` over `S`, the direct pullback of a datum to `T'` is
polarized-isomorphic to its successive pullback through `T`. -/
def Datum.relativePullbackIso (a : Datum P S g d n) {T T' : Over S} (z : T' ⟶ T) :
    PolarizedIso (a.pullback T'.hom) ((a.pullback T.hom).pullback z.left) where
  abelianIso := relativeBaseChangeComparisonIso a.abelian z
  polarization_eq := a.dualWitness.pullbackMap_relativeBaseChangeComparisonIso a.polarization z
    (a.dualWitness.pullback P T.hom) (a.dualWitness.pullback P T'.hom)
    ((a.dualWitness.pullback P T.hom).pullback P z.left)
  level_eq i := congrFun (mapTuple_relativeBaseChangeComparisonIso z a.level.sections) i

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀))
    {T₀ : Finset (Global.FinitePlace K)}
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))

local notation "𝔒" => D.harrisHodgePELIntegralOrder C
local notation "𝓡" => ((T₀ : Set (Global.FinitePlace K)).integer K)

section Conditions

variable (P : Prerequisites.{0}) {g d : ℕ} (ℓ₀ : ℕ) [Fact ℓ₀.Prime] (k : ℕ)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Lat : Submodule ℤ A) (T' : Finset Nat.Primes) (b : Fin (2 * g) → A)
    {S : Scheme.{0}} [QuasiSeparatedSpace S]

/-- The lift conditions of the global moduli problem on a polarized datum of full level
`ℓ₀ ^ k` with an action of the Harris order: at every geometric point, an integral prime-adic
Weil frame for `Lat` at every prime of `T'`, and an integral `ℓ₀`-adic one that reduces modulo
`ℓ₀ ^ k` to the level sections at the vectors `b`. -/
def GlobalFrameCondition (X : Datum P S g d (ℓ₀ ^ k))
    (α : 𝔒 →+* CategoryTheory.End X.abelian) : Prop :=
  (∀ ℓ ∈ T', ∀ a : HarrisGeometricPoint S,
    haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
    HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
      X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility ℓ
      (Rationalization.ofHom X.polarization) A (D.harrisHodgePELRationalAction C X.abelian α) A
      (D.harrisHodgePELForm C) Lat a) ∧
    ∀ a : HarrisGeometricPoint S,
      HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
        X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation
        compatibility ℓ₀ (Rationalization.ofHom X.polarization) A
        (D.harrisHodgePELRationalAction C X.abelian α) A (D.harrisHodgePELForm C) Lat k b
        X.level.sections a

/-- The lift conditions are invariant under polarized isomorphisms intertwining the actions. -/
theorem globalFrameCondition_iso {X X' : Datum P S g d (ℓ₀ ^ k)} (e : PolarizedIso X' X)
    (α : 𝔒 →+* CategoryTheory.End X.abelian) (α' : 𝔒 →+* CategoryTheory.End X'.abelian)
    (hα : ∀ x, (α' x).asHom ≫ e.abelianIso.hom = e.abelianIso.hom ≫ (α x).asHom) :
    D.GlobalFrameCondition C P ℓ₀ k compatibility Lat T' b X' α' ↔
      D.GlobalFrameCondition C P ℓ₀ k compatibility Lat T' b X α := by
  have hi : ∀ y, (D.harrisHodgePELRationalAction C X'.abelian α' y).asHom ≫
      Rationalization.inclusion.map e.abelianIso.hom =
      Rationalization.inclusion.map e.abelianIso.hom ≫
        (D.harrisHodgePELRationalAction C X.abelian α y).asHom :=
    fun y => integralActionRationalExtension_intertwines (D.harrisHodgePELIntegralBasis C)
      α' α e.abelianIso.hom hα y
  have hw : mapTuple e.abelianIso.hom X'.level.sections = X.level.sections :=
    funext e.level_eq
  refine and_congr (forall₂_congr fun ℓ _ => forall_congr' fun a => ?_)
    (forall_congr' fun a => ?_)
  · have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
    exact hasIntegralPrimeFrame_iso_iff P X.dualWitness X'.dualWitness e.abelianIso
      compatibility ℓ X.polarization X'.polarization A _ _ A (D.harrisHodgePELForm C)
      e.polarization_eq hi Lat a
  · exact hasIntegralPrimeFrameReducingTo_iso_iff P X.dualWitness X'.dualWitness e.abelianIso
      compatibility ℓ₀ X.polarization X'.polarization A _ _ A (D.harrisHodgePELForm C)
      e.polarization_eq hi Lat k b X'.level.sections X.level.sections hw a

/-- The conditions of the global moduli problem on a polarized datum with an action of the
Harris order over a scheme over the `T₀`-integers: Rosati compatibility, the determinant
condition for `f`, and the lift conditions. -/
def GlobalModuliCondition
    (s : S ⟶ Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))
    (X : Datum P S g d (ℓ₀ ^ k)) (α : 𝔒 →+* CategoryTheory.End X.abelian) : Prop :=
  D.GlobalCompatibleAction C f s P X.dualWitness X.polarization α ∧
    D.GlobalFrameCondition C P ℓ₀ k compatibility Lat T' b X α

/-- The conditions of the global moduli problem are invariant under polarized isomorphisms
intertwining the actions. -/
theorem globalModuliCondition_iso
    (s : S ⟶ Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))
    {X X' : Datum P S g d (ℓ₀ ^ k)} (e : PolarizedIso X' X)
    (α : 𝔒 →+* CategoryTheory.End X.abelian) (α' : 𝔒 →+* CategoryTheory.End X'.abelian)
    (hα : ∀ x, (α' x).asHom ≫ e.abelianIso.hom = e.abelianIso.hom ≫ (α x).asHom) :
    D.GlobalModuliCondition C f P ℓ₀ k compatibility Lat T' b s X' α' ↔
      D.GlobalModuliCondition C f P ℓ₀ k compatibility Lat T' b s X α :=
  and_congr
    (D.globalCompatibleAction_iso C f s P X.dualWitness X.polarization α X'.dualWitness
      X'.polarization α' e.abelianIso hα e.polarization_eq)
    (D.globalFrameCondition_iso C P ℓ₀ k compatibility Lat T' b e α α' hα)

end Conditions

namespace GlobalModuli

variable (P : Prerequisites.{0}) {g d : ℕ} (ℓ₀ : ℕ) (k : ℕ)
    (M : AffineFineModuli ((T₀ : Set (Global.FinitePlace K)).integer K) P g d (ℓ₀ ^ k))
    (hd : 0 < d)
    [Fact ℓ₀.Prime] (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Lat : Submodule ℤ A)
    (T' : Finset Nat.Primes) (b : Fin (2 * g) → A)

/-- A morphism to the compatible action scheme lands in the lift locus exactly when the
pulled-back datum with the pulled-back universal action satisfies the lift conditions, provided
`ℓ₀` and the primes of `T'` are units in the `T₀`-integers. -/
theorem range_subset_liftLocus_iff
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    {Y : Scheme.{0}} [QuasiSeparatedSpace Y] (y : Y ⟶ (actionScheme D C f P ℓ₀ k M hd).left) :
    Set.range y ⊆ liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b ↔
      D.GlobalFrameCondition C P ℓ₀ k compatibility Lat T' b
        ((actionDatum D C f P ℓ₀ k M hd).pullback y)
        (baseChangeOrderAction y _ (universalAction D C f P ℓ₀ k M hd)) := by
  have hu : ∀ q : ℕ, IsUnit ((q : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K) →
      ∀ m : ℕ, IsUnit ((q ^ m : ℕ) : Γ((actionScheme D C f P ℓ₀ k M hd).left, ⊤)) :=
    fun q hq m => Langlands.AlgebraicGeometry.isUnit_natCast_of_over
      ((actionScheme D C f P ℓ₀ k M hd).hom ≫ M.scheme.hom)
      (by rw [Nat.cast_pow]; exact hq.pow m)
  have hrat : D.harrisHodgePELRationalAction C
      ((actionDatum D C f P ℓ₀ k M hd).pullback y).abelian
      (baseChangeOrderAction y _ (universalAction D C f P ℓ₀ k M hd)) =
      (rationalBaseChangeEnd y (actionDatum D C f P ℓ₀ k M hd).abelian).comp
        (universalRationalAction D C f P ℓ₀ k M hd) :=
    D.harrisHodgePELRationalAction_baseChange C y
      (actionDatum D C f P ℓ₀ k M hd).abelian (universalAction D C f P ℓ₀ k M hd)
  rw [GlobalFrameCondition, hrat, liftLocus, Clopens.coe_inf, Set.subset_inter_iff,
    Langlands.AlgebraicGeometry.subset_coe_finset_inf_clopens]
  refine and_congr (forall₂_congr fun ℓ hℓ => ?_) ?_
  · have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
    exact range_subset_primeFrameLiftLocus_iff P (actionDatum D C f P ℓ₀ k M hd).dualWitness
      compatibility ℓ (actionDatum D C f P ℓ₀ k M hd).polarization A
      (universalRationalAction D C f P ℓ₀ k M hd) A (D.harrisHodgePELForm C) (hu ℓ (hT' ℓ hℓ))
      Lat y ((actionDatum D C f P ℓ₀ k M hd).dualWitness.pullback P y)
  · exact range_subset_primeFrameReducingLiftLocus_iff P
      (actionDatum D C f P ℓ₀ k M hd).dualWitness compatibility ℓ₀
      (actionDatum D C f P ℓ₀ k M hd).polarization A
      (universalRationalAction D C f P ℓ₀ k M hd) A (D.harrisHodgePELForm C) (hu ℓ₀ hℓ₀) Lat k b
      (actionDatum D C f P ℓ₀ k M hd).level.sections y
      ((actionDatum D C f P ℓ₀ k M hd).dualWitness.pullback P y)

/-- The structure map of the global moduli scheme to the fine moduli scheme. -/
def projection : scheme D C f P ℓ₀ k M hd compatibility Lat T' b ⟶ M.scheme :=
  Over.homMk (Scheme.Opens.ι (liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b).toOpens ≫
    (actionScheme D C f P ℓ₀ k M hd).hom) (Category.assoc _ _ _)

/-- A map `x` to the fine moduli scheme from a locally Noetherian scheme, as a locally
Noetherian test scheme over the fine moduli scheme. -/
abbrev pointTest {T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))}
    [IsLocallyNoetherian T.left] (x : T ⟶ M.scheme) :
    ObjectProperty.FullSubcategory (fun U : Over M.scheme.left => IsLocallyNoetherian U.left) :=
  ⟨Over.mk x.left, inferInstanceAs (IsLocallyNoetherian T.left)⟩

omit [Fact ℓ₀.Prime] in
/-- Over a map `x` to the fine moduli scheme, the actions classified by maps to the
compatible action scheme are the restrictions of the universal action. -/
theorem globalRelativeActionLocusHomEquiv_pointTest
    {T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))}
    [IsLocallyNoetherian T.left] (x : T ⟶ M.scheme)
    (z : Over.mk x.left ⟶ actionScheme D C f P ℓ₀ k M hd) :
    (D.globalRelativeActionLocusHomEquiv C f M.scheme.hom P M.universal.dualWitness
      M.universal.polarization (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
      (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
        (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)
      (pointTest P ℓ₀ k M x) z).val =
      (relativeEndRestrict M.universal.abelian z).comp (universalAction D C f P ℓ₀ k M hd) := by
  have h := D.globalRelativeActionLocusHomEquiv_comp C f M.scheme.hom P M.universal.dualWitness
    M.universal.polarization (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
      (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)
    (pointTest P ℓ₀ k M x) (T' := actionTest D C f P ℓ₀ k M hd) (ObjectProperty.homMk z) (𝟙 _)
  rw [Category.comp_id] at h
  exact h

/-- Over a map `x` to the fine moduli scheme, a map to the compatible action scheme lands in
the lift locus exactly when its classified action satisfies the lift conditions on the pullback
of the universal datum along `x`. -/
theorem range_subset_liftLocus_iff_pointTest
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    {T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))}
    [IsLocallyNoetherian T.left] (x : T ⟶ M.scheme)
    (z : Over.mk x.left ⟶ actionScheme D C f P ℓ₀ k M hd) :
    Set.range z.left ⊆ liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b ↔
      D.GlobalFrameCondition C P ℓ₀ k compatibility Lat T' b (M.universal.pullback x.left)
        (D.globalRelativeActionLocusHomEquiv C f M.scheme.hom P M.universal.dualWitness
          M.universal.polarization (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
          (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
            (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)
          (pointTest P ℓ₀ k M x) z).val := by
  have : QuasiSeparatedSpace (Over.mk x.left).left := inferInstanceAs (QuasiSeparatedSpace T.left)
  rw [range_subset_liftLocus_iff D C f P ℓ₀ k M hd compatibility Lat T' b hT' hℓ₀ z.left,
    globalRelativeActionLocusHomEquiv_pointTest]
  refine (D.globalFrameCondition_iso C P ℓ₀ k compatibility Lat T' b
    (M.universal.relativePullbackIso z) _ _ ?_).symm
  intro y
  exact relativeEndRestrict_comparison_intertwines M.universal.abelian z
    (universalAction D C f P ℓ₀ k M hd y)

/-- Over a fixed map `x` to the fine moduli scheme, the lifts of `x` to the global moduli scheme
are the maps over `x` to the compatible action scheme landing in the lift locus. -/
def liftEquiv
    {T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))}
    (x : T ⟶ M.scheme) :
    {φ : T ⟶ scheme D C f P ℓ₀ k M hd compatibility Lat T' b //
        φ ≫ projection D C f P ℓ₀ k M hd compatibility Lat T' b = x} ≃
      {z : Over.mk x.left ⟶ actionScheme D C f P ℓ₀ k M hd //
        Set.range z.left ⊆ liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b} where
  toFun φ := ⟨Over.homMk
    (φ.1.left ≫ Scheme.Opens.ι (liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b).toOpens)
    ((Category.assoc _ _ _).trans (congrArg Over.Hom.left φ.2)), by
    rintro _ ⟨t, rfl⟩
    exact (Scheme.Opens.range_ι _).le ⟨φ.1.left t, rfl⟩⟩
  invFun z := ⟨Over.homMk
    (IsOpenImmersion.lift
      (Scheme.Opens.ι (liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b).toOpens)
      z.1.left (fun p hp => (Scheme.Opens.range_ι
        (liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b).toOpens).ge (z.2 hp)))
    (by
      change _ ≫ Scheme.Opens.ι _ ≫ _ ≫ _ = T.hom
      rw [IsOpenImmersion.lift_fac_assoc, ← Over.w x]
      exact congrArg (· ≫ M.scheme.hom) (Over.w z.1)), by
    apply Over.OverMorphism.ext
    change IsOpenImmersion.lift _ _ _ ≫ Scheme.Opens.ι _ ≫ _ = x.left
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w z.1⟩
  left_inv φ := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact (IsOpenImmersion.lift_uniq _ _ _ φ.1.left rfl).symm
  right_inv z := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac _ _ _

/-- Over a fixed map `x` from a locally Noetherian scheme to the fine moduli scheme, the lifts
of `x` to the global moduli scheme are the actions of the Harris order on the pullback of the
universal datum along `x` satisfying the conditions of the global moduli problem. -/
def fiberEquiv
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    {T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))}
    [IsLocallyNoetherian T.left] (x : T ⟶ M.scheme) :
    {φ : T ⟶ scheme D C f P ℓ₀ k M hd compatibility Lat T' b //
        φ ≫ projection D C f P ℓ₀ k M hd compatibility Lat T' b = x} ≃
      {α : 𝔒 →+* CategoryTheory.End (M.universal.pullback x.left).abelian //
        D.GlobalModuliCondition C f P ℓ₀ k compatibility Lat T' b T.hom
          (M.universal.pullback x.left) α} :=
  ((liftEquiv D C f P ℓ₀ k M hd compatibility Lat T' b x).trans
    ((D.globalRelativeActionLocusHomEquiv C f M.scheme.hom P M.universal.dualWitness
      M.universal.polarization (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
      (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
        (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)
      (pointTest P ℓ₀ k M x)).subtypeEquiv
    (fun z => range_subset_liftLocus_iff_pointTest D C f P ℓ₀ k M hd compatibility Lat T' b
      hT' hℓ₀ x z))).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans (Equiv.subtypeEquivRight (fun α => by
      change (D.GlobalCompatibleAction C f (x.left ≫ M.scheme.hom) P _ _ α ∧ _) ↔
        (D.GlobalCompatibleAction C f T.hom P _ _ α ∧ _)
      rw [Over.w x]
      exact Iff.rfl)))

/-- The action attached by `fiberEquiv` to a lift `φ` of `x` is the restriction of the universal
action along the composite of `φ` with the inclusion of the lift locus. -/
theorem fiberEquiv_apply_coe
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    {T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))}
    [IsLocallyNoetherian T.left] (x : T ⟶ M.scheme)
    (φ : {φ : T ⟶ scheme D C f P ℓ₀ k M hd compatibility Lat T' b //
        φ ≫ projection D C f P ℓ₀ k M hd compatibility Lat T' b = x}) :
    (fiberEquiv D C f P ℓ₀ k M hd compatibility Lat T' b hT' hℓ₀ x φ).1 =
      (relativeEndRestrict M.universal.abelian
        (liftEquiv D C f P ℓ₀ k M hd compatibility Lat T' b x φ).1).comp
        (universalAction D C f P ℓ₀ k M hd) :=
  globalRelativeActionLocusHomEquiv_pointTest D C f P ℓ₀ k M hd x
    (liftEquiv D C f P ℓ₀ k M hd compatibility Lat T' b x φ).1

/-- **Points of the global moduli scheme.** For a locally Noetherian scheme `T` over the
`T₀`-integers, maps from `T` to the global moduli scheme correspond to pairs of a map `x` from
`T` to the fine moduli scheme and an action of the Harris order on the pullback of the universal
datum along `x` satisfying the conditions of the global moduli problem. -/
def homEquiv
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K))))
    [IsLocallyNoetherian T.left] :
    (T ⟶ scheme D C f P ℓ₀ k M hd compatibility Lat T' b) ≃
      Σ x : T ⟶ M.scheme,
        {α : 𝔒 →+* CategoryTheory.End (M.universal.pullback x.left).abelian //
          D.GlobalModuliCondition C f P ℓ₀ k compatibility Lat T' b T.hom
            (M.universal.pullback x.left) α} :=
  (Equiv.sigmaFiberEquiv
    (fun φ : T ⟶ scheme D C f P ℓ₀ k M hd compatibility Lat T' b =>
      φ ≫ projection D C f P ℓ₀ k M hd compatibility Lat T' b)).symm.trans
    (Equiv.sigmaCongrRight fun x =>
      fiberEquiv D C f P ℓ₀ k M hd compatibility Lat T' b hT' hℓ₀ x)

/-- The first component of `homEquiv` is composition with the projection. -/
theorem homEquiv_fst
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K))))
    [IsLocallyNoetherian T.left] (φ : T ⟶ scheme D C f P ℓ₀ k M hd compatibility Lat T' b) :
    (homEquiv D C f P ℓ₀ k M hd compatibility Lat T' b hT' hℓ₀ T φ).1 =
      φ ≫ projection D C f P ℓ₀ k M hd compatibility Lat T' b :=
  rfl

/-- The action component of `homEquiv` is the restriction of the universal action along the
composite of `φ` with the inclusion of the lift locus. -/
theorem homEquiv_snd
    (hT' : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (hℓ₀ : IsUnit ((ℓ₀ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K))
    (T : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K))))
    [IsLocallyNoetherian T.left] (φ : T ⟶ scheme D C f P ℓ₀ k M hd compatibility Lat T' b) :
    (homEquiv D C f P ℓ₀ k M hd compatibility Lat T' b hT' hℓ₀ T φ).2.1 =
      (relativeEndRestrict M.universal.abelian
        (liftEquiv D C f P ℓ₀ k M hd compatibility Lat T' b
          (φ ≫ projection D C f P ℓ₀ k M hd compatibility Lat T' b) ⟨φ, rfl⟩).1).comp
        (universalAction D C f P ℓ₀ k M hd) :=
  fiberEquiv_apply_coe D C f P ℓ₀ k M hd compatibility Lat T' b hT' hℓ₀
    (φ ≫ projection D C f P ℓ₀ k M hd compatibility Lat T' b) ⟨φ, rfl⟩

end GlobalModuli

end Langlands.Shimura.CentralSimpleUnitaryData
