import Langlands.Shimura.PEL.HarrisGlobalActionLocusBaseChange
import Langlands.Shimura.PEL.PrimeWeilFrameLiftLocus
import Langlands.Shimura.PEL.HarrisIntegralOrderActions
import Langlands.AbelianScheme.PolarizedFiniteLevel.FineModuliAffineBaseChange
import Langlands.Global.AdelicSIntegersNoetherianProof

/-! # The global Harris moduli scheme over the `T₀`-integers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Global

/-- The ring of `T₀`-integers of a number field is Noetherian. -/
instance integer_isNoetherianRing {K : Type} [Field K] [NumberField K]
    (T₀ : Finset (FinitePlace K)) :
    IsNoetherianRing ((T₀ : Set (FinitePlace K)).integer K) :=
  (adelicSIntegersNoetherian.2 K T₀).1

end Langlands.Global

namespace Langlands.AlgebraicGeometry

/-- An open subscheme whose underlying set is also closed is quasi-compact over the ambient
scheme. -/
theorem quasiCompact_clopens_ι {Y : Scheme.{0}} (U : Clopens Y) :
    QuasiCompact (Scheme.Opens.ι U.toOpens) := by
  constructor
  intro V _ hV
  have hemb : Topology.IsClosedEmbedding (Scheme.Opens.ι U.toOpens) :=
    ⟨(Scheme.Opens.ι U.toOpens).isOpenEmbedding.isEmbedding, by
      rw [Scheme.Opens.range_ι]
      exact U.isClopen.1⟩
  exact hemb.isProperMap.isCompact_preimage hV

end Langlands.AlgebraicGeometry

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
  (primeFrameLiftLocus primeFrameReducingLiftLocus)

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

namespace GlobalModuli

variable (P : Prerequisites.{0}) {g d : ℕ} (ℓ₀ : ℕ) (k : ℕ)
    (M : AffineFineModuli ((T₀ : Set (Global.FinitePlace K)).integer K) P g d (ℓ₀ ^ k))
    (hd : 0 < d)

/-- The compatible action scheme over the fine moduli scheme: it classifies actions of the
Harris order on the universal abelian scheme compatible with the involution and the universal
polarization and satisfying the determinant condition for `f`, built on the cubic-graph
representation of the relative endomorphisms. -/
def actionScheme : Over M.scheme.left :=
  D.globalRelativeActionLocus C f M.scheme.hom P M.universal.dualWitness M.universal.polarization
    (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
      (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)

instance actionScheme_isLocallyNoetherian :
    IsLocallyNoetherian (actionScheme D C f P ℓ₀ k M hd).left :=
  inferInstanceAs (IsLocallyNoetherian (D.globalRelativeActionLocus C f M.scheme.hom P
    M.universal.dualWitness M.universal.polarization
    (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
      (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)).left)

instance actionScheme_locallyOfFiniteType :
    LocallyOfFiniteType (actionScheme D C f P ℓ₀ k M hd).hom :=
  inferInstanceAs (LocallyOfFiniteType (D.globalRelativeActionLocus C f M.scheme.hom P
    M.universal.dualWitness M.universal.polarization
    (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
      (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)).hom)

instance actionScheme_quasiCompact : QuasiCompact (actionScheme D C f P ℓ₀ k M hd).hom :=
  D.quasiCompact_globalRelativeActionLocus_cubic C f M.scheme.hom P M.universal hd

/-- The universal polarized full-level datum pulled back to the compatible action scheme. -/
abbrev actionDatum : Datum P (actionScheme D C f P ℓ₀ k M hd).left g d (ℓ₀ ^ k) :=
  M.universal.pullback (actionScheme D C f P ℓ₀ k M hd).hom

/-- The compatible action scheme as a locally Noetherian test over the fine moduli scheme. -/
abbrev actionTest : ObjectProperty.FullSubcategory
    (fun T : Over M.scheme.left => IsLocallyNoetherian T.left) :=
  ⟨actionScheme D C f P ℓ₀ k M hd, inferInstance⟩

/-- The universal action of the Harris order on the abelian scheme of `actionDatum`. -/
def universalAction : 𝔒 →+* CategoryTheory.End (actionDatum D C f P ℓ₀ k M hd).abelian :=
  (D.globalRelativeActionLocusHomEquiv C f M.scheme.hom P M.universal.dualWitness
    M.universal.polarization (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
      (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)
    (actionTest D C f P ℓ₀ k M hd) (𝟙 _)).val

/-- The universal action satisfies the two conditions of the moduli problem. -/
theorem universalAction_compatible :
    D.GlobalCompatibleAction C f ((actionScheme D C f P ℓ₀ k M hd).hom ≫ M.scheme.hom) P
      (actionDatum D C f P ℓ₀ k M hd).dualWitness (actionDatum D C f P ℓ₀ k M hd).polarization
      (universalAction D C f P ℓ₀ k M hd) :=
  (D.globalRelativeActionLocusHomEquiv C f M.scheme.hom P M.universal.dualWitness
    M.universal.polarization (M.universal.cubicGraphEndomorphismRepresentation hd).scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion M.scheme.left).op
      (M.universal.cubicGraphEndomorphismRepresentation hd).comparison)
    (actionTest D C f P ℓ₀ k M hd) (𝟙 _)).property

/-- The rational action of `A` extending the universal action. -/
abbrev universalRationalAction :
    A →ₐ[ℚ] AbelianScheme.End0 (actionDatum D C f P ℓ₀ k M hd).abelian :=
  D.harrisHodgePELRationalAction C (actionDatum D C f P ℓ₀ k M hd).abelian
    (universalAction D C f P ℓ₀ k M hd)

variable [Fact ℓ₀.Prime] (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Lat : Submodule ℤ A)
    (T' : Finset Nat.Primes) (b : Fin (2 * g) → A)

/-- The open and closed locus of the compatible action scheme where, at every geometric point,
the universal abelian scheme with its polarization and rational action carries a prime-adic
Weil frame integral for `Lat` at every prime of `T'`, and an `ℓ₀`-adic one integral for `Lat`
that reduces modulo `ℓ₀ ^ k` to the universal level sections at the vectors `b`. -/
def liftLocus : Clopens (actionScheme D C f P ℓ₀ k M hd).left :=
  (T'.inf fun ℓ =>
    haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
    primeFrameLiftLocus P (actionDatum D C f P ℓ₀ k M hd).dualWitness compatibility ℓ
      (actionDatum D C f P ℓ₀ k M hd).polarization A
      (universalRationalAction D C f P ℓ₀ k M hd) A (D.harrisHodgePELForm C) Lat) ⊓
    primeFrameReducingLiftLocus P (actionDatum D C f P ℓ₀ k M hd).dualWitness compatibility ℓ₀
      (actionDatum D C f P ℓ₀ k M hd).polarization A
      (universalRationalAction D C f P ℓ₀ k M hd) A (D.harrisHodgePELForm C) Lat k b
      (actionDatum D C f P ℓ₀ k M hd).level.sections

/-- **The global moduli scheme.** The open and closed subscheme `liftLocus` of the compatible
action scheme, as a scheme over the `T₀`-integers. -/
def scheme : Over (Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K))) :=
  Over.mk (Scheme.Opens.ι (liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b).toOpens ≫
    (actionScheme D C f P ℓ₀ k M hd).hom ≫ M.scheme.hom)

instance scheme_locallyOfFiniteType :
    LocallyOfFiniteType (scheme D C f P ℓ₀ k M hd compatibility Lat T' b).hom := by
  dsimp only [scheme, Over.mk_hom]
  infer_instance

instance scheme_quasiCompact :
    QuasiCompact (scheme D C f P ℓ₀ k M hd compatibility Lat T' b).hom := by
  dsimp only [scheme, Over.mk_hom]
  have := Langlands.AlgebraicGeometry.quasiCompact_clopens_ι (liftLocus D C f P ℓ₀ k M hd compatibility Lat T' b)
  have := M.quasiCompact
  infer_instance

instance scheme_isLocallyNoetherian :
    IsLocallyNoetherian (scheme D C f P ℓ₀ k M hd compatibility Lat T' b).left :=
  LocallyOfFiniteType.isLocallyNoetherian (scheme D C f P ℓ₀ k M hd compatibility Lat T' b).hom

end GlobalModuli

end Langlands.Shimura.CentralSimpleUnitaryData
