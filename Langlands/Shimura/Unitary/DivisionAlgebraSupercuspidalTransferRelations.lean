import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Representation.Classification.Supercuspidal

/-! # Two division places, supercuspidal classes and the global transfer relation

For a central division algebra `A` of dimension `(r + 1)²` over a number field `F`, this module
defines

* `IsTwoPlaceDivisionDatum`: `A` is division at two distinct finite places `v₀`, `v₁`, split at
  every other finite place and split at the infinite places;
* `IsSupercuspidalTransferSource`: the class of cuspidal realizations of `GL_{r+1}` with a
  spectral presentation that is trivial on the positive split centre, has irreducible admissible
  components, a supercuspidal component at `v₀` and a square-integrable component at `v₁`;
* `IsDivisionAlgebraGlobalTransfer`: the local relations between such a presentation and a
  closed subrepresentation `T` of the canonical quotient `L²` of the unit group of `A` at every
  finite place and at infinity;
* `IsSupercuspidalDivisionSummand`: a subrepresentation `T` whose component at `v₀` is the
  local Jacquet–Langlands partner of a supercuspidal representation of `GL_{r+1}(F_{v₀})`.

The paired Markdown gives the sources. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

section Datum

variable {F : Type} [Field F] [NumberField F] (A : Type) [Ring A] [Algebra F A]

/-- The algebra `A` is division at the distinct finite places `v₀` and `v₁`, split at every
other finite place, and split over the infinite adele ring. -/
def IsTwoPlaceDivisionDatum (r : ℕ) (v₀ v₁ : Langlands.Global.FinitePlace F) : Prop :=
  v₀ ≠ v₁ ∧ IsDivisionAt F A v₀ ∧ IsDivisionAt F A v₁ ∧
    (∀ p : Langlands.Global.FinitePlace F, p ≠ v₀ → p ≠ v₁ → IsSplitAt F A p (r + 1)) ∧
    Nonempty (InfiniteAdeleRing F ⊗[F] A ≃ₐ[InfiniteAdeleRing F]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing F))

end Datum

section Source

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

private local instance transferRelationsRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance transferRelationsContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance transferRelationsSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance transferRelationsFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance transferRelationsStableAddCommGroup (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance transferRelationsRealizationAddCommGroup {n : ℕ}
    (S : OperatorRealization F n) : AddCommGroup S.Space := Submodule.addCommGroup _
private local instance transferRelationsLocalAddCommGroup {n : ℕ}
    {p : Langlands.Global.FinitePlace F} (π : LocalRealization F n p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

/-- The source class: `S` is trivial on the positive split centre, every finite local
component of `P` is irreducible and admissible, the component at `v₀` is supercuspidal and the
component at `v₁` is square-integrable. -/
def IsSupercuspidalTransferSource {r : ℕ} {S : CuspidalOperatorRealization F r}
    (P : CuspidalSpectralPresentation.{0, 0} S) (v₀ v₁ : Langlands.Global.FinitePlace F) :
    Prop :=
  CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
    (∀ p : Langlands.Global.FinitePlace F,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible) ∧
    (P.localComponent v₀).IsSupercuspidal ∧ (P.localComponent v₁).IsSquareIntegrable

variable (A : Type) [Ring A] [Algebra F A] [FiniteDimensional F A]

set_option maxRecDepth 2048 in
/-- The global transfer relation between the presentation `P` of the cuspidal realization `S`
and the subrepresentation `T` of the canonical quotient `L²` of the unit group of `A`. At every
finite place `p` an irreducible admissible representation `τp` of the local points embeds
equivariantly into `T`; at `v₀` and `v₁` it is a division local transfer of the component of
`P` at `p`, and at every other finite place a split local transfer. At infinity the band
completion of `S` and `T` have a common irreducible archimedean constituent. -/
def IsDivisionAlgebraGlobalTransfer {r : ℕ} {S : CuspidalOperatorRealization F r}
    (P : CuspidalSpectralPresentation.{0, 0} S) (v₀ v₁ : Langlands.Global.FinitePlace F)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))
    (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)) :
    Prop :=
  (∀ p : Langlands.Global.FinitePlace F,
    let πp := P.localComponent p
    ∃ (Y : ModuleCat ℂ)
      (τp : Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p)) Y),
      τp.IsIrreducible ∧ IsAdmissible τp ∧
      (∃ f : τp.IntertwiningMap
          (T.toRepresentation.comp
            (AdelicGroupPoints.ofPlace F (divisionGroup (E := F) (A := A)) (.inr p))),
        Function.Injective f) ∧
      ((p = v₀ ∨ p = v₁) → IsDivisionLocalTransfer (A := A) p
        (ModuleCat.of ℂ πp.Space) πp.representation Y τp) ∧
      (p ≠ v₀ → p ≠ v₁ → IsSplitLocalTransfer (A := A) p
        (ModuleCat.of ℂ πp.Space) πp.representation Y τp)) ∧
  IsInfiniteTransfer (A := A)
    (OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb).action T.toRepresentation

end Source

section Summand

variable {F : Type} [Field F] [NumberField F] (A : Type) [Ring A] [Algebra F A]
  [FiniteDimensional F A]

/-- The class on the division side: at `v₀` some finite constituent of `T` is the local
Jacquet–Langlands partner (`IsDivisionLocalTransfer`) of a supercuspidal representation of
`GL_{r+1}(F_{v₀})`. -/
def IsSupercuspidalDivisionSummand (r : ℕ) (v₀ : Langlands.Global.FinitePlace F)
    {hCST : CentralSplitTorusCharacterStatement.{0}}
    {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
    (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)) :
    Prop :=
  ∃ (X Y : ModuleCat.{0} ℂ) (ρ : Representation ℂ (FiniteLocalGL F (r + 1) v₀) X)
    (τ : Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr v₀)) Y),
    GeneralLinear.IsSupercuspidal ρ ∧ IsFiniteConstituent T.toRepresentation v₀ Y τ ∧
      IsDivisionLocalTransfer (A := A) v₀ X ρ Y τ

end Summand

end Langlands.Shimura.HarrisClozel
