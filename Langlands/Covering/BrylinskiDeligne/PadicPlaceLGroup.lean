import Langlands.Covering.BrylinskiDeligne.LocalGlobalLGroup
import Langlands.Covering.BrylinskiDeligne.LocalLGroup
import Langlands.LocalField.PadicRealization
import Langlands.Global.Factors.GLPoleRegionTransport

/-! # The local L-group at a finite place of a number field and the global L-group

Let `K` be a number field and `v` a finite place of `K`. The completion `K_v`, with the valuation
and the local-field structure used for the Hilbert symbols of `K`, is a finite extension of
`ℚ_p` for the residue characteristic `p` of `v`; `finitePlacePadicField v` is this `p`-adic field,
with carrier `K_v`. Since every realization of a `p`-adic field as a local field is its canonical
one, the Hilbert symbol of `K_v` used for the idelic Hilbert pairing of `K` is the Hilbert symbol
of the `p`-adic field `finitePlacePadicField v` used by `LocalLGroup`.

Consequently, for a lattice datum over `K` and a base change of the pinning to `K_v`, the
L-group extension `LocalLGroup` of the base-changed lattice datum over `K_v`, built with the local
Weil group of `finitePlacePadicField v`, maps to the global L-group extension of Gan–Gao §13.2 of
the lattice datum over `K`, given a homomorphism of dual groups compatible with the pushouts and
a homomorphism of Weil groups compatible with the maps to `K_vˣ/K_vˣⁿ` and to the idèle classes. -/

noncomputable section

universe v y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.KTheory
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

section Hilbert

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) {n : ℕ} [NeZero n]

/-- The Hilbert symbol of a `p`-adic field does not depend on its realization as a local field:
every realization is the canonical one. -/
theorem hilbertNormResidue_topologicalData (T : F.TopologicalData)
    (hζ : (primitiveRoots n F.Carrier).Nonempty) (a b : F.Carrierˣ) :
    @hilbertNormResidue F.Carrier _ T.valuativeRel T.topology T.localField n _ hζ a b =
      @hilbertNormResidue F.Carrier _ F.canonicalTopologicalData.valuativeRel
        F.canonicalTopologicalData.topology F.canonicalTopologicalData.localField n _ hζ a b := by
  rw [PadicField.TopologicalData.eq_canonicalTopologicalData T]

end Hilbert

section FinitePlace

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The completion `K_v` at a finite place with the topology, the valuation and the local-field
structure used for the Hilbert symbols of `K`. -/
def finitePlaceLocalFieldData : LocalFieldData (placeCompletion K (.inl v)) :=
  LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K v).Completion

/-- The residue characteristic of the finite place `v`. -/
abbrev finitePlaceResidueChar : ℕ :=
  ringChar (finitePlaceLocalFieldData v).ResidueField

instance finitePlaceResidueChar_fact : Fact (finitePlaceResidueChar v).Prime :=
  ⟨(finitePlaceLocalFieldData v).residueCharacteristic_prime⟩

instance finitePlaceResidueField_charP :
    CharP (finitePlaceLocalFieldData v).ResidueField (finitePlaceResidueChar v) :=
  ringChar.charP _

instance placeCompletion_inl_charZero : CharZero (placeCompletion K (.inl v)) :=
  charZero_of_injective_algebraMap (algebraMap K (placeCompletion K (.inl v))).injective

/-- The completion `K_v` at a finite place as a finite extension of `ℚ_p`, `p` the residue
characteristic of `v`. Its carrier and field structure are those of `K_v`. -/
def finitePlacePadicField : PadicField.{0} (finitePlaceResidueChar v) :=
  (finitePlaceLocalFieldData v).toPadicField (finitePlaceResidueChar v)

/-- The realization of `finitePlacePadicField v` by the topology and valuation of `K_v` used for
the Hilbert symbols of `K`. -/
def finitePlaceTopologicalData : (finitePlacePadicField v).TopologicalData :=
  (finitePlaceLocalFieldData v).toPadicTopologicalData (finitePlaceResidueChar v)

variable (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)

include hζ in
/-- A primitive `n`-th root of unity of `K_v`, the image of one of `K`. -/
theorem primitiveRoots_finitePlacePadicField_nonempty :
    (primitiveRoots n (finitePlacePadicField v).Carrier).Nonempty :=
  primitiveRoots_finitePlaceCompletion_nonempty hζ v

/-- The character `ε : μₙ(K) → ℂˣ` transported to `μₙ(K_v)` along `K → K_v`. -/
def finitePlaceRootsCharacter :
    rootsOfUnity n (finitePlacePadicField v).Carrier →* ℂˣ :=
  ε.comp (rootsOfUnityEquivOfRingHom (algebraMap K (placeCompletion K (.inl v))) hζ).symm.toMonoidHom

/-- The Hilbert pairing of the `p`-adic field `finitePlacePadicField v` through the transported
character is the local Hilbert pairing of `K` at `v` through `ε`. -/
theorem complexHilbertPairing_finitePlacePadicField :
    complexHilbertPairing (finitePlacePadicField v) n
        (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
        (finitePlaceRootsCharacter v n hζ ε) =
      placeComplexHilbertPairing K n hζ ε (.inl v) := by
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun a => ?_)
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ?_)
  exact (congrArg (fun z => ε ((rootsOfUnityEquivOfRingHom
      (algebraMap K (placeCompletion K (.inl v))) hζ).symm z))
    (hilbertNormResidue_topologicalData (finitePlacePadicField v) (finitePlaceTopologicalData v)
      (primitiveRoots_finitePlacePadicField_nonempty v n hζ) a b)).symm

/-- `finitePlacePadicField v` is an extension of `K`: its carrier is the completion `K_v`. -/
instance finitePlacePadicField_algebra : Algebra K (finitePlacePadicField v).Carrier :=
  inferInstanceAs (Algebra K (placeCompletion K (.inl v)))

section LGroup

open scoped CategoryTheory.MonObj

attribute [local instance high] idelesModPowCommGroup

/-- The inclusion `K_vˣ/K_vˣⁿ → 𝔸ˣ/𝔸ˣⁿ` at the finite place `v`, on the classes of the `p`-adic
field `finitePlacePadicField v`. -/
def finitePlaceIdeleModPow : UnitsModPow (finitePlacePadicField v).Carrier n →* IdelesModPow K n :=
  singlePlaceIdeleModPow (.inl v)

/-- The idelic Hilbert pairing, composed with `ε`, of two classes supported at the finite place
`v` is the Hilbert pairing of the `p`-adic field `finitePlacePadicField v`. -/
theorem ideleComplexHilbertPairing_finitePlaceIdeleModPow
    (a b : UnitsModPow (finitePlacePadicField v).Carrier n) :
    ideleComplexHilbertPairing K n hζ ε (finitePlaceIdeleModPow v n a)
        (finitePlaceIdeleModPow v n b) =
      complexHilbertPairing (finitePlacePadicField v) n
        (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
        (finitePlaceRootsCharacter v n hζ ε) a b := by
  rw [complexHilbertPairing_finitePlacePadicField]
  exact ideleComplexHilbertPairing_singlePlace n hζ ε (.inl v) a b

/-- The idelic Hilbert pairing, composed with `ε`, of a principal class and a class supported at
the finite place `v` is the Hilbert pairing of the `p`-adic field `finitePlacePadicField v` of the
image of the principal class. -/
theorem ideleComplexHilbertPairing_principal_finitePlaceIdeleModPow (b : UnitsModPow K n)
    (a : UnitsModPow (finitePlacePadicField v).Carrier n) :
    ideleComplexHilbertPairing K n hζ ε (principalIdeleModPow b) (finitePlaceIdeleModPow v n a) =
      complexHilbertPairing (finitePlacePadicField v) n
        (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
        (finitePlaceRootsCharacter v n hζ ε)
        (unitsModPowMap K (finitePlacePadicField v).Carrier n b) a := by
  rw [complexHilbertPairing_finitePlacePadicField]
  exact ideleComplexHilbertPairing_principal_singlePlace n hζ ε (.inl v) b a

variable {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {P : SplitPinning G}
  {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E] (𝔈 : LatticeDatum P Q E)
  (pK : P.BaseChange (finitePlacePadicField v).Carrier)
  (θ : DualGroupPoints (Q.baseChange pK) n →* DualGroupPoints Q n)
  (hθ : ∀ ψ, θ (dualCentreCharacter (Q.baseChange pK) n ψ : DualGroupPoints (Q.baseChange pK) n) =
    (dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ) : DualGroupPoints Q n))
  {W : Type y} [Group W] (ρ : W →* IdelesModPrincipalPow K n)
  (τ : Weil.Local.localWeilGroup (finitePlacePadicField v) →* W)
  (hρ : ∀ w, ρ (τ w) =
    QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
      (finitePlaceIdeleModPow v n (weilPowerClass (finitePlacePadicField v) n w)))

/-- The homomorphism from Weissman's L-group of the base change of the lattice datum to the
`p`-adic field `K_v` at a finite place `v` (`LocalLGroup`, over the local Weil group of
`finitePlacePadicField v`, with the transported character of `μₙ`) to the global L-group extension
over `W` of Gan–Gao §13.2, for a homomorphism `θ` of dual groups compatible with the inclusions of
the character groups into their centres and a homomorphism `τ` from the local Weil group to `W`
with `ρ ∘ τ` equal to the reciprocity class in `K_vˣ/K_vˣⁿ` followed by the inclusion at `v`. -/
def finitePlaceLGroupLocalGlobal :
    LocalLGroup (finitePlacePadicField v) (𝔈.baseChange pK) n
        (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
        (finitePlaceRootsCharacter v n hζ ε) →*
      NumberFieldGlobalLGroup 𝔈 n hζ ε ρ :=
  (𝔈.lGroupLocalGlobal pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (complexHilbertPairing (finitePlacePadicField v) n
      (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
      (finitePlaceRootsCharacter v n hζ ε))
    (finitePlaceIdeleModPow v n)
    (ideleComplexHilbertPairing_finitePlaceIdeleModPow v n hζ ε)
    (ideleComplexHilbertPairing_principal_finitePlaceIdeleModPow v n hζ ε)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (weilPowerClass (finitePlacePadicField v) n) τ hρ :)

/-- On the dual groups the homomorphism is `θ`. -/
theorem finitePlaceLGroupLocalGlobal_inl (c : DualGroupPoints (Q.baseChange pK) n) :
    finitePlaceLGroupLocalGlobal v n hζ ε 𝔈 pK θ hθ ρ τ hρ
        ((localLGroupExtension (finitePlacePadicField v) (𝔈.baseChange pK) n
          (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
          (finitePlaceRootsCharacter v n hζ ε)).inl c) =
      (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).inl (θ c) :=
  (𝔈.lGroupLocalGlobal_inl pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (complexHilbertPairing (finitePlacePadicField v) n
      (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
      (finitePlaceRootsCharacter v n hζ ε))
    (finitePlaceIdeleModPow v n)
    (ideleComplexHilbertPairing_finitePlaceIdeleModPow v n hζ ε)
    (ideleComplexHilbertPairing_principal_finitePlaceIdeleModPow v n hζ ε)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (weilPowerClass (finitePlacePadicField v) n) τ hρ c :)

/-- The homomorphism covers `τ`. -/
theorem finitePlaceLGroupLocalGlobal_rightHom
    (z : LocalLGroup (finitePlacePadicField v) (𝔈.baseChange pK) n
      (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
      (finitePlaceRootsCharacter v n hζ ε)) :
    (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).rightHom
        (finitePlaceLGroupLocalGlobal v n hζ ε 𝔈 pK θ hθ ρ τ hρ z) =
      τ ((localLGroupExtension (finitePlacePadicField v) (𝔈.baseChange pK) n
        (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
        (finitePlaceRootsCharacter v n hζ ε)).rightHom z) :=
  rfl

/-- The homomorphism carries the canonical splitting of the local L-group extension over the
kernel of the reciprocity class to the canonical splitting of the global L-group extension over
the kernel of `ρ`. -/
theorem finitePlaceLGroupLocalGlobal_kerSplitting
    (w : (weilPowerClass (finitePlacePadicField v) n).ker) :
    finitePlaceLGroupLocalGlobal v n hζ ε 𝔈 pK θ hθ ρ τ hρ
        (localLGroupKerSplitting (finitePlacePadicField v) (𝔈.baseChange pK) n
          (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
          (finitePlaceRootsCharacter v n hζ ε) w) =
      numberFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ
        ⟨τ w, pullbackMap_mem_ker (weilPowerClass (finitePlacePadicField v) n) ρ τ
          ((QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range).comp
            (finitePlaceIdeleModPow v n)) hρ w⟩ :=
  (𝔈.lGroupLocalGlobal_kerSplitting pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (complexHilbertPairing (finitePlacePadicField v) n
      (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
      (finitePlaceRootsCharacter v n hζ ε))
    (finitePlaceIdeleModPow v n)
    (ideleComplexHilbertPairing_finitePlaceIdeleModPow v n hζ ε)
    (ideleComplexHilbertPairing_principal_finitePlaceIdeleModPow v n hζ ε)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (weilPowerClass (finitePlacePadicField v) n) τ hρ w :)

end LGroup

end FinitePlace

end Langlands.Covering.BrylinskiDeligne
