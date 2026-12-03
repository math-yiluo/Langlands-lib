import Langlands.Covering.BrylinskiDeligne.DualGroup
import Langlands.ClassFieldTheory.Local.CommonClosureReciprocityConstruction
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.KTheory.HilbertPowerQuotient

/-! # Weissman's L-group of a Brylinski–Deligne cover over a `p`-adic field

Let `F` be a finite extension of `ℚ_p` containing a primitive `n`-th root of unity, and fix a
character `ε : μₙ(F) → ℂˣ`. The `n`-th Hilbert symbol composed with `ε` is a bimultiplicative
pairing on `Fˣ/Fˣⁿ` with values in `ℂˣ`, and the local reciprocity map of `F` followed by the
quotient map gives a homomorphism from the local Weil group `W_F` to `Fˣ/Fˣⁿ`. For a lattice
datum of a split pinning over `F`, the L-group extension of Gan–Gao §5.2 is the fundamental
extension pushed out along the inclusion of the characters of `Y_{Q,n}/Y^sc_{Q,n}` into the centre
of the complex dual group, and pulled back along `W_F → Fˣ/Fˣⁿ`. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

variable {p : ℕ} [Fact p.Prime]

section Weil

variable (F : PadicField.{u} p)

/-- The local Weil group of `F` mapped to `Fˣ/Fˣⁿ`: the reciprocity map of the Library's local
class field theory, followed by the quotient map. The reciprocity map is geometrically normalized:
a geometric Frobenius goes to an element of valuation one. -/
def weilPowerClass (n : ℕ) : Weil.Local.localWeilGroup F →* UnitsModPow F.Carrier n :=
  letI := F.canonicalTopologicalData.topology
  (QuotientGroup.mk' (unitsPow F.Carrier n)).comp
    (LocalFactor.RankOne.reciprocityUnits F
      (LocalClassField.canonicalStandaloneReciprocity F)).toMonoidHom

theorem weilPowerClass_apply (n : ℕ) (w : Weil.Local.localWeilGroup F) :
    weilPowerClass F n w =
      letI := F.canonicalTopologicalData.topology
      QuotientGroup.mk' (unitsPow F.Carrier n)
        (LocalFactor.RankOne.reciprocityUnits F (LocalClassField.canonicalStandaloneReciprocity F)
          w) :=
  rfl

/-- Every class in `Fˣ/Fˣⁿ` comes from the Weil group. -/
theorem weilPowerClass_surjective (n : ℕ) : Function.Surjective (weilPowerClass F n) := by
  let := F.canonicalTopologicalData.topology
  refine (QuotientGroup.mk'_surjective (unitsPow F.Carrier n)).comp ?_
  exact (LocalClassField.canonicalStandaloneReciprocity F).surjective.comp
    QuotientGroup.mk_surjective

end Weil

section Hilbert

variable (F : PadicField.{u} p)

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F.Carrier).Nonempty)
  (ε : rootsOfUnity n F.Carrier →* ℂˣ)

/-- The `n`-th Hilbert symbol of `F` on `Fˣ/Fˣⁿ`, with values in `ℂˣ` through `ε`. -/
def complexHilbertPairing : UnitsModPow F.Carrier n →* UnitsModPow F.Carrier n →* ℂˣ :=
  (MonoidHom.compHom ε).comp
    (KTheory.pairingOnUnitPowerQuotient n (KTheory.hilbertNormResiduePairing hζ))

/-- On the classes of two units the pairing is `ε` of their Hilbert symbol. -/
theorem complexHilbertPairing_mk (a b : F.Carrierˣ) :
    complexHilbertPairing F n hζ ε (a : UnitsModPow F.Carrier n) (b : UnitsModPow F.Carrier n) =
      ε (KTheory.hilbertNormResidue hζ a b) :=
  rfl

end Hilbert

section LGroup

variable (F : PadicField.{0} p)

variable {G : GroupScheme (Spec (CommRingCat.of F.Carrier))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E]
  (𝔈 : LatticeDatum P Q E) (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F.Carrier).Nonempty)
  (ε : rootsOfUnity n F.Carrier →* ℂˣ)

/-- The group of Weissman's L-group extension of the degree-`n` cover attached to the lattice
datum `𝔈` over `F` (Gan–Gao §5.2). -/
abbrev LocalLGroup : Type _ :=
  LGroup 𝔈 n (complexHilbertPairing F n hζ ε) (dualCentreCharacter Q n) (weilPowerClass F n)

/-- Weissman's L-group extension `1 → G∨(ℂ) → ᴸG → W_F → 1`: the fundamental extension of
`Fˣ/Fˣⁿ`, built with the Hilbert symbol, pushed out along the inclusion of the characters of
`Y_{Q,n}/Y^sc_{Q,n}` into the centre of the dual group and pulled back along `W_F → Fˣ/Fˣⁿ`. -/
def localLGroupExtension :
    GroupExtension (DualGroupPoints Q n) (LocalLGroup F 𝔈 n hζ ε) (Weil.Local.localWeilGroup F) :=
  lGroupExtension 𝔈 n (complexHilbertPairing F n hζ ε) (dualCentreCharacter Q n)
    (weilPowerClass F n)

/-- The canonical splitting of the L-group extension over `W_{F,n}`, the kernel of
`W_F → Fˣ/Fˣⁿ`. -/
def localLGroupKerSplitting : (weilPowerClass F n).ker →* LocalLGroup F 𝔈 n hζ ε :=
  lGroupKerSplitting 𝔈 n (complexHilbertPairing F n hζ ε) (dualCentreCharacter Q n)
    (weilPowerClass F n)

@[simp] theorem localLGroupExtension_rightHom_kerSplitting (w : (weilPowerClass F n).ker) :
    (localLGroupExtension F 𝔈 n hζ ε).rightHom (localLGroupKerSplitting F 𝔈 n hζ ε w) = w :=
  rfl

end LGroup

end Langlands.Covering.BrylinskiDeligne
