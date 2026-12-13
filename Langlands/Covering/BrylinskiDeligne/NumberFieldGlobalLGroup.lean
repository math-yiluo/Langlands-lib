import Langlands.Covering.BrylinskiDeligne.GlobalFundamentalExtension
import Langlands.Covering.BrylinskiDeligne.DualGroup
import Langlands.KTheory.NumberFieldIdelicHilbert
import Langlands.ClassFieldTheory.Global.RelativeWeilTransfer
import Langlands.ClassFieldTheory.Global.Artin.IdeleClassComparison

/-! # The global fundamental extension and L-group of a cover over a number field

Let `K` be a number field containing a primitive `n`-th root of unity and fix a homomorphism
`ε : μₙ(K) → ℂˣ`. The idelic Hilbert pairing composed with `ε` is a skew bimultiplicative pairing
on `𝔸ˣ/𝔸ˣⁿ` with `n`-torsion values, trivial on pairs of principal classes by Hilbert
reciprocity. For a lattice datum of a split pinning over `K`, this file forms the global
fundamental extension of `𝔸ˣ/Kˣ𝔸ˣⁿ` by the character group of `Y_{Q,n}/Y^sc_{Q,n}` with this
pairing, the principal subgroup and the principal map (Gan–Gao §13.2), and its L-group extension
by the complex dual group over any group with a homomorphism to `𝔸ˣ/Kˣ𝔸ˣⁿ`. The idèle class
group `C_K` maps onto `𝔸ˣ/Kˣ𝔸ˣⁿ`. For a finite Galois extension `L / K` and a class family `c`,
the relative Weil group `W_{L/K}` maps there by the inverse of the class of the transfer, and
gives the L-group extension over `W_{L/K}`. -/

noncomputable section

universe u v y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.KTheory Langlands.ClassFieldTheory.Global
open scoped NumberField CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

section Hilbert

variable (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)

/-- The idelic `n`-th Hilbert pairing on `𝔸ˣ/𝔸ˣⁿ`, with values in `ℂˣ` through `ε`. -/
def ideleComplexHilbertPairing : IdelesModPow K n →* IdelesModPow K n →* ℂˣ :=
  (MonoidHom.compHom ε).comp (ideleHilbertPairingModPow hζ)

theorem ideleComplexHilbertPairing_apply (a b : IdelesModPow K n) :
    ideleComplexHilbertPairing K n hζ ε a b = ε (ideleHilbertPairingModPow hζ a b) :=
  rfl

/-- On the classes of two idèles the pairing is `ε` of their idelic Hilbert pairing. -/
theorem ideleComplexHilbertPairing_mk (a b : IdeleGroup K) :
    ideleComplexHilbertPairing K n hζ ε (a : IdelesModPow K n) (b : IdelesModPow K n) =
      ε (ideleHilbertPairing hζ a b) :=
  rfl

/-- The values of the pairing are `n`-torsion. -/
theorem ideleComplexHilbertPairing_pow (a b : IdelesModPow K n) :
    ideleComplexHilbertPairing K n hζ ε a b ^ n = 1 := by
  rw [ideleComplexHilbertPairing_apply, ← map_pow]
  have hx : ideleHilbertPairingModPow hζ a b ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n _).mp (ideleHilbertPairingModPow hζ a b).2)
  rw [hx, map_one]

/-- Swapping the arguments inverts the pairing. -/
theorem ideleComplexHilbertPairing_swap (a b : IdelesModPow K n) :
    ideleComplexHilbertPairing K n hζ ε b a = (ideleComplexHilbertPairing K n hζ ε a b)⁻¹ := by
  rw [ideleComplexHilbertPairing_apply, ideleComplexHilbertPairing_apply,
    ideleHilbertPairingModPow_swap, map_inv]

omit [NeZero n] in
/-- The principal map lands in its own range; the inclusion datum of the global fundamental
extension. -/
theorem principalIdeleModPow_mem_range (b : UnitsModPow K n) :
    principalIdeleModPow b ∈ (principalIdeleModPow (K := K) (n := n)).range :=
  ⟨b, rfl⟩

/-- Hilbert reciprocity: the pairing is trivial on pairs of principal classes. -/
theorem ideleComplexHilbertPairing_principal
    (r s : (principalIdeleModPow (K := K) (n := n)).range) :
    ideleComplexHilbertPairing K n hζ ε (r : IdelesModPow K n) (s : IdelesModPow K n) = 1 := by
  rw [ideleComplexHilbertPairing_apply, ideleHilbertPairingModPow_trivial, map_one]

/-- The local `n`-th Hilbert pairing at a place `v`, with values in `ℂˣ` through `ε`. -/
def placeComplexHilbertPairing (v : NumberFieldPlace K) :
    UnitsModPow (placeCompletion K v) n →* UnitsModPow (placeCompletion K v) n →* ℂˣ :=
  (MonoidHom.compHom ε).comp (placeHilbertPairingModPow hζ v)

/-- Restricted to the classes supported at one place, the idelic pairing is the local pairing at
that place. -/
theorem ideleComplexHilbertPairing_comp_singlePlace (v : NumberFieldPlace K) :
    ((ideleComplexHilbertPairing K n hζ ε).compl₂ (singlePlaceIdeleModPow v)).comp
        (singlePlaceIdeleModPow v) =
      placeComplexHilbertPairing K n hζ ε v := by
  refine MonoidHom.ext fun a => MonoidHom.ext fun b => ?_
  change ε (ideleHilbertPairingModPow hζ (singlePlaceIdeleModPow v a)
    (singlePlaceIdeleModPow v b)) = ε (placeHilbertPairingModPow hζ v a b)
  rw [ideleHilbertPairingModPow_singlePlace_singlePlace]

end Hilbert

/-- The commutative group `𝔸ˣ/𝔸ˣⁿ` whose underlying group is the quotient group structure of the
idèle group, the structure carried by the principal map `Kˣ/Kˣⁿ → 𝔸ˣ/𝔸ˣⁿ`. The global
fundamental extension is formed over a commutative group; with this instance its base
`𝔸ˣ/Kˣ𝔸ˣⁿ` is literally the quotient `IdelesModPrincipalPow`, and Lean need not compare the two
group structures on `𝔸ˣ/𝔸ˣⁿ` by unfolding the subgroup of `n`-th powers. -/
local instance (priority := high) idelesModPowCommGroup {K : Type u} [Field K] [NumberField K]
    {n : ℕ} : CommGroup (IdelesModPow K n) :=
  @CommGroup.mk _ (QuotientGroup.Quotient.group _) (fun a b => mul_comm a b)

section ClassGroup

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- Mathlib's idèle class group `C_K` mapped onto `𝔸ˣ/Kˣ𝔸ˣⁿ`: the inverse of the comparison
`Langlands.ClassFieldTheory.Global.Artin.nyllIdeleClassEquiv`, the quotient map by `n`-th powers, and
`ideleClassModPowEquiv`, which identifies `C_K/C_Kⁿ` with `𝔸ˣ/Kˣ𝔸ˣⁿ`. -/
def ideleClassPowerClass : NumberField.IdeleClassGroup (𝓞 K) K →* IdelesModPrincipalPow K n :=
  (ideleClassModPowEquiv (K := K) (n := n)).toMonoidHom.comp
    ((QuotientGroup.mk' (powMonoidHom (α := _root_.IdeleClassGroup K) n).range).comp
      (Langlands.ClassFieldTheory.Global.Artin.nyllIdeleClassEquiv K).symm.toMulEquiv.toMonoidHom)

theorem ideleClassPowerClass_surjective : Function.Surjective (ideleClassPowerClass K n) :=
  (ideleClassModPowEquiv (K := K) (n := n)).surjective.comp
    ((QuotientGroup.mk'_surjective _).comp
      (Langlands.ClassFieldTheory.Global.Artin.nyllIdeleClassEquiv K).symm.surjective)

variable (c : FundamentalClass.ClassFamily.{u}) (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The relative Weil group `W_{L/K}` mapped to `𝔸ˣ/Kˣ𝔸ˣⁿ` by the inverse of the class of its
transfer to the idèle class group. -/
def relativeWeilPowerClass : RelativeWeilGroup c K L →* IdelesModPrincipalPow K n :=
  ((ideleClassPowerClass K n).comp (RelativeWeilGroup.transfer c K L))⁻¹

theorem relativeWeilPowerClass_apply (w : RelativeWeilGroup c K L) :
    relativeWeilPowerClass K n c L w =
      (ideleClassPowerClass K n (RelativeWeilGroup.transfer c K L w))⁻¹ :=
  rfl

end ClassGroup

section Global

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)
  (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)

/-- The group of the global fundamental extension of a lattice datum over a number field. -/
abbrev NumberFieldGlobalFundamental : Type _ :=
  GlobalFundamental 𝔈 n (A := IdelesModPow K n) (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)

/-- The global fundamental extension of `𝔸ˣ/Kˣ𝔸ˣⁿ` by the character group of
`Y_{Q,n}/Y^sc_{Q,n}` (Gan–Gao §13.2), built with the idelic Hilbert pairing composed with `ε`,
the image of `Kˣ/Kˣⁿ` and the principal map. -/
def numberFieldGlobalFundamentalExtension :
    GroupExtension (LatticeQuotientCharacter Q n) (NumberFieldGlobalFundamental 𝔈 n hζ ε)
      (IdelesModPrincipalPow K n) :=
  (globalFundamentalExtension 𝔈 n (A := IdelesModPow K n) (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n) :)

theorem numberFieldGlobalFundamentalExtension_central :
    (numberFieldGlobalFundamentalExtension 𝔈 n hζ ε).inl.range ≤
      Subgroup.center (NumberFieldGlobalFundamental 𝔈 n hζ ε) :=
  (globalFundamentalExtension_central 𝔈 n (A := IdelesModPow K n)
    (ideleComplexHilbertPairing K n hζ ε) (ideleComplexHilbertPairing_pow K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n) :)

section LGroup

variable {W : Type y} [Group W] (ρ : W →* IdelesModPrincipalPow K n)

/-- The group of the global L-group extension over a group `W` with a homomorphism `ρ` to
`𝔸ˣ/Kˣ𝔸ˣⁿ`. For a homomorphism `σ : W → C_K` to the idèle class group, take
`ρ = ideleClassPowerClass K n ∘ σ`. -/
abbrev NumberFieldGlobalLGroup : Type _ :=
  GlobalLGroup 𝔈 n (A := IdelesModPow K n) (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (dualCentreCharacter Q n) ρ

/-- The global L-group extension `1 → G∨(ℂ) → ᴸG → W → 1`: the global fundamental extension
pushed out along the characters of `Y_{Q,n}/Y^sc_{Q,n}` into the centre of the dual group and
pulled back along `ρ : W → 𝔸ˣ/Kˣ𝔸ˣⁿ`. -/
def numberFieldGlobalLGroupExtension :
    GroupExtension (DualGroupPoints Q n) (NumberFieldGlobalLGroup 𝔈 n hζ ε ρ) W :=
  (globalLGroupExtension 𝔈 n (A := IdelesModPow K n) (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (dualCentreCharacter Q n) ρ :)

/-- The canonical splitting of the global L-group extension over the kernel of `ρ`. -/
def numberFieldGlobalLGroupKerSplitting :
    ρ.ker →* NumberFieldGlobalLGroup 𝔈 n hζ ε ρ :=
  (globalLGroupKerSplitting 𝔈 n (A := IdelesModPow K n) (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (dualCentreCharacter Q n) ρ :)

@[simp] theorem numberFieldGlobalLGroupExtension_rightHom_kerSplitting (w : ρ.ker) :
    (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).rightHom
      (numberFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ w) = w :=
  rfl

end LGroup

section RelativeWeil

variable (c : FundamentalClass.ClassFamily.{0}) (L : Type) [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The group of the global L-group extension over the relative Weil group `W_{L/K}`. -/
abbrev RelativeWeilGlobalLGroup : Type _ :=
  NumberFieldGlobalLGroup 𝔈 n hζ ε (relativeWeilPowerClass K n c L)

/-- The global L-group extension of the relative Weil group `W_{L/K}` by the complex dual
group. -/
def relativeWeilGlobalLGroupExtension :
    GroupExtension (DualGroupPoints Q n) (RelativeWeilGlobalLGroup 𝔈 n hζ ε c L)
      (RelativeWeilGroup c K L) :=
  numberFieldGlobalLGroupExtension 𝔈 n hζ ε (relativeWeilPowerClass K n c L)

end RelativeWeil

end Global

end Langlands.Covering.BrylinskiDeligne
