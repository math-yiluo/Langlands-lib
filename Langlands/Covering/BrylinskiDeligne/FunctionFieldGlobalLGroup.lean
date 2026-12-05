import Langlands.Covering.BrylinskiDeligne.GlobalFundamentalExtension
import Langlands.Covering.BrylinskiDeligne.DualGroup
import Langlands.KTheory.FunctionFieldIdelicHilbert

/-! # The global fundamental extension and L-group of a cover over a function field

Let `F` be a function field over a finite field `k` containing a primitive `n`-th root of unity,
and fix a homomorphism `ε : μₙ(F) → ℂˣ`. The idelic Hilbert pairing composed with `ε` is a skew
bimultiplicative pairing on `𝔸ˣ/𝔸ˣⁿ` with `n`-torsion values, trivial on pairs of principal
classes by Hilbert reciprocity. For a lattice datum of a split pinning over `F`, this file forms
the global fundamental extension of `𝔸ˣ/Fˣ𝔸ˣⁿ` by the character group of `Y_{Q,n}/Y^sc_{Q,n}`
with this pairing, the principal subgroup and the principal map, following Gan–Gao §13.2 for
number fields. It then forms the L-group extension by the complex dual group over any group with
a homomorphism to `𝔸ˣ/Fˣ𝔸ˣⁿ`. The idèle class group `C_F` maps onto `𝔸ˣ/Fˣ𝔸ˣⁿ`. -/

noncomputable section

universe u v y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.KTheory Langlands.Global
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

section Hilbert

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Finite k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F] (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (ε : rootsOfUnity n F →* ℂˣ)

/-- The idelic `n`-th Hilbert pairing of a function field on `𝔸ˣ/𝔸ˣⁿ`, with values in `ℂˣ`
through `ε`. -/
def curveIdeleComplexHilbertPairing :
    CurveIdelesModPow k F n →* CurveIdelesModPow k F n →* ℂˣ :=
  (MonoidHom.compHom ε).comp (curveIdeleHilbertPairingModPow hζ)

theorem curveIdeleComplexHilbertPairing_apply (a b : CurveIdelesModPow k F n) :
    curveIdeleComplexHilbertPairing k F n hζ ε a b = ε (curveIdeleHilbertPairingModPow hζ a b) :=
  rfl

/-- On the classes of two idèles the pairing is `ε` of their idelic Hilbert pairing. -/
theorem curveIdeleComplexHilbertPairing_mk (a b : CurveIdeleGroup k F) :
    curveIdeleComplexHilbertPairing k F n hζ ε (a : CurveIdelesModPow k F n)
        (b : CurveIdelesModPow k F n) =
      ε (curveIdeleHilbertPairing hζ a b) :=
  rfl

/-- The values of the pairing are `n`-torsion. -/
theorem curveIdeleComplexHilbertPairing_pow (a b : CurveIdelesModPow k F n) :
    curveIdeleComplexHilbertPairing k F n hζ ε a b ^ n = 1 := by
  rw [curveIdeleComplexHilbertPairing_apply, ← map_pow]
  have hx : curveIdeleHilbertPairingModPow hζ a b ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n _).mp (curveIdeleHilbertPairingModPow hζ a b).2)
  rw [hx, map_one]

/-- Swapping the arguments inverts the pairing. -/
theorem curveIdeleComplexHilbertPairing_swap (a b : CurveIdelesModPow k F n) :
    curveIdeleComplexHilbertPairing k F n hζ ε b a =
      (curveIdeleComplexHilbertPairing k F n hζ ε a b)⁻¹ := by
  rw [curveIdeleComplexHilbertPairing_apply, curveIdeleComplexHilbertPairing_apply,
    curveIdeleHilbertPairingModPow_swap, map_inv]

omit [NeZero n] in
/-- The principal map lands in its own range; the inclusion datum of the global fundamental
extension. -/
theorem curvePrincipalIdeleModPow_mem_range (b : UnitsModPow F n) :
    curvePrincipalIdeleModPow k F n b ∈ (curvePrincipalIdeleModPow k F n).range :=
  ⟨b, rfl⟩

/-- Hilbert reciprocity: the pairing is trivial on pairs of principal classes. -/
theorem curveIdeleComplexHilbertPairing_principal
    (r s : (curvePrincipalIdeleModPow k F n).range) :
    curveIdeleComplexHilbertPairing k F n hζ ε (r : CurveIdelesModPow k F n)
        (s : CurveIdelesModPow k F n) = 1 := by
  rw [curveIdeleComplexHilbertPairing_apply, curveIdeleHilbertPairingModPow_trivial, map_one]

/-- The local `n`-th Hilbert pairing at a place `v`, with values in `ℂˣ` through `ε`. -/
def curvePlaceComplexHilbertPairing (v : AlgebraicCurve.Place k F) :
    UnitsModPow (curvePlaceCompletion v) n →* UnitsModPow (curvePlaceCompletion v) n →* ℂˣ :=
  (MonoidHom.compHom ε).comp (curvePlaceHilbertPairingModPow hζ v)

/-- Restricted to the classes supported at one place, the idelic pairing is the local pairing at
that place. -/
theorem curveIdeleComplexHilbertPairing_comp_singlePlace (v : AlgebraicCurve.Place k F) :
    ((curveIdeleComplexHilbertPairing k F n hζ ε).compl₂ (curveSinglePlaceIdeleModPow v)).comp
        (curveSinglePlaceIdeleModPow v) =
      curvePlaceComplexHilbertPairing k F n hζ ε v := by
  refine MonoidHom.ext fun a => MonoidHom.ext fun b => ?_
  change ε (curveIdeleHilbertPairingModPow hζ (curveSinglePlaceIdeleModPow v a)
    (curveSinglePlaceIdeleModPow v b)) = ε (curvePlaceHilbertPairingModPow hζ v a b)
  rw [curveIdeleHilbertPairingModPow_singlePlace_singlePlace]

end Hilbert

/-- The commutative group `𝔸ˣ/𝔸ˣⁿ` whose underlying group is the quotient group structure of the
idèle group, the structure carried by the principal map `Fˣ/Fˣⁿ → 𝔸ˣ/𝔸ˣⁿ`. The global
fundamental extension is formed over a commutative group; with this instance its base
`𝔸ˣ/Fˣ𝔸ˣⁿ` is literally the quotient `CurveIdelesModPrincipalPow`, and Lean need not compare the
two group structures on `𝔸ˣ/𝔸ˣⁿ` by unfolding the subgroup of `n`-th powers. -/
local instance (priority := high) curveIdelesModPowCommGroup {k F : Type u} [Field k] [Field F]
    [Algebra k F] {n : ℕ} : CommGroup (CurveIdelesModPow k F n) :=
  @CommGroup.mk _ (QuotientGroup.Quotient.group _) (fun a b => mul_comm a b)

section ClassGroup

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Finite k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F] (n : ℕ)

/-- The idèle class group `C_F` mapped onto `𝔸ˣ/Fˣ𝔸ˣⁿ`: the quotient map by `n`-th powers
followed by `curveIdeleClassModPowEquiv`, which identifies `C_F/C_Fⁿ` with `𝔸ˣ/Fˣ𝔸ˣⁿ`. -/
def curveIdeleClassPowerClass : CurveIdeleClassGroup k F →* CurveIdelesModPrincipalPow k F n :=
  (curveIdeleClassModPowEquiv (k := k) (F := F) (n := n)).toMonoidHom.comp
    (QuotientGroup.mk' (powMonoidHom (α := CurveIdeleClassGroup k F) n).range)

theorem curveIdeleClassPowerClass_surjective :
    Function.Surjective (curveIdeleClassPowerClass k F n) :=
  (curveIdeleClassModPowEquiv (k := k) (F := F) (n := n)).surjective.comp
    (QuotientGroup.mk'_surjective _)

/-- On the class of an idèle, the map gives the class of that idèle modulo `n`-th powers and
the principal image. -/
theorem curveIdeleClassPowerClass_mk (a : CurveIdeleGroup k F) :
    curveIdeleClassPowerClass k F n (a : CurveIdeleClassGroup k F) =
      QuotientGroup.mk' (curvePrincipalIdeleModPow k F n).range
        (QuotientGroup.mk' (powMonoidHom (α := CurveIdeleGroup k F) n).range a) :=
  rfl

end ClassGroup

section Global

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Finite k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)
  (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (ε : rootsOfUnity n F →* ℂˣ)

variable (k) in
/-- The group of the global fundamental extension of a lattice datum over a function field. -/
abbrev FunctionFieldGlobalFundamental : Type _ :=
  GlobalFundamental 𝔈 n (A := CurveIdelesModPow k F n) (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)

variable (k) in
/-- The global fundamental extension of `𝔸ˣ/Fˣ𝔸ˣⁿ` by the character group of
`Y_{Q,n}/Y^sc_{Q,n}`, built with the idelic Hilbert pairing composed with `ε`, the image of
`Fˣ/Fˣⁿ` and the principal map. -/
def functionFieldGlobalFundamentalExtension :
    GroupExtension (LatticeQuotientCharacter Q n) (FunctionFieldGlobalFundamental k 𝔈 n hζ ε)
      (CurveIdelesModPrincipalPow k F n) :=
  (globalFundamentalExtension 𝔈 n (A := CurveIdelesModPow k F n)
    (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n) :)

theorem functionFieldGlobalFundamentalExtension_central :
    (functionFieldGlobalFundamentalExtension k 𝔈 n hζ ε).inl.range ≤
      Subgroup.center (FunctionFieldGlobalFundamental k 𝔈 n hζ ε) :=
  (globalFundamentalExtension_central 𝔈 n (A := CurveIdelesModPow k F n)
    (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n) :)

section LGroup

variable {W : Type y} [Group W] (ρ : W →* CurveIdelesModPrincipalPow k F n)

/-- The group of the global L-group extension over a group `W` with a homomorphism `ρ` to
`𝔸ˣ/Fˣ𝔸ˣⁿ`. For a homomorphism `σ : W → C_F` to the idèle class group, take
`ρ = curveIdeleClassPowerClass k F n ∘ σ`. -/
abbrev FunctionFieldGlobalLGroup : Type _ :=
  GlobalLGroup 𝔈 n (A := CurveIdelesModPow k F n) (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (dualCentreCharacter Q n) ρ

/-- The global L-group extension `1 → G∨(ℂ) → ᴸG → W → 1`: the global fundamental extension
pushed out along the characters of `Y_{Q,n}/Y^sc_{Q,n}` into the centre of the dual group and
pulled back along `ρ : W → 𝔸ˣ/Fˣ𝔸ˣⁿ`. -/
def functionFieldGlobalLGroupExtension :
    GroupExtension (DualGroupPoints Q n) (FunctionFieldGlobalLGroup 𝔈 n hζ ε ρ) W :=
  (globalLGroupExtension 𝔈 n (A := CurveIdelesModPow k F n)
    (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (dualCentreCharacter Q n) ρ :)

/-- The canonical splitting of the global L-group extension over the kernel of `ρ`. -/
def functionFieldGlobalLGroupKerSplitting :
    ρ.ker →* FunctionFieldGlobalLGroup 𝔈 n hζ ε ρ :=
  (globalLGroupKerSplitting 𝔈 n (A := CurveIdelesModPow k F n)
    (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (dualCentreCharacter Q n) ρ :)

@[simp] theorem functionFieldGlobalLGroupExtension_rightHom_kerSplitting (w : ρ.ker) :
    (functionFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).rightHom
      (functionFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ w) = w :=
  rfl

end LGroup

section IdeleClass

variable {W : Type y} [Group W] (σ : W →* CurveIdeleClassGroup k F)

variable (k) in
/-- The group of the global L-group extension over a group `W` with a homomorphism `σ` to the
idèle class group `C_F`. -/
abbrev FunctionFieldIdeleClassGlobalLGroup : Type _ :=
  FunctionFieldGlobalLGroup 𝔈 n hζ ε ((curveIdeleClassPowerClass k F n).comp σ)

variable (k) in
/-- The global L-group extension over a group with a homomorphism `σ` to the idèle class group,
pulled back along `σ` followed by `curveIdeleClassPowerClass k F n`. -/
def functionFieldIdeleClassGlobalLGroupExtension :
    GroupExtension (DualGroupPoints Q n) (FunctionFieldIdeleClassGlobalLGroup k 𝔈 n hζ ε σ) W :=
  functionFieldGlobalLGroupExtension 𝔈 n hζ ε ((curveIdeleClassPowerClass k F n).comp σ)

end IdeleClass

end Global

end Langlands.Covering.BrylinskiDeligne
