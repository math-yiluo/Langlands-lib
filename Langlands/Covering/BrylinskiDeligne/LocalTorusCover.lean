import Langlands.Covering.BrylinskiDeligne.TorusK2CoverPushout
import Langlands.KTheory.HilbertNormResidueMilnorK2
import Langlands.KTheory.HilbertNormResidueSurjectivityProof
import Langlands.KTheory.MilnorK2Laws

/-!
# The n-fold cover of the points of a split torus over a nonarchimedean local field

Let `F` be a nonarchimedean local field containing a primitive `n`-th root of unity
(`hζ : (primitiveRoots n F).Nonempty`, `n` positive), `T` a split torus over `F`, `Q` a
quadratic form on its cocharacter lattice `Y` and `D : Bisector Q`. Write
`(a, b)ₙ = hilbertNormResidue hζ a b`.

* `LocalTorusCover.Cover hζ hT D` is the tensor-symbol extension
  `TorusSymbol.Extension hT D.form (hilbertPairing hζ)` of `T(F)` by `rootsOfUnity n F`;
  `groupExtension` is the exact sequence `μₙ(F) → Cover → T(F)`, `central` says that the
  kernel is central and `sectionMap` is the distinguished section `x ↦ (1, x)`.
* The relations of the covering torus (Gan–Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, §3.3, printed p. 205): `sectionMap_cocharacterPoint_mul`,
  `sectionMap_mul_same_unit`, `sectionMap_mul_same_cocharacter` and
  `commutator_cocharacterPoint`, the commutator of lifts of `y(a)` and `z(b)` being
  `(a, b)ₙ ^ B_Q(y, z)`.
* `hilbertNormResidue_surjective`: the Hilbert homomorphism `MilnorK2 F →* μₙ(F)` is
  surjective. `fromK2` is the homomorphism from the cover of `T(F)` by `MilnorK2 F` to
  `Cover`; it is the Hilbert symbol on the kernels, lies over the identity of `T(F)`, respects
  the distinguished sections, is surjective, and its kernel is the image of the kernel of the
  Hilbert homomorphism.
* `pushoutEquiv` identifies the push-out of the cover by `MilnorK2 F` along the Hilbert symbol
  (Gan–Gao §3.1, printed p. 204; Brylinski–Deligne, Construction 10.3) with `Cover`.

No hypothesis is made on the residue characteristic. No topology is put on the cover.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupTheory
open scoped CategoryTheory.MonObj TensorProduct commutatorElement

universe u

namespace Langlands.Covering.BrylinskiDeligne.LocalTorusCover

open KTheory Langlands.NormalizedTwoCocycle Langlands.ClassFieldTheory.Local

attribute [local instance] TorusSymbol.coefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)
  {Q : QuadraticForm ℤ (cocharacterLattice T)} (D : Bisector Q)

local notation "Points" => rationalPoints T.toGrp
local notation "Y" => cocharacterLattice T

/-- The Hilbert symbol of degree `n` as a curried bimultiplicative pairing. -/
abbrev hilbertPairing : Fˣ →* Fˣ →* rootsOfUnity n F :=
  (hilbertNormResidueSteinbergSymbol hζ).toPairing

@[simp] theorem hilbertPairing_apply (a b : Fˣ) :
    hilbertPairing hζ a b = hilbertNormResidue hζ a b :=
  rfl

/-- The pairing is the bimultiplicative Hilbert pairing `hilbertNormResiduePairing hζ`. -/
theorem hilbertPairing_eq : hilbertPairing hζ = hilbertNormResiduePairing hζ :=
  MonoidHom.ext fun _ => MonoidHom.ext fun _ => rfl

/-- The `n`-fold cover of `T(F)`: pairs of an `n`-th root of unity and a point, with the
multiplication twisted by the tensor symbol of `D` and the Hilbert symbol. -/
abbrev Cover : Type u :=
  TorusSymbol.Extension hT D.form (hilbertPairing hζ)

/-- The short exact sequence `μₙ(F) → Cover → T(F)`. -/
def groupExtension : GroupExtension (rootsOfUnity n F) (Cover hζ hT D) Points where
  inl := TorusSymbol.inclusion hT D.form (hilbertPairing hζ)
  rightHom := TorusSymbol.projection hT D.form (hilbertPairing hζ)
  inl_injective := TorusSymbol.inclusion_injective hT D.form _
  rightHom_surjective := TorusSymbol.projection_surjective hT D.form _
  range_inl_eq_ker_rightHom := TorusSymbol.range_inclusion_eq_ker_projection hT D.form _

/-- The kernel inclusion is `TorusSymbol.inclusion`. -/
theorem groupExtension_inl :
    (groupExtension hζ hT D).inl = TorusSymbol.inclusion hT D.form (hilbertPairing hζ) :=
  rfl

/-- The projection is `TorusSymbol.projection`. -/
theorem groupExtension_rightHom :
    (groupExtension hζ hT D).rightHom = TorusSymbol.projection hT D.form (hilbertPairing hζ) :=
  rfl

/-- The image of `μₙ(F)` is central. -/
theorem central :
    (groupExtension hζ hT D).inl.range ≤ Subgroup.center (Cover hζ hT D) := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  exact (TorusSymbol.inclusion_central hT D.form _ a x).symm

/-- The distinguished set-theoretic section `x ↦ (1, x)`, the section
`TorusSymbol.sectionMap` of the tensor-symbol extension. -/
def sectionMap : (groupExtension hζ hT D).Section where
  toFun := TorusSymbol.sectionMap hT D.form (hilbertPairing hζ)
  rightInverse_rightHom := TorusSymbol.projection_sectionMap hT D.form (hilbertPairing hζ)

theorem sectionMap_apply (x : Points) :
    sectionMap hζ hT D x = TorusSymbol.sectionMap hT D.form (hilbertPairing hζ) x :=
  rfl

@[simp] theorem rightHom_sectionMap (x : Points) :
    (groupExtension hζ hT D).rightHom (sectionMap hζ hT D x) = x :=
  rfl

@[simp] theorem sectionMap_one : sectionMap hζ hT D 1 = 1 :=
  rfl

/-- The cocycle on evaluated cocharacters:
`s(y(a)) s(z(b)) = (a, b)ₙ ^ D(y, z) · s(y(a) z(b))`. -/
theorem sectionMap_cocharacterPoint_mul (y z : Y) (a b : Fˣ) :
    sectionMap hζ hT D (TorusSymbol.cocharacterPoint y a) *
        sectionMap hζ hT D (TorusSymbol.cocharacterPoint z b) =
      (groupExtension hζ hT D).inl (hilbertNormResidue hζ a b ^ D.form y z) *
        sectionMap hζ hT D
          (TorusSymbol.cocharacterPoint y a * TorusSymbol.cocharacterPoint z b) := by
  have h := TorusSymbol.sectionMap_mul hT D.form (hilbertPairing hζ)
    (TorusSymbol.cocharacterPoint y a) (TorusSymbol.cocharacterPoint z b)
  rw [TorusSymbol.symbol_cocharacterPoint] at h
  exact h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hT in
/-- Evaluation of cocharacters of a split torus is additive in the cocharacter. -/
private theorem cocharacterPoint_add (y z : Y) (a : Fˣ) :
    TorusSymbol.cocharacterPoint (y + z) a =
      TorusSymbol.cocharacterPoint y a * TorusSymbol.cocharacterPoint z a := by
  apply Additive.ofMul.injective
  rw [ofMul_mul, ← TorusSymbol.unitsTensorPointEquiv_tmul hT,
    ← TorusSymbol.unitsTensorPointEquiv_tmul hT, ← TorusSymbol.unitsTensorPointEquiv_tmul hT,
    TensorProduct.tmul_add, map_add]

/-- `s(y(a)) s(z(a)) = (a, a)ₙ ^ D(y, z) · s((y + z)(a))`. -/
theorem sectionMap_mul_same_unit (y z : Y) (a : Fˣ) :
    sectionMap hζ hT D (TorusSymbol.cocharacterPoint y a) *
        sectionMap hζ hT D (TorusSymbol.cocharacterPoint z a) =
      (groupExtension hζ hT D).inl (hilbertNormResidue hζ a a ^ D.form y z) *
        sectionMap hζ hT D (TorusSymbol.cocharacterPoint (y + z) a) := by
  rw [sectionMap_cocharacterPoint_mul, cocharacterPoint_add hT]

/-- `s(y(a)) s(y(b)) = (a, b)ₙ ^ Q(y) · s(y(ab))`. -/
theorem sectionMap_mul_same_cocharacter (y : Y) (a b : Fˣ) :
    sectionMap hζ hT D (TorusSymbol.cocharacterPoint y a) *
        sectionMap hζ hT D (TorusSymbol.cocharacterPoint y b) =
      (groupExtension hζ hT D).inl (hilbertNormResidue hζ a b ^ Q y) *
        sectionMap hζ hT D (TorusSymbol.cocharacterPoint y (a * b)) := by
  rw [sectionMap_cocharacterPoint_mul, D.diagonal, (TorusSymbol.cocharacterPoint y).map_mul]

/-- The commutator of lifts of `y(a)` and `z(b)` is `(a, b)ₙ ^ B_Q(y, z)`. -/
theorem commutator_cocharacterPoint (y z : Y) (a b : Fˣ) (e f : Cover hζ hT D)
    (he : (groupExtension hζ hT D).rightHom e = TorusSymbol.cocharacterPoint y a)
    (hf : (groupExtension hζ hT D).rightHom f = TorusSymbol.cocharacterPoint z b) :
    ⁅e, f⁆ = (groupExtension hζ hT D).inl (hilbertNormResidue hζ a b ^ polarization Q y z) := by
  have h := TorusSymbol.commutator_cocharacterPoint hT D.form (hilbertPairing hζ)
    (fun a b => (hilbertNormResidueSteinbergSymbol hζ).swap a b) y z a b e f he hf
  rw [h, D.polarization_eq]
  rfl

/-- The Hilbert symbol `MilnorK2 F →* μₙ(F)` is surjective: already `a ↦ (a, π)ₙ` is, for a
uniformizer `π`. -/
theorem hilbertNormResidue_surjective :
    Function.Surjective (MilnorK2.hilbertNormResidue hζ) := by
  intro ζ
  obtain ⟨a, ha⟩ := hilbertNormResidueSurjectivity F n hζ (localUniformizer F)
    (normalizedUnitOrder_localUniformizer F) ζ
  exact ⟨MilnorK2.symbol F a (localUniformizer F),
    (MilnorK2.hilbertNormResidue_symbol hζ a _).trans ha⟩

/-- The homomorphism from the cover of `T(F)` by `MilnorK2 F` to the `n`-fold cover: the
Hilbert symbol on the kernels, the identity on `T(F)`. -/
def fromK2 : TorusK2Cover.Extension hT D →* Cover hζ hT D :=
  TorusK2Cover.pushoutMap hT D (hilbertNormResidueSteinbergSymbol hζ)

/-- On the kernels, `fromK2` is the Hilbert homomorphism `MilnorK2 F →* μₙ(F)`. -/
@[simp] theorem fromK2_inl (k : MilnorK2 F) :
    fromK2 hζ hT D ((TorusK2Cover.groupExtension hT D).inl k) =
      (groupExtension hζ hT D).inl (MilnorK2.hilbertNormResidue hζ k) :=
  TorusK2Cover.pushoutMap_inl hT D _ k

/-- `fromK2` lies over the identity of `T(F)`. -/
@[simp] theorem rightHom_fromK2 (t : TorusK2Cover.Extension hT D) :
    (groupExtension hζ hT D).rightHom (fromK2 hζ hT D t) =
      (TorusK2Cover.groupExtension hT D).rightHom t :=
  rfl

/-- `fromK2` carries the distinguished section to the distinguished section. -/
@[simp] theorem fromK2_sectionMap (x : Points) :
    fromK2 hζ hT D (TorusK2Cover.sectionMap hT D x) = sectionMap hζ hT D x :=
  TorusK2Cover.pushoutMap_sectionMap hT D _ x

/-- The `n`-fold cover is a quotient of the cover by `MilnorK2 F`. -/
theorem fromK2_surjective : Function.Surjective (fromK2 hζ hT D) :=
  TorusK2Cover.pushoutMap_surjective hT D _ (hilbertNormResidue_surjective hζ)

/-- The kernel of the map from the cover by `MilnorK2 F` is the image of the kernel of the
Hilbert symbol. -/
theorem ker_fromK2 :
    (fromK2 hζ hT D).ker =
      (MilnorK2.hilbertNormResidue hζ).ker.map (TorusK2Cover.groupExtension hT D).inl :=
  TorusK2Cover.ker_pushoutMap hT D _

/-- The `n`-fold cover is the push-out of the cover of `T(F)` by `MilnorK2 F` along the Hilbert
symbol. -/
def pushoutEquiv :
    TorusK2Cover.Pushout hT D (hilbertNormResidueSteinbergSymbol hζ) ≃* Cover hζ hT D :=
  TorusK2Cover.pushoutEquiv hT D (hilbertNormResidueSteinbergSymbol hζ)

/-- The identification with the push-out is the identity on `μₙ(F)`. -/
@[simp] theorem pushoutEquiv_inl (ζ : rootsOfUnity n F) :
    pushoutEquiv hζ hT D
        (centralPushoutInl (TorusK2Cover.groupExtension hT D) (TorusK2Cover.central hT D)
          (TorusK2Cover.liftCenter (hilbertNormResidueSteinbergSymbol hζ)) ζ) =
      (groupExtension hζ hT D).inl ζ :=
  TorusK2Cover.pushoutEquiv_inl hT D _ ζ

/-- The identification with the push-out carries the image of the cover by `MilnorK2 F` to its
image under `fromK2`. -/
@[simp] theorem pushoutEquiv_fromOld (e : TorusK2Cover.Extension hT D) :
    pushoutEquiv hζ hT D
        (centralPushoutFromOld (TorusK2Cover.groupExtension hT D) (TorusK2Cover.central hT D)
          (TorusK2Cover.liftCenter (hilbertNormResidueSteinbergSymbol hζ)) e) =
      fromK2 hζ hT D e :=
  TorusK2Cover.pushoutEquiv_fromOld hT D _ e

/-- The identification with the push-out commutes with the projections to `T(F)`. -/
theorem rightHom_pushoutEquiv
    (z : TorusK2Cover.Pushout hT D (hilbertNormResidueSteinbergSymbol hζ)) :
    (groupExtension hζ hT D).rightHom (pushoutEquiv hζ hT D z) =
      centralPushoutProjection (TorusK2Cover.groupExtension hT D) (TorusK2Cover.central hT D)
        (TorusK2Cover.liftCenter (hilbertNormResidueSteinbergSymbol hζ)) z :=
  TorusK2Cover.projection_pushoutEquiv hT D _ z

end Langlands.Covering.BrylinskiDeligne.LocalTorusCover
