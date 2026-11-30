import Langlands.GroupScheme.SplitExistence.PinnedChevalleyModel

/-! # A pinned Chevalley group attached to a based reduced root datum

For a reduced root datum `P` with finitely many roots, a finitely generated free character
lattice `X` and a base `b`, every Chevalley group built from integral Chevalley data on `(P, b)`
over a field `k` carries a pinning on its torus `D(X)`. Its actual root datum is the transport
`chevDatum k P` of `P`, with the same root indices, and its simple indices are those of `b`.
Choosing integral Chevalley Lie data and a Chevalley group gives one such pinned group for
every based datum. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.SplitExistence

set_option backward.isDefEq.respectTransparency false

namespace ChevalleyData

section Datum

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (k : Type u) [Field k]
  (P : RootDatum J X Y) [Module.Finite ℤ X] [Module.Free ℤ X]

/-- The transport `chevDatum k P` of a reduced root datum is reduced. -/
theorem isReduced_chevDatum [P.IsReduced] : (chevDatum k P).IsReduced where
  eq_or_eq_neg i j h := by
    let e := (chevDatumEquiv k P).weightEquiv
    have he : ![(chevDatum k P).root i, (chevDatum k P).root j] =
        e ∘ ![P.root i, P.root j] := by
      funext a
      fin_cases a <;> rfl
    rw [he] at h
    have hdep : ¬ LinearIndependent ℤ ![P.root i, P.root j] :=
      fun hi => h (hi.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective))
    change e (P.root i) = e (P.root j) ∨ e (P.root i) = -e (P.root j)
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) i j hdep with hi | hi
    · exact Or.inl (congrArg e hi)
    · exact Or.inr ((congrArg e hi).trans (e.map_neg _))

/-- The transported base `b.map (chevDatumEquiv k P)` has the same simple indices as `b`. -/
theorem support_map_chevDatumEquiv (b : P.Base) :
    (b.map (chevDatumEquiv k P)).support = b.support := by
  classical
  rw [RootPairing.Base.support_map_eq]
  ext a
  simp [chevDatumEquiv, rootPairingMapEquiv]

end Datum

section Pinning

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {P : RootDatum J X Y} {b : P.Base} {D : ChevalleyData P b}

/-- The structure morphism of a Chevalley group is affine. -/
instance ChevGroup.isAffineHom_H (M : D.ChevGroup k) : IsAffineHom M.H.X.hom := M.affine

variable (M : D.ChevGroup k)

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of k) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

variable [Finite J] [P.IsReduced] [Module.Finite ℤ X] [Module.Free ℤ X]

/-- The pinning of a Chevalley group on its torus `D(X)`: the actual root datum is
`chevDatum k P`, indexed by the roots of `P`, the base is the transport of `b`, and each
simple-root Lie trivialization is the differential of the corresponding root map in the
standard epsilon coordinate of `𝔾ₐ`. -/
abbrev ChevGroup.splitPinning : SplitPinning M.H where
  isConnectedReductive := M.isConnectedReductive
  torus := Tk (X := X) k
  inclusion := M.t
  isSplitTorus := isSplitTorus_Tk k P
  isMaximalTorus := M.isMaximalTorus
  rootIndex := J
  rootDatum := chevDatum k P
  isRootDatum := M.isRootDatumOf
  isReduced := isReduced_chevDatum k P
  base := b.map (chevDatumEquiv k P)
  pinning.trivialization a :=
    (LocalSplitCell.gaLieEquiv k).trans
      (RelativeRoot.representedRootLieEquiv (isSplitTorus_Tk k P) M.t
        ((chevDatum k P).ne_zero a)
        (by rw [chevDatum_root]; exact M.hasNoHigherRoots_charOf a)
        (by rw [chevDatum_root]; exact M.represents_root a))

theorem ChevGroup.splitPinning_base_support : M.splitPinning.base.support = b.support :=
  support_map_chevDatumEquiv k P b

/-- A root index is simple for the pinning exactly when it is simple for `b`. -/
theorem ChevGroup.splitPinning_simple_iff (a : J) :
    a ∈ M.splitPinning.base.support ↔ a ∈ b.support := by
  rw [M.splitPinning_base_support]

theorem ChevGroup.splitPinning_root (a : J) :
    M.splitPinning.rootDatum.root a = charOf k (P.root a) :=
  chevDatum_root k P a

theorem ChevGroup.splitPinning_coroot (a : J) :
    M.splitPinning.rootDatum.coroot a = cocharEquiv k P (P.coroot a) :=
  rfl

/-- The pinning pairs the characters and cocharacters of `D(X)` by the lattice pairing. -/
theorem ChevGroup.splitPinning_toLinearMap :
    M.splitPinning.rootDatum.toLinearMap = latticePairing (Tk (X := X) k) :=
  chevDatum_toLinearMap k P

/-- The pinning vector at a simple root is the differential of the root map. -/
theorem ChevGroup.splitPinning_rootVector (a : M.splitPinning.base.support) :
    M.splitPinning.pinning.rootVector a =
      Lie.targetMapLinear (M.u a.val) (CommRingCat.of k) (VectorGroup.standardEpsilon k) := by
  change Lie.targetMapLinear (M.u a.val) k (LocalSplitCell.gaLieEquiv k 1) = _
  rw [LocalSplitCell.gaLieEquiv_one]

/-- The identification of the actual root datum of the pinning with `P`, on the same root
indices. -/
def ChevGroup.splitPinningEquiv : RootPairing.Equiv M.splitPinning.rootDatum P :=
  (chevDatumEquiv k P).symm

@[simp]
theorem ChevGroup.splitPinningEquiv_indexEquiv (a : J) : M.splitPinningEquiv.indexEquiv a = a :=
  rfl

/-- The identification sends the character `charOf k x` of `D(X)` to `x`. -/
@[simp]
theorem ChevGroup.splitPinningEquiv_weightMap_charOf (x : X) :
    M.splitPinningEquiv.weightMap (charOf k x) = x := by
  change (chevDatumEquiv k P).weightEquiv.symm (charOf k x) = x
  rw [← charEquiv_apply]
  exact (chevDatumEquiv k P).weightEquiv_symm_weightMap x

/-- Under the identification of root data, the base of the pinning is `b`. -/
theorem ChevGroup.splitPinning_base_map : M.splitPinning.base.map M.splitPinningEquiv = b := by
  classical
  have h : (M.splitPinning.base.map M.splitPinningEquiv).support = b.support := by
    rw [RootPairing.Base.support_map_eq, M.splitPinning_base_support]
    ext a
    simp only [Finset.mem_image]
    exact ⟨fun ⟨c, hc, hca⟩ => by rw [← hca]; exact hc, fun h => ⟨a, h, rfl⟩⟩
  revert h
  generalize M.splitPinning.base.map M.splitPinningEquiv = c
  intro h
  cases c
  cases b
  cases h
  rfl

end Pinning

section Choice

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Finite J] [Module.Finite ℤ X]
  (k : Type u) [Field k] (P : RootDatum J X Y) [P.IsReduced] (b : P.Base)

/-- Integral Chevalley Lie data chosen for a based reduced root datum. -/
def basedLieData : ChevalleyLieData P b :=
  Classical.choice (nonempty_chevalleyLieData P b)

/-- A Chevalley group over `k` chosen for the chosen Lie data of `(P, b)`. -/
def basedChevGroup : (basedLieData P b).toChevalleyData.ChevGroup k :=
  Classical.choice ((basedLieData P b).toChevalleyData.nonempty_chevGroup k)

/-- The connected reductive group over `k` chosen for the based datum `(P, b)`. -/
abbrev basedGroup : GroupScheme (Spec (CommRingCat.of k)) :=
  (basedChevGroup k P b).H

/-- The pinning of the chosen group on its torus `D(X)`, with root datum `chevDatum k P`
and simple indices those of `b`. -/
abbrev basedPinning [Module.Free ℤ X] : SplitPinning (basedGroup k P b) :=
  (basedChevGroup k P b).splitPinning

end Choice

end ChevalleyData

end Langlands.GroupScheme.SplitExistence
