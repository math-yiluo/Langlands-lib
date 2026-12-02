import Langlands.Covering.BrylinskiDeligne.FundamentalExtension
import Langlands.Covering.Dual.ModifiedDualCentreReduction
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof

/-! # The dual group of a Brylinski–Deligne cover and the characters of its centre

For a split pinning `p` of `G` over `F`, a Weyl-invariant quadratic form `Q` and a positive
integer `n`, the dual group of the degree-`n` cover is the pinned split group over a field `k`
with the dual of the modified root datum (Gan–Gao §5.1). Its centre is the diagonalizable group
`D(Y_{Q,n}/Y^sc_{Q,n})`, and over `ℂ` the characters of `Y_{Q,n}/Y^sc_{Q,n}` give the central
points of the dual group. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance] SplitPinning.isReduced

/-- The cocharacter lattice of the split maximal torus of a pinning is finitely generated. -/
local instance finiteCocharacterLattice {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {p : SplitPinning G} :
    Module.Finite ℤ (cocharacterLattice p.torus) :=
  p.isSplitTorus.finite_cocharacterLattice

section General

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} (Q : WeylInvariantQuadraticForm p) (n : ℕ) [NeZero n]

section Field

variable (k : Type u) [Field k]

/-- The dual group of the degree-`n` cover attached to `Q`, over a field `k`: the pinned split
group whose root datum is the dual of the modified root datum, with roots the modified coroots
`n_α α∨` in `Y_{Q,n}` (Gan–Gao §5.1). -/
abbrev dualGroup : GroupScheme (Spec (CommRingCat.of k)) :=
  Dual.modifiedDualGroup p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection p.base k

/-- The pinning of the dual group. -/
abbrev dualPinning : SplitPinning (dualGroup Q n k) :=
  Dual.modifiedDualPinning p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection
    p.base k

/-- The diagonalizable group `D(Y_{Q,n}/Y^sc_{Q,n})` over `k`. -/
abbrev dualCentre : CommGroupScheme (Spec (CommRingCat.of k)) :=
  Dual.modifiedDualCentreModel p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection k

/-- The closed embedding of `D(Y_{Q,n}/Y^sc_{Q,n})` into the dual group through its maximal torus. -/
abbrev dualCentreHom : (dualCentre Q n k).toGrp ⟶ dualGroup Q n k :=
  Dual.modifiedDualCentreHom p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection k
    p.base

/-- `D(Y_{Q,n}/Y^sc_{Q,n})` is the scheme-theoretic centre of the dual group. -/
theorem isSchemeTheoreticCenter_dualCentreHom :
    IsSchemeTheoreticCenter (dualCentreHom Q n k) :=
  Dual.isSchemeTheoreticCenter_modifiedDualCentreHom _ _ _ _ _ k _ splitRootKernelCenter

/-- The embedding of `D(Y_{Q,n}/Y^sc_{Q,n})` into the dual group is central. -/
theorem isCentral_dualCentreHom : IsCentral (dualCentreHom Q n k) :=
  (isSchemeTheoreticCenter_dualCentreHom Q n k).isCentral

/-- The `k`-points of `D(Y_{Q,n}/Y^sc_{Q,n})` are the characters of `Y_{Q,n}/Y^sc_{Q,n}` with
values in `kˣ`. -/
def dualCentrePointsEquiv :
    rationalPoints (dualCentre Q n k).toGrp ≃*
      (Multiplicative (Dual.modifiedDualCentreLattice p.rootDatum Q.form n
        (Nat.pos_of_neZero n) Q.form_coreflection) →* kˣ) :=
  (Dual.modifiedDualCentrePointsEquiv _ _ _ _ _ k (Over.mk (𝟙 _))).trans
    (MulEquiv.monoidHomCongrRight
      (Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv))

end Field

/-- The sublattice `Y^sc_{Q,n}` is the span of the modified coroots, which become roots in
the dual modified datum. -/
theorem modifiedCorootLattice_eq_scaledCorootSpan :
    modifiedCorootLattice Q n =
      Dual.scaledCorootSpan p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection :=
  rfl

/-- The characters of `Y_{Q,n}/Y^sc_{Q,n}`, written with the lattices of the pinning and with
those of the dual modified datum. -/
def latticeQuotientCharacterEquiv :
    LatticeQuotientCharacter Q n ≃*
      (Multiplicative (Dual.modifiedDualCentreLattice p.rootDatum Q.form n
        (Nat.pos_of_neZero n) Q.form_coreflection) →* ℂˣ) :=
  MulEquiv.refl _

end General

section Complex

variable {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} (Q : WeylInvariantQuadraticForm p) (n : ℕ) [NeZero n]

/-- The complex points of the dual group of the degree-`n` cover attached to `Q`. -/
abbrev DualGroupPoints : Type :=
  rationalPoints (dualGroup Q n ℂ)

/-- A character of `Y_{Q,n}/Y^sc_{Q,n}` as a complex point of `D(Y_{Q,n}/Y^sc_{Q,n})`, mapped into
the centre of the dual group. This homomorphism is used to push out the fundamental extension
(Gan–Gao §5.1–5.2). -/
def dualCentreCharacter :
    LatticeQuotientCharacter Q n →* Subgroup.center (DualGroupPoints Q n) :=
  let toPoints : LatticeQuotientCharacter Q n ≃* rationalPoints (dualCentre Q n ℂ).toGrp :=
    (latticeQuotientCharacterEquiv Q n).trans (dualCentrePointsEquiv Q n ℂ).symm
  ((rationalPoints.map (dualCentreHom Q n ℂ)).comp toPoints.toMonoidHom).codRestrict
    (Subgroup.center (DualGroupPoints Q n))
    (fun χ => (isCentral_dualCentreHom Q n ℂ).map_mem_center (toPoints χ))

theorem coe_dualCentreCharacter (χ : LatticeQuotientCharacter Q n) :
    (dualCentreCharacter Q n χ : DualGroupPoints Q n) =
      (dualCentrePointsEquiv Q n ℂ).symm (latticeQuotientCharacterEquiv Q n χ) ≫
        (dualCentreHom Q n ℂ).hom.hom :=
  rfl

/-- Distinct characters give distinct central points. -/
theorem dualCentreCharacter_injective : Function.Injective (dualCentreCharacter Q n) := by
  intro χ ψ h
  have h' := congrArg Subtype.val h
  rw [coe_dualCentreCharacter, coe_dualCentreCharacter] at h'
  have : Mono (dualCentreHom Q n ℂ).hom.hom := by
    have : IsClosedImmersion (dualCentreHom Q n ℂ).hom.hom.left :=
      (isSchemeTheoreticCenter_dualCentreHom Q n ℂ).1
    exact Over.mono_of_mono_left _
  have h'' := (cancel_mono _).mp h'
  exact (latticeQuotientCharacterEquiv Q n).injective
    ((dualCentrePointsEquiv Q n ℂ).symm.injective h'')

end Complex

end Langlands.Covering.BrylinskiDeligne
