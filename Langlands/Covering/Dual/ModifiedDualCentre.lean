import Langlands.Covering.Dual.ModifiedDualGroup
import Langlands.GroupScheme.Torus.KernelDiagonalizable
import Langlands.GroupScheme.Torus.EndomorphismDichotomy

/-! # The diagonalizable model for the centre of the pinned dual group of a cover

The roots of the dual modified datum `dualModifiedRootDatum P Q n hn hQ` are the scaled coroots
`nᵢ αᵢ∨` in the congruence lattice `Y_{Q,n}`. Their integral span is the sublattice
`Y^{sc}_{Q,n}` and the full quotient `Y_{Q,n} / Y^{sc}_{Q,n}`, torsion included, is
`modifiedDualCentreLattice`. Over any field `k`, `modifiedDualCentreModel` is the diagonalizable
group `D(Y_{Q,n} / Y^{sc}_{Q,n})`. Restriction of characters along the quotient map is the
homomorphism `modifiedDualCentreToTorus` into the split torus `D(Y_{Q,n})`, the torus of
`modifiedDualPinning`, and its composite with the inclusion of that maximal torus is
`modifiedDualCentreHom`, a closed subgroup of the pinned dual group `modifiedDualGroup`.

On points over any test scheme `U` over `k`, the model is the group of characters of
`Y_{Q,n} / Y^{sc}_{Q,n}` with values in the global units of `U`, and the map to the torus
identifies it with the characters of `Y_{Q,n}` trivial on every scaled coroot, equivalently the
points of the torus at which every root of the pinned dual group takes the value `1`. Over `ℂ`
this is the formula `Z(Ĝ) = Hom(Y_{Q,n} / Y^{sc}_{Q,n}, ℂˣ)` of Gan–Gao §5.1. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module
open Langlands.Covering.BrylinskiDeligne
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Covering.Dual

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
  (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

section Lattice

/-- The sublattice `Y^{sc}_{Q,n}` of `Y_{Q,n}`: the integral span of the roots of the dual
modified datum, which are the scaled coroots `nᵢ αᵢ∨`. -/
abbrev scaledCorootSpan : Submodule ℤ (congruenceLattice Q.polarBilin n) :=
  (dualModifiedRootDatum P Q n hn hQ).rootSpan ℤ

theorem modifiedCoroot_mem_scaledCorootSpan (i : ι) :
    modifiedCoroot P Q n hn hQ i ∈ scaledCorootSpan P Q n hn hQ :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The character group `Y_{Q,n} / Y^{sc}_{Q,n}` of the centre model: the full quotient of the
congruence lattice by the span of the scaled coroots, with its torsion. -/
abbrev modifiedDualCentreLattice : Type u :=
  congruenceLattice Q.polarBilin n ⧸ scaledCorootSpan P Q n hn hQ

/-- The quotient map `Y_{Q,n} → Y_{Q,n} / Y^{sc}_{Q,n}`. -/
abbrev modifiedDualCentreQuotient :
    congruenceLattice Q.polarBilin n →+ modifiedDualCentreLattice P Q n hn hQ :=
  (scaledCorootSpan P Q n hn hQ).mkQ.toAddMonoidHom

theorem modifiedDualCentreQuotient_surjective :
    Function.Surjective (modifiedDualCentreQuotient P Q n hn hQ) :=
  Submodule.mkQ_surjective _

theorem modifiedDualCentreQuotient_modifiedCoroot (i : ι) :
    modifiedDualCentreQuotient P Q n hn hQ (modifiedCoroot P Q n hn hQ i) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (modifiedCoroot_mem_scaledCorootSpan P Q n hn hQ i)

end Lattice

section Characters

variable (M : Type*) [CommGroup M]

/-- The characters of `Y_{Q,n}` with values in a commutative group `M` that are trivial on every
scaled coroot `nᵢ αᵢ∨`. -/
def scaledCorootAnnihilator :
    Subgroup (Multiplicative (congruenceLattice Q.polarBilin n) →* M) where
  carrier := {χ | ∀ i, χ (.ofAdd (modifiedCoroot P Q n hn hQ i)) = 1}
  mul_mem' := by
    intro χ ψ hχ hψ i
    simp only [Set.mem_ofPred_eq, MonoidHom.mul_apply] at hχ hψ ⊢
    rw [hχ i, hψ i, mul_one]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro χ hχ i
    simp only [Set.mem_ofPred_eq, MonoidHom.inv_apply] at hχ ⊢
    rw [hχ i, inv_one]

omit [Finite ι] [P.IsReduced] [Module.Finite ℤ Y] in
variable {M} in
theorem mem_scaledCorootAnnihilator_iff
    (χ : Multiplicative (congruenceLattice Q.polarBilin n) →* M) :
    χ ∈ scaledCorootAnnihilator P Q n hn hQ M ↔
      ∀ i, χ (.ofAdd (modifiedCoroot P Q n hn hQ i)) = 1 :=
  Iff.rfl

variable {M} in
/-- A character trivial on every scaled coroot is trivial on their span `Y^{sc}_{Q,n}`. -/
theorem scaledCorootSpan_le_ker {χ : Multiplicative (congruenceLattice Q.polarBilin n) →* M}
    (hχ : χ ∈ scaledCorootAnnihilator P Q n hn hQ M) :
    scaledCorootSpan P Q n hn hQ ≤ LinearMap.ker (MonoidHom.toAdditiveRight χ).toIntLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  change Additive.ofMul (χ (.ofAdd (modifiedCoroot P Q n hn hQ i))) = 0
  rw [hχ i]
  rfl

/-- The characters of `Y_{Q,n} / Y^{sc}_{Q,n}` are the characters of `Y_{Q,n}` trivial on every
scaled coroot, by composition with the quotient map. -/
def modifiedDualCentreCharEquiv :
    (Multiplicative (modifiedDualCentreLattice P Q n hn hQ) →* M) ≃*
      scaledCorootAnnihilator P Q n hn hQ M where
  toFun ψ := ⟨ψ.comp (AddMonoidHom.toMultiplicative (modifiedDualCentreQuotient P Q n hn hQ)),
    fun i => by
      change ψ (.ofAdd (modifiedDualCentreQuotient P Q n hn hQ (modifiedCoroot P Q n hn hQ i))) = 1
      rw [modifiedDualCentreQuotient_modifiedCoroot, ofAdd_zero, map_one]⟩
  invFun χ := AddMonoidHom.toMultiplicativeLeft
    ((scaledCorootSpan P Q n hn hQ).liftQ (MonoidHom.toAdditiveRight χ.1).toIntLinearMap
      (scaledCorootSpan_le_ker P Q n hn hQ χ.2)).toAddMonoidHom
  left_inv ψ := by
    apply MonoidHom.ext
    intro c
    induction c using Multiplicative.rec with
    | ofAdd c =>
      induction c using Submodule.Quotient.induction_on with
      | H y => rfl
  right_inv χ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    rfl
  map_mul' _ _ := rfl

@[simp]
theorem modifiedDualCentreCharEquiv_apply
    (ψ : Multiplicative (modifiedDualCentreLattice P Q n hn hQ) →* M)
    (y : congruenceLattice Q.polarBilin n) :
    (modifiedDualCentreCharEquiv P Q n hn hQ M ψ : Multiplicative _ →* M) (.ofAdd y) =
      ψ (.ofAdd (modifiedDualCentreQuotient P Q n hn hQ y)) :=
  rfl

end Characters

section Model

variable (k : Type u) [Field k]

/-- The diagonalizable group `D(Y_{Q,n} / Y^{sc}_{Q,n})` over the field `k`, the model for the
centre of the pinned dual group. -/
abbrev modifiedDualCentreModel : CommGroupScheme (Spec (CommRingCat.of k)) :=
  Diagonalizable.groupScheme (CommRingCat.of k) (modifiedDualCentreLattice P Q n hn hQ)

/-- The homomorphism from the centre model to the split torus `D(Y_{Q,n})`: restriction of
characters along the quotient map `Y_{Q,n} → Y_{Q,n} / Y^{sc}_{Q,n}`. -/
abbrev modifiedDualCentreToTorus :
    (modifiedDualCentreModel P Q n hn hQ k).toGrp ⟶
      (Diagonalizable.groupScheme (CommRingCat.of k) (congruenceLattice Q.polarBilin n)).toGrp :=
  Diagonalizable.restrictMap (CommRingCat.of k) (modifiedDualCentreQuotient P Q n hn hQ)

/-- The centre model is a closed subgroup of the split torus `D(Y_{Q,n})`. -/
theorem isClosedSubgroup_modifiedDualCentreToTorus :
    IsClosedSubgroup (modifiedDualCentreToTorus P Q n hn hQ k) :=
  Diagonalizable.isClosedImmersion_restrictMap _ _
    (modifiedDualCentreQuotient_surjective P Q n hn hQ)

variable (b : P.Base)

/-- The homomorphism from the centre model into the pinned dual group: the map to the split
torus `D(Y_{Q,n})` followed by the inclusion of the maximal torus of `modifiedDualPinning`. -/
abbrev modifiedDualCentreHom :
    (modifiedDualCentreModel P Q n hn hQ k).toGrp ⟶ modifiedDualGroup P Q n hn hQ b k :=
  modifiedDualCentreToTorus P Q n hn hQ k ≫ (modifiedDualPinning P Q n hn hQ b k).inclusion

theorem modifiedDualCentreHom_eq :
    modifiedDualCentreHom P Q n hn hQ k b =
      modifiedDualCentreToTorus P Q n hn hQ k ≫ (modifiedDualPinning P Q n hn hQ b k).inclusion :=
  rfl

/-- The centre model is a closed subgroup of the pinned dual group. -/
theorem isClosedSubgroup_modifiedDualCentreHom :
    IsClosedSubgroup (modifiedDualCentreHom P Q n hn hQ k b) := by
  have : IsClosedImmersion (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom.left :=
    isClosedSubgroup_modifiedDualCentreToTorus P Q n hn hQ k
  have : IsClosedImmersion (modifiedDualPinning P Q n hn hQ b k).inclusion.hom.hom.left :=
    (modifiedDualPinning P Q n hn hQ b k).isMaximalTorus.2.1
  change IsClosedImmersion ((modifiedDualCentreToTorus P Q n hn hQ k).hom.hom.left ≫
    (modifiedDualPinning P Q n hn hQ b k).inclusion.hom.hom.left)
  infer_instance

end Model

section Points

open scoped CategoryTheory.MonObj

variable (k : Type u) [Field k] (U : Over (Spec (CommRingCat.of k)))

/-- The points of the centre model over a test scheme `U` over `k` are the characters of
`Y_{Q,n} / Y^{sc}_{Q,n}` with values in the global units of `U`. -/
def modifiedDualCentrePointsEquiv :
    (U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X) ≃*
      (Multiplicative (modifiedDualCentreLattice P Q n hn hQ) →* (Γ(U.left, ⊤))ˣ) :=
  Diagonalizable.characterPointsEquiv (CommRingCat.of k) (modifiedDualCentreLattice P Q n hn hQ) U

variable {U} in
theorem modifiedDualCentrePointsEquiv_naturality {U' : Over (Spec (CommRingCat.of k))}
    (f : U' ⟶ U) (x : U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X)
    (c : modifiedDualCentreLattice P Q n hn hQ) :
    modifiedDualCentrePointsEquiv P Q n hn hQ k U' (f ≫ x) (.ofAdd c) =
      Units.map f.left.appTop.hom.toMonoidHom
        (modifiedDualCentrePointsEquiv P Q n hn hQ k U x (.ofAdd c)) :=
  Diagonalizable.characterPointsEquiv_naturality _ _ f x c

/-- On points, the map to the torus `D(Y_{Q,n})` composes a character of
`Y_{Q,n} / Y^{sc}_{Q,n}` with the quotient map. -/
theorem characterPointsEquiv_modifiedDualCentreToTorus
    (x : U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X) (y : congruenceLattice Q.polarBilin n) :
    Diagonalizable.characterPointsEquiv (CommRingCat.of k) (congruenceLattice Q.polarBilin n) U
        (x ≫ (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom) (.ofAdd y) =
      modifiedDualCentrePointsEquiv P Q n hn hQ k U x
        (.ofAdd (modifiedDualCentreQuotient P Q n hn hQ y)) :=
  Diagonalizable.pointsEquiv_restrictMap _ _ x y

/-- The points of the centre model over `U` are the characters of `Y_{Q,n}` with values in the
global units of `U` that are trivial on every scaled coroot. -/
def modifiedDualCentreAnnihilatorEquiv :
    (U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X) ≃*
      scaledCorootAnnihilator P Q n hn hQ (Γ(U.left, ⊤))ˣ :=
  (modifiedDualCentrePointsEquiv P Q n hn hQ k U).trans
    (modifiedDualCentreCharEquiv P Q n hn hQ _)

/-- The character of the image in `D(Y_{Q,n})` of a point of the centre model is the character
given by `modifiedDualCentreAnnihilatorEquiv`. -/
theorem characterPointsEquiv_modifiedDualCentreToTorus_eq
    (x : U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X) :
    Diagonalizable.characterPointsEquiv (CommRingCat.of k) (congruenceLattice Q.polarBilin n) U
        (x ≫ (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom) =
      (modifiedDualCentreAnnihilatorEquiv P Q n hn hQ k U x : Multiplicative _ →* _) := by
  apply MonoidHom.ext
  intro y
  exact characterPointsEquiv_modifiedDualCentreToTorus P Q n hn hQ k U x y.toAdd

/-- The map to the torus is injective on the points over every test scheme. -/
theorem modifiedDualCentreToTorus_points_injective :
    Function.Injective fun x : U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X =>
      x ≫ (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom := by
  intro x x' h
  apply (modifiedDualCentreAnnihilatorEquiv P Q n hn hQ k U).injective
  apply Subtype.ext
  rw [← characterPointsEquiv_modifiedDualCentreToTorus_eq,
    ← characterPointsEquiv_modifiedDualCentreToTorus_eq]
  exact congrArg _ h

/-- A point of the torus `D(Y_{Q,n})` over `U` comes from the centre model exactly when its
character is trivial on every scaled coroot. -/
theorem exists_modifiedDualCentreToTorus_iff
    (t : U ⟶ (Diagonalizable.groupScheme (CommRingCat.of k) (congruenceLattice Q.polarBilin n)).X) :
    (∃ x : U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X,
        x ≫ (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom = t) ↔
      Diagonalizable.characterPointsEquiv (CommRingCat.of k) (congruenceLattice Q.polarBilin n) U
          t ∈ scaledCorootAnnihilator P Q n hn hQ (Γ(U.left, ⊤))ˣ := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [characterPointsEquiv_modifiedDualCentreToTorus_eq]
    exact (modifiedDualCentreAnnihilatorEquiv P Q n hn hQ k U x).2
  · intro h
    refine ⟨(modifiedDualCentreAnnihilatorEquiv P Q n hn hQ k U).symm ⟨_, h⟩, ?_⟩
    apply (Diagonalizable.characterPointsEquiv (CommRingCat.of k)
      (congruenceLattice Q.polarBilin n) U).injective
    rw [characterPointsEquiv_modifiedDualCentreToTorus_eq, MulEquiv.apply_symm_apply]

variable (b : P.Base)

/-- In terms of the actual roots of the pinned dual group: a point over `U` of its split maximal
torus comes from the centre model exactly when every root of `modifiedDualPinning` takes the value
`1` at it. -/
theorem exists_modifiedDualCentreToTorus_iff_root
    (t : U ⟶ (modifiedDualPinning P Q n hn hQ b k).torus.X) :
    (∃ x : U ⟶ (modifiedDualCentreModel P Q n hn hQ k).X,
        x ≫ (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom = t) ↔
      ∀ i, Gm.pointsEquiv _ U (t ≫ (CommGroupScheme.groupHom
        ((modifiedDualPinning P Q n hn hQ b k).rootDatum.root i)).hom.hom) = 1 := by
  rw [exists_modifiedDualCentreToTorus_iff]
  refine forall_congr' fun i => ?_
  rw [modifiedDualPinning_root, gmPoints_charOf]
  rfl

end Points

end Langlands.Covering.Dual
