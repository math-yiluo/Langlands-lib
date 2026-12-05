import Langlands.Covering.BrylinskiDeligne.LocalGlobalLGroup
import Langlands.Covering.BrylinskiDeligne.DualGroup
import Langlands.GroupScheme.Reductive.PinnedIsomorphismExistence
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # The dual group of a Brylinski–Deligne cover does not change under base change

Let `K / k` be a field extension, `p` a split pinning over `k`, `pK : p.BaseChange K` a base change
of `p` and `Q` a Weyl-invariant quadratic form for `p`. The identification `Y' ≃ Y` of cocharacter
lattices restricts to an identification `Y'_{Q_K,n} ≃ Y_{Q,n}` of congruence lattices, which
carries modified coroots to modified coroots and is compatible with the divided roots. It is
therefore an equivalence of the dual modified root data, matching the simple indices. By the
isomorphism theorem for pinned split reductive groups (`SplitPinning.isoOfRootDatumEquiv`) it
lifts to an isomorphism of the pinned dual groups over every field. On complex points this gives
`dualGroupPointsBaseChange : DualGroupPoints (Q.baseChange pK) n ≃* DualGroupPoints Q n`, and the
isomorphism carries the central point of a character `ψ` of `Y'_{Q_K,n}/Y'^sc_{Q_K,n}` to the
central point of `ψ` composed with `Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance] SplitPinning.isReduced

/-- The cocharacter lattice of the split maximal torus of a pinning is finitely generated. -/
local instance finiteCocharacterLatticeOfPinning {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {p : SplitPinning G} :
    Module.Finite ℤ (cocharacterLattice p.torus) :=
  p.isSplitTorus.finite_cocharacterLattice

section RootDatum

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  (pK : p.BaseChange K) (Q : WeylInvariantQuadraticForm p) (n : ℕ)

/-- The identification `Y_{Q,n} ≃ Y'_{Q_K,n}` of congruence lattices
(`congruenceLatticeBaseChange`), with both lattices written through `QuadraticMap.polarBilin` as
in the dual modified root data. -/
def dualLatticeBaseChange :
    congruenceLattice Q.form.polarBilin n ≃ₗ[ℤ]
      congruenceLattice (Q.baseChange pK).form.polarBilin n :=
  congruenceLatticeBaseChange pK Q n

@[simp] theorem coe_dualLatticeBaseChange (y : congruenceLattice Q.form.polarBilin n) :
    (dualLatticeBaseChange pK Q n y : cocharacterLattice pK.pinning.torus) =
      pK.cocharacterEquiv y :=
  rfl

variable [NeZero n]

theorem dualLatticeBaseChange_modifiedCoroot (i : pK.pinning.rootIndex) :
    dualLatticeBaseChange pK Q n
        (Dual.modifiedCoroot p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection
          (pK.indexEquiv i)) =
      Dual.modifiedCoroot pK.pinning.rootDatum (Q.baseChange pK).form n (Nat.pos_of_neZero n)
        (Q.baseChange pK).form_coreflection i :=
  congruenceLatticeBaseChange_modifiedCoroot pK Q n i

/-- The equivalence of the dual modified root data of `(Q_K, n)` and of `(Q, n)`: on characters
the identification `Y'_{Q_K,n} ≃ Y_{Q,n}` of congruence lattices (inverse of
`dualLatticeBaseChange`), on cocharacters its transpose, and `pK.indexEquiv` on root
indices. -/
def dualRootDatumBaseChange :
    RootPairing.Equiv
      (Dual.dualModifiedRootDatum pK.pinning.rootDatum (Q.baseChange pK).form n
        (Nat.pos_of_neZero n) (Q.baseChange pK).form_coreflection)
      (Dual.dualModifiedRootDatum p.rootDatum Q.form n (Nat.pos_of_neZero n)
        Q.form_coreflection) where
  weightMap := (dualLatticeBaseChange pK Q n).symm.toLinearMap
  coweightMap := (dualLatticeBaseChange pK Q n).symm.dualMap.toLinearMap
  indexEquiv := pK.indexEquiv
  weight_coweight_transpose := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  root_weightMap := by
    funext i
    change (dualLatticeBaseChange pK Q n).symm
        (Dual.modifiedCoroot pK.pinning.rootDatum (Q.baseChange pK).form n (Nat.pos_of_neZero n)
          (Q.baseChange pK).form_coreflection i) =
      Dual.modifiedCoroot p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection
        (pK.indexEquiv i)
    rw [LinearEquiv.symm_apply_eq, dualLatticeBaseChange_modifiedCoroot]
  coroot_coweightMap := by
    funext j
    refine LinearMap.ext fun y => ?_
    change Dual.modifiedRoot p.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection j
        ((dualLatticeBaseChange pK Q n).symm y) =
      Dual.modifiedRoot pK.pinning.rootDatum (Q.baseChange pK).form n (Nat.pos_of_neZero n)
        (Q.baseChange pK).form_coreflection (pK.indexEquiv.symm j) y
    have hs := corootScale_baseChange pK Q (n : ℤ) (pK.indexEquiv.symm j)
    rw [Equiv.apply_symm_apply] at hs
    apply mul_left_cancel₀ (Dual.corootScale_pos p.rootDatum Q.form (n : ℤ)
      (Int.natCast_pos.mpr (Nat.pos_of_neZero n)) j).ne'
    rw [Dual.corootScale_mul_modifiedRoot_apply, ← hs, Dual.corootScale_mul_modifiedRoot_apply]
    have hy : (y : cocharacterLattice pK.pinning.torus) =
        pK.cocharacterEquiv
          ((dualLatticeBaseChange pK Q n).symm y : cocharacterLattice p.torus) := by
      rw [← coe_dualLatticeBaseChange, LinearEquiv.apply_symm_apply]
    rw [hy, SplitPinning.BaseChange.root'_cocharacterEquiv, Equiv.apply_symm_apply]
  bijective_weightMap := LinearEquiv.bijective _
  bijective_coweightMap := LinearEquiv.bijective _

@[simp] theorem dualRootDatumBaseChange_weightMap
    (y : congruenceLattice (Q.baseChange pK).form.polarBilin n) :
    (dualRootDatumBaseChange pK Q n).toHom.weightMap y = (dualLatticeBaseChange pK Q n).symm y :=
  rfl

@[simp] theorem dualRootDatumBaseChange_indexEquiv :
    (dualRootDatumBaseChange pK Q n).indexEquiv = pK.indexEquiv :=
  rfl

variable (k' : Type u) [Field k']

/-- A root index of the pinned dual group of `(Q, n)` is simple exactly when it is simple for
`p`. -/
theorem dualPinning_mem_base_support_iff (a : p.rootIndex) :
    a ∈ (dualPinning Q n k').base.support ↔ a ∈ p.base.support :=
  Dual.modifiedDualPinning_simple_iff p.rootDatum Q.form n (Nat.pos_of_neZero n)
    Q.form_coreflection p.base k' a

/-- The equivalence of the root data of the pinned dual groups of `(Q_K, n)` and of `(Q, n)`
over `k'`: `dualRootDatumBaseChange` transported along the identifications of the root data of
the pinned dual groups with the dual modified root data (`Dual.modifiedDualPinningEquiv`). -/
def dualPinningRootDatumBaseChange :
    RootPairing.Equiv (dualPinning (Q.baseChange pK) n k').rootDatum
      (dualPinning Q n k').rootDatum :=
  (RootPairing.Equiv.symm _ _
      (Dual.modifiedDualPinningEquiv p.rootDatum Q.form n (Nat.pos_of_neZero n)
        Q.form_coreflection p.base k')).comp
    ((dualRootDatumBaseChange pK Q n).comp
      (Dual.modifiedDualPinningEquiv pK.pinning.rootDatum (Q.baseChange pK).form n
        (Nat.pos_of_neZero n) (Q.baseChange pK).form_coreflection pK.pinning.base k'))

@[simp] theorem dualPinningRootDatumBaseChange_indexEquiv (a : pK.pinning.rootIndex) :
    (dualPinningRootDatumBaseChange pK Q n k').indexEquiv a = pK.indexEquiv a :=
  rfl

/-- The equivalence of root data matches the simple indices of the two pinned dual groups. -/
theorem dualPinningRootDatumBaseChange_mem_base_support_iff (a : pK.pinning.rootIndex) :
    a ∈ (dualPinning (Q.baseChange pK) n k').base.support ↔
      (dualPinningRootDatumBaseChange pK Q n k').indexEquiv a ∈
        (dualPinning Q n k').base.support :=
  (dualPinning_mem_base_support_iff (Q.baseChange pK) n k' a).trans
    ((pK.simple_iff a).trans (dualPinning_mem_base_support_iff Q n k' (pK.indexEquiv a)).symm)

/-- The isomorphism of pinned dual groups over `k'` lifting `dualPinningRootDatumBaseChange`
(`SplitPinning.isoOfRootDatumEquiv`). -/
def dualPinningBaseChangeIso :
    SplitPinning.Iso (dualPinning (Q.baseChange pK) n k') (dualPinning Q n k') :=
  SplitPinning.isoOfRootDatumEquiv _ _ (dualPinningRootDatumBaseChange pK Q n k')
    (dualPinningRootDatumBaseChange_mem_base_support_iff pK Q n k')

/-- The equivalence of root data sends the character of the image in `Y'_{Q_K,n}` of
`y ∈ Y_{Q,n}` to the character of `y`. -/
theorem dualPinningRootDatumBaseChange_weightMap_charOf
    (y : congruenceLattice Q.form.polarBilin n) :
    (dualPinningRootDatumBaseChange pK Q n k').toHom.weightMap
        (SplitExistence.ChevalleyData.charOf k' (dualLatticeBaseChange pK Q n y)) =
      SplitExistence.ChevalleyData.charOf k' y := by
  have h1 := congrArg
    (fun z => (Dual.modifiedDualPinningEquiv p.rootDatum Q.form n (Nat.pos_of_neZero n)
      Q.form_coreflection p.base k').weightEquiv.symm ((dualLatticeBaseChange pK Q n).symm z))
    (Dual.modifiedDualPinningEquiv_weightMap_charOf pK.pinning.rootDatum (Q.baseChange pK).form n
      (Nat.pos_of_neZero n) (Q.baseChange pK).form_coreflection pK.pinning.base k'
      (dualLatticeBaseChange pK Q n y))
  have h2 : (Dual.modifiedDualPinningEquiv p.rootDatum Q.form n (Nat.pos_of_neZero n)
      Q.form_coreflection p.base k').weightEquiv.symm y =
        SplitExistence.ChevalleyData.charOf k' y :=
    (LinearEquiv.symm_apply_eq _).2
      (Dual.modifiedDualPinningEquiv_weightMap_charOf p.rootDatum Q.form n (Nat.pos_of_neZero n)
        Q.form_coreflection p.base k' y).symm
  refine h1.trans ?_
  dsimp only
  rw [LinearEquiv.symm_apply_apply]
  exact h2

/-- On characters of the maximal tori, the isomorphism of pinned dual groups sends the character
of `y ∈ Y_{Q,n}` to the character of its image in `Y'_{Q_K,n}`. -/
theorem dualPinningBaseChangeIso_charOf (y : congruenceLattice Q.form.polarBilin n) :
    (characterLattice.congr (dualPinningBaseChangeIso pK Q n k').torusIso).symm
        (SplitExistence.ChevalleyData.charOf k' y) =
      SplitExistence.ChevalleyData.charOf k' (dualLatticeBaseChange pK Q n y) := by
  have h := SplitPinning.isoOfRootDatumEquiv_character _ _
    (dualPinningRootDatumBaseChange pK Q n k')
    (dualPinningRootDatumBaseChange_mem_base_support_iff pK Q n k')
  refine (AddEquiv.symm_apply_eq _).2 ?_
  exact ((DFunLike.congr_fun h _).trans
    (dualPinningRootDatumBaseChange_weightMap_charOf pK Q n k' y)).symm

end RootDatum

open SplitExistence.ChevalleyData in
/-- If a homomorphism `f : D(X) → D(X')` of split tori pulls the character of `ξ ∈ X'` back to the
character of `ξ' ∈ X`, then `ξ` evaluated on the image of a point is `ξ'` evaluated on the
point. -/
private theorem torusPointsEquiv_comp_eq {k : Type u} [Field k] {X X' : Type u}
    [AddCommGroup X] [AddCommGroup X'] {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ (Tk (X := X) k).toGrp.X) (f : Tk (X := X) k ⟶ Tk (X := X') k) (ξ : X') (ξ' : X)
    (h : f ≫ charOf k ξ = charOf k ξ') :
    torusPointsEquiv k T (x ≫ (CommGroupScheme.groupHom f).hom.hom) (.ofAdd ξ) =
      torusPointsEquiv k T x (.ofAdd ξ') := by
  rw [← gmPoints_charOf, ← gmPoints_charOf, ← h, comp_groupHom_comp]

/-- Composition along a commutative square. -/
private theorem comp_eq_of_square {C : Type*} [Category C] {P A A' T T' H H' : C}
    {a : P ⟶ A} {t : A ⟶ T} {i : T ⟶ H} {g : H ⟶ H'} {b : P ⟶ A'} {t' : A' ⟶ T'}
    {i' : T' ⟶ H'} {s : T ⟶ T'} (hsq : i ≫ g = s ≫ i') (h : (a ≫ t) ≫ s = b ≫ t') :
    (a ≫ (t ≫ i)) ≫ g = b ≫ (t' ≫ i') := by
  simp only [Category.assoc] at h ⊢
  rw [hsq, reassoc_of% h]

section Points

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  (pK : p.BaseChange K) (Q : WeylInvariantQuadraticForm p) (n : ℕ) [NeZero n]

/-- The isomorphism of the complex points of the dual groups of `(Q_K, n)` and of `(Q, n)`
induced by `dualPinningBaseChangeIso`. -/
def dualGroupPointsBaseChange : DualGroupPoints (Q.baseChange pK) n ≃* DualGroupPoints Q n :=
  rationalPoints.mapEquiv (dualPinningBaseChangeIso pK Q n ℂ).groupIso

theorem dualGroupPointsBaseChange_apply (x : DualGroupPoints (Q.baseChange pK) n) :
    dualGroupPointsBaseChange pK Q n x =
      x ≫ (dualPinningBaseChangeIso pK Q n ℂ).groupIso.hom.hom.hom :=
  rfl

/-- On points of the maximal torus `D(Y'_{Q_K,n})`, the torus isomorphism of
`dualPinningBaseChangeIso` evaluates the character of `y ∈ Y_{Q,n}` as the character of its image
in `Y'_{Q_K,n}`. -/
theorem characterPointsEquiv_dualPinningBaseChangeIso_torusIso
    (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      (Diagonalizable.groupScheme (CommRingCat.of ℂ)
        (congruenceLattice (Q.baseChange pK).form.polarBilin n)).X)
    (y : congruenceLattice Q.form.polarBilin n) :
    Diagonalizable.characterPointsEquiv (CommRingCat.of ℂ)
        (congruenceLattice Q.form.polarBilin n) _
        (x ≫ (CommGroupScheme.groupHom
          (dualPinningBaseChangeIso pK Q n ℂ).torusIso.hom).hom.hom) (.ofAdd y) =
      Diagonalizable.characterPointsEquiv (CommRingCat.of ℂ)
        (congruenceLattice (Q.baseChange pK).form.polarBilin n) _ x
        (.ofAdd (dualLatticeBaseChange pK Q n y)) := by
  have h3 := dualPinningBaseChangeIso_charOf pK Q n ℂ y
  rw [characterLattice.congr_symm_apply] at h3
  exact torusPointsEquiv_comp_eq (X := congruenceLattice (Q.baseChange pK).form.polarBilin n)
    (X' := congruenceLattice Q.form.polarBilin n) x
    (dualPinningBaseChangeIso pK Q n ℂ).torusIso.hom y (dualLatticeBaseChange pK Q n y) h3

/-- The global-section units of the point of `D(Y_{Q,n}/Y^sc_{Q,n})` attached to a character
`χ` of `Y_{Q,n}/Y^sc_{Q,n}`, read in `ℂˣ`, are the values of `χ`. -/
theorem modifiedDualCentrePointsEquiv_dualCentrePointsEquiv_symm
    (χ : LatticeQuotientCharacter Q n)
    (c : Multiplicative (Dual.modifiedDualCentreLattice p.rootDatum Q.form n
      (Nat.pos_of_neZero n) Q.form_coreflection)) :
    Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv
        (Dual.modifiedDualCentrePointsEquiv p.rootDatum Q.form n (Nat.pos_of_neZero n)
          Q.form_coreflection ℂ (Over.mk (𝟙 _))
          ((dualCentrePointsEquiv Q n ℂ).symm (latticeQuotientCharacterEquiv Q n χ)) c) =
      χ c :=
  DFunLike.congr_fun ((dualCentrePointsEquiv Q n ℂ).apply_symm_apply _) c

/-- In the maximal torus `D(Y_{Q,n})`, the torus isomorphism of `dualPinningBaseChangeIso` carries
the central point of a character `ψ` of `Y'_{Q_K,n}/Y'^sc_{Q_K,n}` to the central point of `ψ`
composed with `Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}`. -/
theorem dualCentrePoint_torusIso_baseChange (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    ((dualCentrePointsEquiv (Q.baseChange pK) n ℂ).symm
          (latticeQuotientCharacterEquiv (Q.baseChange pK) n ψ) ≫
        (Dual.modifiedDualCentreToTorus pK.pinning.rootDatum (Q.baseChange pK).form n
          (Nat.pos_of_neZero n) (Q.baseChange pK).form_coreflection ℂ).hom.hom) ≫
      (CommGroupScheme.groupHom (dualPinningBaseChangeIso pK Q n ℂ).torusIso.hom).hom.hom =
    (dualCentrePointsEquiv Q n ℂ).symm
        (latticeQuotientCharacterEquiv Q n (latticeQuotientCharacterBaseChange pK Q n ψ)) ≫
      (Dual.modifiedDualCentreToTorus p.rootDatum Q.form n (Nat.pos_of_neZero n)
        Q.form_coreflection ℂ).hom.hom := by
  apply (Diagonalizable.characterPointsEquiv (CommRingCat.of ℂ)
    (congruenceLattice Q.form.polarBilin n) _).injective
  refine MonoidHom.ext fun z => ?_
  induction z using Multiplicative.rec with
  | ofAdd y =>
    refine ((characterPointsEquiv_dualPinningBaseChangeIso_torusIso pK Q n _ y).trans
      (Dual.characterPointsEquiv_modifiedDualCentreToTorus pK.pinning.rootDatum
        (Q.baseChange pK).form n (Nat.pos_of_neZero n) (Q.baseChange pK).form_coreflection ℂ _ _
        _)).trans
      (Eq.trans ?_ (Dual.characterPointsEquiv_modifiedDualCentreToTorus p.rootDatum Q.form n
        (Nat.pos_of_neZero n) Q.form_coreflection ℂ _ _ y).symm)
    apply (Units.mapEquiv
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv).injective
    refine ((modifiedDualCentrePointsEquiv_dualCentrePointsEquiv_symm (Q.baseChange pK) n ψ
      _).trans ?_).trans (modifiedDualCentrePointsEquiv_dualCentrePointsEquiv_symm Q n
        (latticeQuotientCharacterBaseChange pK Q n ψ) _).symm
    rfl

/-- The isomorphism of complex points of the dual groups carries the central point of a character
`ψ` of `Y'_{Q_K,n}/Y'^sc_{Q_K,n}` to the central point of `ψ` composed with the identification
`Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}`. -/
theorem dualGroupPointsBaseChange_dualCentreCharacter
    (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    dualGroupPointsBaseChange pK Q n
        (dualCentreCharacter (Q.baseChange pK) n ψ : DualGroupPoints (Q.baseChange pK) n) =
      (dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ) :
        DualGroupPoints Q n) := by
  have hsq : (dualPinning (Q.baseChange pK) n ℂ).inclusion.hom.hom ≫
      (dualPinningBaseChangeIso pK Q n ℂ).groupIso.hom.hom.hom =
      (CommGroupScheme.groupHom (dualPinningBaseChangeIso pK Q n ℂ).torusIso.hom).hom.hom ≫
        (dualPinning Q n ℂ).inclusion.hom.hom :=
    congrArg (fun f => f.hom.hom) (dualPinningBaseChangeIso pK Q n ℂ).square
  have h := comp_eq_of_square hsq (dualCentrePoint_torusIso_baseChange pK Q n ψ)
  rw [dualGroupPointsBaseChange_apply, coe_dualCentreCharacter, coe_dualCentreCharacter]
  exact h

end Points

end Langlands.Covering.BrylinskiDeligne
