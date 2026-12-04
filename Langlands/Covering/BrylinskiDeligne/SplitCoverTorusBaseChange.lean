import Langlands.GroupScheme.Reductive.SplitPinningBaseChange
import Langlands.Covering.BrylinskiDeligne.TorusK2CorootLifts
import Langlands.Covering.BrylinskiDeligne.TorusCoverBaseChange

/-! # Base change of the torus data of a split cover by `K₂`

Let `K / k` be a field extension, `p` a split pinning of a group `G` over `k` with torus `T`,
and `pK : p.BaseChange K` a base change of `p`: a split pinning of `G_K` whose torus `T'` is
identified with `T_K` by `pK.torusIso`. This module transports the data of the cover of `T(k)`
by `K₂(k)` to the corresponding data over `K`.

* The lattice identifications `cocharacterEquiv pK : X_*(T) ≃ X_*(T')` and
  `characterEquiv pK : X^*(T) ≃ X^*(T')`: base change of (co)characters followed by the inverse
  of the identification along `pK.torusIso`. They carry roots and coroots to roots and coroots,
  preserve the pairing and intertwine reflections and coreflections; `rootDatumEquiv pK` is the
  resulting equivalence of root data, and `corootLatticeEquiv pK` the identification of the
  coroot lattices, which carries simple coroots to simple coroots.
* A Weyl-invariant quadratic form `Q`, a bisector `D` of `Q` and a bisector datum `(D, η)` are
  carried to `Q.baseChange pK`, `D.baseChange pK` and `δ.baseChange pK`, the last with
  `η_K = η ∘ (corootLatticeEquiv pK)⁻¹` followed by `kˣ → Kˣ`.
* `TorusK2Cover.baseChangeTo pK δ` is the homomorphism from the cover of `T(k)` by `K₂(k)` to
  the cover of `T'(K)` by `K₂(K)`: it is `K₂(k) → K₂(K)` on the kernels, lies over the scalar
  extension `T(k) → T'(K)` of rational points (`BaseChange.torusPointMap pK`), and carries the
  coroot lifts `({η(α^∨), a}, α^∨(a))` to the coroot lifts of the base-changed bisector datum.

References: Brylinski–Deligne, *Central extensions of reductive groups by K₂*, Publ. Math.
IHÉS 94 (2001): Introduction (p. 6, functoriality in the field), §10.4 and §10.7 (pp. 70–72, the
covers over a global field and its completions) and §11 (pp. 72–78, the sections `s[n]` of
(11.1.4)–(11.1.5) and the change of maximal torus in 11.12); Gan–Gao, *The Langlands–Weissman
program for Brylinski–Deligne extensions*, Astérisque 398 (2018), §2.4–2.6 (pp. 197–202,
bisector data `(D, η)`, the incarnated cover of the torus and Proposition 2.5); Weissman,
*Covers of tori over local and global fields*, Amer. J. Math. 138 (2016), §4 (pp. 1557–1558,
the covers of a torus over a global field and its completions).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false

namespace Langlands.GroupScheme.SplitPinning.BaseChange

open Langlands.Covering.BrylinskiDeligne

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  (pK : p.BaseChange K)

/-! ### The lattice identifications -/

/-- The identification of the cocharacter lattice of the pinned torus `T` with that of the torus
of the base-changed pinning: base change of cocharacters `X_*(T) ≃ X_*(T_K)`, followed by the
inverse of the identification along `pK.torusIso`. -/
def cocharacterEquiv : cocharacterLattice p.torus ≃ₗ[ℤ] cocharacterLattice pK.pinning.torus :=
  ((cocharacterLattice.baseChangeEquiv (baseMap k K) p.torus p.isSplitTorus).trans
    (cocharacterLattice.congr pK.torusIso).symm).toIntLinearEquiv

/-- The identification of the character lattice of the pinned torus `T` with that of the torus
of the base-changed pinning: base change of characters `X^*(T) ≃ X^*(T_K)`, followed by the
inverse of the identification along `pK.torusIso`. -/
def characterEquiv : characterLattice p.torus ≃ₗ[ℤ] characterLattice pK.pinning.torus :=
  ((characterLattice.baseChangeEquiv (baseMap k K) p.torus p.isSplitTorus).trans
    (characterLattice.congr pK.torusIso).symm).toIntLinearEquiv

theorem cocharacterEquiv_apply (y : cocharacterLattice p.torus) :
    pK.cocharacterEquiv y = (cocharacterLattice.congr pK.torusIso).symm
      (cocharacterLattice.baseChange (baseMap k K) p.torus y) :=
  rfl

theorem characterEquiv_apply (χ : characterLattice p.torus) :
    pK.characterEquiv χ = (characterLattice.congr pK.torusIso).symm
      (characterLattice.baseChange (baseMap k K) p.torus χ) :=
  rfl

/-- Along `pK.torusIso`, the identified cocharacter is the base-changed cocharacter. -/
theorem congr_cocharacterEquiv (y : cocharacterLattice p.torus) :
    cocharacterLattice.congr pK.torusIso (pK.cocharacterEquiv y) =
      cocharacterLattice.baseChange (baseMap k K) p.torus y :=
  AddEquiv.apply_symm_apply _ _

/-- Along `pK.torusIso`, the identified character is the base-changed character. -/
theorem congr_characterEquiv (χ : characterLattice p.torus) :
    characterLattice.congr pK.torusIso (pK.characterEquiv χ) =
      characterLattice.baseChange (baseMap k K) p.torus χ :=
  AddEquiv.apply_symm_apply _ _

/-- The identification of cocharacter lattices carries coroots to coroots. -/
@[simp] theorem cocharacterEquiv_coroot (i : pK.pinning.rootIndex) :
    pK.cocharacterEquiv (p.rootDatum.coroot (pK.indexEquiv i)) =
      pK.pinning.rootDatum.coroot i := by
  rw [cocharacterEquiv_apply, ← pK.coroot_eq i, AddEquiv.symm_apply_apply]

/-- The identification of character lattices carries roots to roots. -/
@[simp] theorem characterEquiv_root (i : pK.pinning.rootIndex) :
    pK.characterEquiv (p.rootDatum.root (pK.indexEquiv i)) = pK.pinning.rootDatum.root i := by
  rw [characterEquiv_apply, ← pK.root_eq i, AddEquiv.symm_apply_apply]

theorem cocharacterEquiv_symm_coroot (i : pK.pinning.rootIndex) :
    pK.cocharacterEquiv.symm (pK.pinning.rootDatum.coroot i) =
      p.rootDatum.coroot (pK.indexEquiv i) := by
  rw [LinearEquiv.symm_apply_eq, cocharacterEquiv_coroot]

theorem characterEquiv_symm_root (i : pK.pinning.rootIndex) :
    pK.characterEquiv.symm (pK.pinning.rootDatum.root i) = p.rootDatum.root (pK.indexEquiv i) := by
  rw [LinearEquiv.symm_apply_eq, characterEquiv_root]

/-- The lattice identifications preserve the character/cocharacter pairing. -/
@[simp] theorem latticePairing_equiv (χ : characterLattice p.torus)
    (y : cocharacterLattice p.torus) :
    latticePairing pK.pinning.torus (pK.characterEquiv χ) (pK.cocharacterEquiv y) =
      latticePairing p.torus χ y := by
  rw [← latticePairing_congr pK.torusIso, congr_characterEquiv, congr_cocharacterEquiv,
    latticePairing_baseChange]

/-- The lattice identifications preserve the pairings of the two root data. -/
@[simp] theorem rootDatum_toLinearMap_equiv (χ : characterLattice p.torus)
    (y : cocharacterLattice p.torus) :
    pK.pinning.rootDatum.toLinearMap (pK.characterEquiv χ) (pK.cocharacterEquiv y) =
      p.rootDatum.toLinearMap χ y := by
  rw [pK.pinning.isRootDatum.1, p.isRootDatum.1, latticePairing_equiv]

theorem root'_cocharacterEquiv (i : pK.pinning.rootIndex) (y : cocharacterLattice p.torus) :
    pK.pinning.rootDatum.root' i (pK.cocharacterEquiv y) =
      p.rootDatum.root' (pK.indexEquiv i) y := by
  change pK.pinning.rootDatum.toLinearMap (pK.pinning.rootDatum.root i) (pK.cocharacterEquiv y) =
    p.rootDatum.toLinearMap (p.rootDatum.root (pK.indexEquiv i)) y
  rw [← characterEquiv_root, rootDatum_toLinearMap_equiv]

theorem coroot'_characterEquiv (i : pK.pinning.rootIndex) (χ : characterLattice p.torus) :
    pK.pinning.rootDatum.coroot' i (pK.characterEquiv χ) =
      p.rootDatum.coroot' (pK.indexEquiv i) χ := by
  change pK.pinning.rootDatum.toLinearMap (pK.characterEquiv χ) (pK.pinning.rootDatum.coroot i) =
    p.rootDatum.toLinearMap χ (p.rootDatum.coroot (pK.indexEquiv i))
  rw [← cocharacterEquiv_coroot, rootDatum_toLinearMap_equiv]

/-- The identification of cocharacter lattices intertwines the coreflections. -/
theorem cocharacterEquiv_coreflection (i : pK.pinning.rootIndex)
    (y : cocharacterLattice p.torus) :
    pK.cocharacterEquiv (p.rootDatum.coreflection (pK.indexEquiv i) y) =
      pK.pinning.rootDatum.coreflection i (pK.cocharacterEquiv y) := by
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, map_sub, map_zsmul,
    cocharacterEquiv_coroot, root'_cocharacterEquiv]

/-- The identification of character lattices intertwines the reflections. -/
theorem characterEquiv_reflection (i : pK.pinning.rootIndex) (χ : characterLattice p.torus) :
    pK.characterEquiv (p.rootDatum.reflection (pK.indexEquiv i) χ) =
      pK.pinning.rootDatum.reflection i (pK.characterEquiv χ) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_zsmul,
    characterEquiv_root, coroot'_characterEquiv]

theorem cocharacterEquiv_symm_coreflection (i : pK.pinning.rootIndex)
    (y : cocharacterLattice pK.pinning.torus) :
    pK.cocharacterEquiv.symm (pK.pinning.rootDatum.coreflection i y) =
      p.rootDatum.coreflection (pK.indexEquiv i) (pK.cocharacterEquiv.symm y) := by
  rw [LinearEquiv.symm_apply_eq, cocharacterEquiv_coreflection, LinearEquiv.apply_symm_apply]

theorem characterEquiv_symm_reflection (i : pK.pinning.rootIndex)
    (χ : characterLattice pK.pinning.torus) :
    pK.characterEquiv.symm (pK.pinning.rootDatum.reflection i χ) =
      p.rootDatum.reflection (pK.indexEquiv i) (pK.characterEquiv.symm χ) := by
  rw [LinearEquiv.symm_apply_eq, characterEquiv_reflection, LinearEquiv.apply_symm_apply]

/-! ### The equivalence of root data -/

/-- The equivalence of root data `p.rootDatum ≃ pK.pinning.rootDatum`: the identification of
character lattices on weights, the inverse identification of cocharacter lattices on coweights,
and the inverse of `pK.indexEquiv` on root indices. -/
def rootDatumEquiv : RootPairing.Equiv p.rootDatum pK.pinning.rootDatum where
  weightMap := pK.characterEquiv.toLinearMap
  coweightMap := pK.cocharacterEquiv.symm.toLinearMap
  indexEquiv := pK.indexEquiv.symm
  weight_coweight_transpose := by
    refine LinearMap.ext fun y => LinearMap.ext fun χ => ?_
    change pK.pinning.rootDatum.toLinearMap (pK.characterEquiv χ) y =
      p.rootDatum.toLinearMap χ (pK.cocharacterEquiv.symm y)
    conv_lhs => rw [← LinearEquiv.apply_symm_apply pK.cocharacterEquiv y]
    exact pK.rootDatum_toLinearMap_equiv χ _
  root_weightMap := by
    funext i
    change pK.characterEquiv (p.rootDatum.root i) = pK.pinning.rootDatum.root (pK.indexEquiv.symm i)
    rw [← characterEquiv_root, Equiv.apply_symm_apply]
  coroot_coweightMap := by
    funext i
    change pK.cocharacterEquiv.symm (pK.pinning.rootDatum.coroot i) =
      p.rootDatum.coroot (pK.indexEquiv.symm.symm i)
    rw [cocharacterEquiv_symm_coroot, Equiv.symm_symm]
  bijective_weightMap := pK.characterEquiv.bijective
  bijective_coweightMap := pK.cocharacterEquiv.symm.bijective

@[simp] theorem rootDatumEquiv_weightMap (χ : characterLattice p.torus) :
    pK.rootDatumEquiv.toHom.weightMap χ = pK.characterEquiv χ :=
  rfl

@[simp] theorem rootDatumEquiv_coweightMap (y : cocharacterLattice pK.pinning.torus) :
    pK.rootDatumEquiv.toHom.coweightMap y = pK.cocharacterEquiv.symm y :=
  rfl

@[simp] theorem rootDatumEquiv_indexEquiv :
    pK.rootDatumEquiv.indexEquiv = pK.indexEquiv.symm :=
  rfl

/-- The equivalence of root data carries the base of `p` to the base of the base-changed
pinning: a root index is simple for `p` exactly when its image is simple for `pK.pinning`. -/
theorem mem_base_support_iff (i : p.rootIndex) :
    i ∈ p.base.support ↔ pK.rootDatumEquiv.indexEquiv i ∈ pK.pinning.base.support := by
  rw [rootDatumEquiv_indexEquiv, pK.simple_iff, Equiv.apply_symm_apply]

/-! ### The coroot lattices -/

/-- The identification of cocharacter lattices carries the coroot lattice of `p` onto the coroot
lattice of the base-changed pinning. -/
theorem map_corootLattice :
    (CorootLattice p).map pK.cocharacterEquiv.toLinearMap = CorootLattice pK.pinning := by
  change (Submodule.span ℤ (Set.range p.rootDatum.coroot)).map pK.cocharacterEquiv.toLinearMap =
    Submodule.span ℤ (Set.range pK.pinning.rootDatum.coroot)
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨pK.indexEquiv.symm j, ?_⟩
    rw [← cocharacterEquiv_coroot, Equiv.apply_symm_apply]
    rfl
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨pK.indexEquiv i, rfl⟩, pK.cocharacterEquiv_coroot i⟩

/-- The identification `Y_sc ≃ Y'_sc` of the coroot lattices induced by the identification of
cocharacter lattices. -/
def corootLatticeEquiv : CorootLattice p ≃ₗ[ℤ] CorootLattice pK.pinning :=
  (pK.cocharacterEquiv.submoduleMap (CorootLattice p)).trans
    (LinearEquiv.ofEq _ _ pK.map_corootLattice)

@[simp] theorem corootLatticeInclusion_corootLatticeEquiv (y : CorootLattice p) :
    corootLatticeInclusion pK.pinning (pK.corootLatticeEquiv y) =
      pK.cocharacterEquiv (corootLatticeInclusion p y) :=
  rfl

/-- The identification of coroot lattices carries simple coroots to simple coroots. -/
@[simp] theorem corootLatticeEquiv_simpleCorootBasis (i : pK.pinning.base.support) :
    pK.corootLatticeEquiv (simpleCorootBasis p (pK.simpleEquiv i)) =
      simpleCorootBasis pK.pinning i := by
  apply Subtype.ext
  exact (pK.corootLatticeInclusion_corootLatticeEquiv _).trans (by
    rw [corootLatticeInclusion_simpleCorootBasis, coe_simpleEquiv, cocharacterEquiv_coroot,
      ← corootLatticeInclusion_simpleCorootBasis]
    rfl)

theorem corootLatticeEquiv_symm_simpleCorootBasis (i : pK.pinning.base.support) :
    pK.corootLatticeEquiv.symm (simpleCorootBasis pK.pinning i) =
      simpleCorootBasis p (pK.simpleEquiv i) := by
  rw [LinearEquiv.symm_apply_eq, corootLatticeEquiv_simpleCorootBasis]

/-- The simple-coroot basis of `p`, carried to the coroot lattice of the base-changed pinning,
is the simple-coroot basis of `pK.pinning`, reindexed along the correspondence of simple roots. -/
theorem simpleCorootBasis_map :
    (simpleCorootBasis p).map pK.corootLatticeEquiv =
      (simpleCorootBasis pK.pinning).reindex pK.simpleEquiv := by
  ext j
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply, ← corootLatticeEquiv_simpleCorootBasis,
    Equiv.apply_symm_apply]

/-! ### Rational points of the tori -/

private theorem map_cocharacterPoint {T T' : CommGroupScheme (Spec (CommRingCat.of K))}
    (f : T ⟶ T') (y : cocharacterLattice T) (a : Kˣ) :
    rationalPoints.map (CommGroupScheme.groupHom f) (TorusSymbol.cocharacterPoint y a) =
      TorusSymbol.cocharacterPoint (y ≫ f) a := by
  simp only [TorusSymbol.cocharacterPoint, MonoidHom.comp_apply, rationalPoints.map_apply,
    Category.assoc]
  rfl

/-- The scalar extension of torus points sends `y(a)` to `y'(a)` for the identified cocharacter
`y'` and the image of `a` in `Kˣ`. -/
@[simp] theorem torusPointMap_cocharacterPoint (y : cocharacterLattice p.torus) (a : kˣ) :
    pK.torusPointMap (TorusSymbol.cocharacterPoint y a) =
      TorusSymbol.cocharacterPoint (pK.cocharacterEquiv y)
        (Units.map (algebraMap k K).toMonoidHom a) := by
  have h : pK.torusPointMap (TorusSymbol.cocharacterPoint y a) =
      rationalPoints.map (CommGroupScheme.groupHom pK.torusIso.inv)
        (TorusSymbol.pointBaseChange K p.isSplitTorus (TorusSymbol.cocharacterPoint y a)) := by
    rw [TorusSymbol.pointBaseChange_apply]
    rfl
  rw [h, TorusSymbol.pointBaseChange_cocharacterPoint, map_cocharacterPoint]
  rfl

/-- The map of rational points of split tori induced by `kˣ → Kˣ` and the identification of
cocharacter lattices is the scalar extension `T(k) → T'(K)` of rational points. -/
theorem pointMap_eq_torusPointMap :
    TorusSymbol.pointMap (Units.map (algebraMap k K).toMonoidHom) pK.cocharacterEquiv.toLinearMap
      p.isSplitTorus = pK.torusPointMap :=
  MonoidHom.eq_of_eqOn_dense (TorusSymbol.closure_cocharacterPoint_eq_top p.isSplitTorus) (by
    rintro _ ⟨y, a, rfl⟩
    rw [TorusSymbol.pointMap_cocharacterPoint, torusPointMap_cocharacterPoint]
    rfl)

/-- The scalar extension of rational points of the pinned tori is injective. -/
theorem torusPointMap_injective : Function.Injective pK.torusPointMap := by
  rw [← pointMap_eq_torusPointMap]
  exact TorusSymbol.pointMap_injective_of_linearEquiv p.isSplitTorus _ pK.pinning.isSplitTorus
    (Units.map_injective (algebraMap k K).injective) pK.cocharacterEquiv

end Langlands.GroupScheme.SplitPinning.BaseChange

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.KTheory

attribute [local instance] TorusSymbol.coefficientAction

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  (pK : p.BaseChange K)

/-! ### Quadratic forms, bisectors and bisector data -/

/-- The Weyl-invariant quadratic form `Q ∘ (cocharacterEquiv pK)⁻¹` on the cocharacter lattice of
the base-changed pinning. -/
def WeylInvariantQuadraticForm.baseChange (Q : WeylInvariantQuadraticForm p) :
    WeylInvariantQuadraticForm pK.pinning where
  form := Q.form.comp pK.cocharacterEquiv.symm.toLinearMap
  weyl_invariant := by
    rw [isWeylInvariant_iff_coreflection]
    intro i y
    change Q.form (pK.cocharacterEquiv.symm (pK.pinning.rootDatum.coreflection i y)) =
      Q.form (pK.cocharacterEquiv.symm y)
    rw [pK.cocharacterEquiv_symm_coreflection,
      (isWeylInvariant_iff_coreflection p Q.form).mp Q.weyl_invariant]

namespace WeylInvariantQuadraticForm

variable (Q : WeylInvariantQuadraticForm p)

theorem baseChange_form_apply (y : cocharacterLattice pK.pinning.torus) :
    (Q.baseChange pK).form y = Q.form (pK.cocharacterEquiv.symm y) :=
  rfl

@[simp] theorem baseChange_form_cocharacterEquiv (y : cocharacterLattice p.torus) :
    (Q.baseChange pK).form (pK.cocharacterEquiv y) = Q.form y := by
  rw [baseChange_form_apply, LinearEquiv.symm_apply_apply]

/-- The polarization of the base-changed form corresponds to the polarization of `Q`. -/
@[simp] theorem polarization_baseChange_cocharacterEquiv (y z : cocharacterLattice p.torus) :
    polarization (Q.baseChange pK).form (pK.cocharacterEquiv y) (pK.cocharacterEquiv z) =
      polarization Q.form y z := by
  rw [polarization_apply, polarization_apply, ← map_add, baseChange_form_cocharacterEquiv,
    baseChange_form_cocharacterEquiv, baseChange_form_cocharacterEquiv]

end WeylInvariantQuadraticForm

/-- A bisector `D` of `Q`, carried to the bisector `D ∘ ((cocharacterEquiv pK)⁻¹ × (cocharacterEquiv
pK)⁻¹)` of the base-changed quadratic form. -/
def Bisector.baseChange {Q : WeylInvariantQuadraticForm p} (D : Bisector Q.form) :
    Bisector (Q.baseChange pK).form where
  form := D.form.compl₁₂ pK.cocharacterEquiv.symm.toLinearMap pK.cocharacterEquiv.symm.toLinearMap
  diagonal y := D.diagonal (pK.cocharacterEquiv.symm y)

namespace Bisector

variable {Q : WeylInvariantQuadraticForm p} (D : Bisector Q.form)

theorem baseChange_form_apply (y z : cocharacterLattice pK.pinning.torus) :
    (D.baseChange pK).form y z =
      D.form (pK.cocharacterEquiv.symm y) (pK.cocharacterEquiv.symm z) :=
  rfl

@[simp] theorem baseChange_form_cocharacterEquiv (y z : cocharacterLattice p.torus) :
    (D.baseChange pK).form (pK.cocharacterEquiv y) (pK.cocharacterEquiv z) = D.form y z := by
  rw [baseChange_form_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Bisector

/-- A bisector datum `(D, η)` for `Q`, carried to the bisector datum for the base-changed form:
the base-changed bisector, and `η_K = j ∘ η ∘ (corootLatticeEquiv pK)⁻¹` for the inclusion
`j : kˣ → Kˣ`. -/
def BisectorDatum.baseChange {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q) :
    BisectorDatum pK.pinning (Q.baseChange pK) where
  bisector := δ.bisector.baseChange pK
  eta := (Units.map (algebraMap k K).toMonoidHom).comp
    (δ.eta.comp (AddMonoidHom.toMultiplicative pK.corootLatticeEquiv.symm.toLinearMap.toAddMonoidHom))

namespace BisectorDatum

variable {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q)

@[simp] theorem baseChange_bisector : (δ.baseChange pK).bisector = δ.bisector.baseChange pK :=
  rfl

theorem baseChange_eta_apply (y : Multiplicative (CorootLattice pK.pinning)) :
    (δ.baseChange pK).eta y = Units.map (algebraMap k K).toMonoidHom
      (δ.eta (Multiplicative.ofAdd (pK.corootLatticeEquiv.symm y.toAdd))) :=
  rfl

@[simp] theorem baseChange_eta_corootLatticeEquiv (y : CorootLattice p) :
    (δ.baseChange pK).eta (Multiplicative.ofAdd (pK.corootLatticeEquiv y)) =
      Units.map (algebraMap k K).toMonoidHom (δ.eta (Multiplicative.ofAdd y)) := by
  rw [baseChange_eta_apply, toAdd_ofAdd, LinearEquiv.symm_apply_apply]

/-- At a simple coroot of the base-changed pinning, `η_K` is the image in `Kˣ` of the value of
`η` at the corresponding simple coroot of `p`. -/
theorem baseChange_eta_simpleCorootBasis (i : pK.pinning.base.support) :
    (δ.baseChange pK).eta (Multiplicative.ofAdd (simpleCorootBasis pK.pinning i)) =
      Units.map (algebraMap k K).toMonoidHom
        (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p (pK.simpleEquiv i)))) := by
  rw [← pK.corootLatticeEquiv_simpleCorootBasis i, baseChange_eta_corootLatticeEquiv]

end BisectorDatum

/-! ### Change of field of the torus cover by `K₂` -/

namespace TorusK2Cover

variable {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q)

/-- **Change of field of the torus cover.** The homomorphism from the cover of `T(k)` by `K₂(k)`
attached to the bisector of `δ` to the cover of `T'(K)` by `K₂(K)` attached to the base-changed
bisector, induced by `kˣ → Kˣ`, the identification of cocharacter lattices and
`K₂(k) → K₂(K)`: `(α, x) ↦ (α_K, x_K)`. -/
def baseChangeTo :
    Extension p.isSplitTorus δ.bisector →*
      Extension pK.pinning.isSplitTorus (δ.baseChange pK).bisector :=
  TorusSymbol.extensionMap (Units.map (algebraMap k K).toMonoidHom)
    pK.cocharacterEquiv.toLinearMap p.isSplitTorus pK.pinning.isSplitTorus δ.bisector.form
    (MilnorK2.symbol k).toPairing (δ.baseChange pK).bisector.form (MilnorK2.symbol K).toPairing
    (MilnorK2.map (algebraMap k K)) (Bisector.baseChange_form_cocharacterEquiv pK δ.bisector)
    fun _ _ => rfl

/-- On the kernels the change of field is the homomorphism `K₂(k) → K₂(K)`. -/
@[simp] theorem baseChangeTo_inl (α : MilnorK2 k) :
    baseChangeTo pK δ ((groupExtension p.isSplitTorus δ.bisector).inl α) =
      (groupExtension pK.pinning.isSplitTorus (δ.baseChange pK).bisector).inl
        (MilnorK2.map (algebraMap k K) α) :=
  TorusSymbol.extensionMap_inclusion _ _ _ _ _ _ _ _ _ _ _ α

theorem baseChangeTo_left (t : Extension p.isSplitTorus δ.bisector) :
    (baseChangeTo pK δ t).left = MilnorK2.map (algebraMap k K) t.left :=
  TorusSymbol.extensionMap_left _ _ _ _ _ _ _ _ _ _ _ t

/-- The change of field of the covers lies over the scalar extension `T(k) → T'(K)` of rational
points. -/
theorem rightHom_baseChangeTo (t : Extension p.isSplitTorus δ.bisector) :
    (groupExtension pK.pinning.isSplitTorus (δ.baseChange pK).bisector).rightHom
        (baseChangeTo pK δ t) =
      pK.torusPointMap ((groupExtension p.isSplitTorus δ.bisector).rightHom t) := by
  rw [← SplitPinning.BaseChange.pointMap_eq_torusPointMap]
  rfl

/-- The change of field carries the distinguished section to the distinguished section. -/
@[simp] theorem baseChangeTo_sectionMap (x : rationalPoints p.torus.toGrp) :
    baseChangeTo pK δ (sectionMap p.isSplitTorus δ.bisector x) =
      sectionMap pK.pinning.isSplitTorus (δ.baseChange pK).bisector (pK.torusPointMap x) := by
  rw [← SplitPinning.BaseChange.pointMap_eq_torusPointMap]
  exact TorusSymbol.extensionMap_sectionMap _ _ _ _ _ _ _ _ _ _ _ x

end TorusK2Cover

namespace BisectorDatum

variable {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q)

/-- **The coroot lifts correspond.** For a simple index `i` of the base-changed pinning and
`a ∈ kˣ`, the change of field sends the lift `({η(α^∨), a}, α^∨(a))` of `p` at `a`, for the
corresponding simple coroot `α^∨`, to the lift `({η_K(α'^∨), j a}, α'^∨(j a))` of the
base-changed bisector datum at the image `j a` of `a` in `Kˣ`. -/
@[simp] theorem baseChangeTo_torusCorootLift (i : pK.pinning.base.support) (a : kˣ) :
    TorusK2Cover.baseChangeTo pK δ (δ.torusCorootLift (pK.simpleEquiv i) a) =
      (δ.baseChange pK).torusCorootLift i (Units.map (algebraMap k K).toMonoidHom a) := by
  apply Langlands.NormalizedTwoCocycle.Extension.ext
  · rw [TorusK2Cover.baseChangeTo_left, torusCorootLift_left, torusCorootLift_left,
      MilnorK2.map_symbol, baseChange_eta_simpleCorootBasis]
    rfl
  · change TorusSymbol.pointMap (Units.map (algebraMap k K).toMonoidHom)
        pK.cocharacterEquiv.toLinearMap p.isSplitTorus
        (TorusSymbol.cocharacterPoint (p.rootDatum.coroot (pK.simpleEquiv i)) a) =
      TorusSymbol.cocharacterPoint (pK.pinning.rootDatum.coroot i)
        (Units.map (algebraMap k K).toMonoidHom a)
    rw [TorusSymbol.pointMap_cocharacterPoint, SplitPinning.BaseChange.coe_simpleEquiv,
      LinearEquiv.coe_coe, SplitPinning.BaseChange.cocharacterEquiv_coroot]

end BisectorDatum

end Langlands.Covering.BrylinskiDeligne
