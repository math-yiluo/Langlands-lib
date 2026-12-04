import Langlands.Covering.BrylinskiDeligne.MatsumotoKernel
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergTorusAction
import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Langlands.Covering.BrylinskiDeligne.TorusK2Cover
import Langlands.Covering.Dual.CorootScale
import Langlands.GroupScheme.Rational.PieceTorusCharacter
import Langlands.KTheory.MilnorK2Laws
import Langlands.LinearAlgebra.FiniteCartanDiagram
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Torus defects of the pinned Steinberg group under changes of root length

`PinnedSteinbergDefect.defect` is the torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` at a
root `α`, as an element of the kernel of `pinnedSteinbergProjection`.

When the pinned projection is a universal central extension, the character action
at a coroot point is conjugation by the corresponding torus word
(`conj_torusWord_rootGenerator`), a lift of a conjugation of rank-one pairs
transforms the defects (`defect_eq_of_conjugation`), and the commutator of two
torus words is an inverse defect (`commutator_torusWord_torusWord`, Matsumoto 1969,
Lemma 5.4(c); Steinberg, *Lectures on Chevalley Groups*, Lemma 37(d), (f)).

`map_defect_of_long_simple` transfers a Milnor-symbol formula
`φ(d_α(a, b)) = {a, b}^{Q(α^∨)}` from the long simple roots to every root, and
`exists_normalized_kernelHom` produces such a `φ` from a Matsumoto kernel
comparison at the long simple roots. `SymplecticSteinbergK2.toMilnorK2` is the
quotient map from the symplectic cocycle group to Milnor `K₂`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2

open Langlands.KTheory

/-- The quotient of the symplectic cocycle group given by the bilinear Milnor symbol. -/
def toMilnorK2 (k : Type*) [Field k] : SymplecticSteinbergK2 k →* MilnorK2 k :=
  let s := MilnorK2.symbol k
  let c := s.toPairing
  lift {
    toFun := s
    cocycle a b d := by
      simp only [s.map_mul_left, s.map_mul_right]
      ac_rfl
    one_one := by
      change c 1 1 = 1
      simp
    inv_inv a b := by
      change c a b = c a⁻¹ b⁻¹
      rw [map_inv c, MonoidHom.inv_apply, map_inv, inv_inv]
    one_sub_mul a b ha := by
      rw [s.map_mul_right, s.steinberg a (oneSubUnit a ha) (by
        rw [coe_oneSubUnit, add_comm, sub_add_cancel]), one_mul] }

@[simp]
theorem toMilnorK2_symbol {k : Type*} [Field k] (a b : kˣ) :
    toMilnorK2 k (symbol a b) = MilnorK2.symbol k a b :=
  lift_symbol _ a b

end Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2

namespace Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupTheory Langlands.KTheory

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : p.rootDatum.IsReduced := p.isReduced
local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

variable {D : ChevalleyLieData p.rootDatum p.base}
  (M : D.toChevalleyData.ChevGroup k) (r : SteinbergRank)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

local notation "P" => p.rootDatum
local notation "S" => chevalleySteinbergData D r
local notation "π" => pinnedSteinbergProjection p M r
local notation "X" => SteinbergGroup.rootGenerator (F := k) S
local notation "H" => SteinbergGroup.torusWord (F := k) S
set_option quotPrecheck false in
local notation "ψ" => rationalPoints.map (p.chevalleyIso M).groupIso.hom

private theorem projection_model_torusWord (α : p.rootIndex) (a : kˣ) :
    π (H α a) = ψ (M.corootPt α a) := by
  rw [pinnedSteinbergProjection, MonoidHom.comp_apply, chevalleySteinbergProjection_torusWord]

private theorem projection_model_rootGenerator (α : p.rootIndex) (t : k) :
    π (X α t) = ψ (M.steinbergX α t) :=
  pinnedSteinbergProjection_rootGenerator p M r α t

private theorem projection_torusWord (α : p.rootIndex) (a : kˣ) :
    π (H α a) =
      rationalPoints.map p.inclusion (p.torusCocharacterPoint (p.rootDatum.coroot α) a) := by
  rw [pinnedSteinbergProjection_torusWord, p.corootHom_hom_hom, ← Category.assoc]
  rfl

/-- A torus defect as an element of the kernel of the pinned Steinberg projection. -/
def defect (α : p.rootIndex) (a b : kˣ) : (π).ker :=
  ⟨SteinbergGroup.torusDefect S α a b, by
    change π (H α a * H α b * (H α (a * b))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, projection_torusWord, projection_torusWord,
      projection_torusWord]
    let c := (rationalPoints.map p.inclusion).comp (p.torusCocharacterPoint (p.rootDatum.coroot α))
    change c a * c b * (c (a * b))⁻¹ = 1
    rw [← map_mul, mul_inv_cancel]⟩

variable (h : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection p M r))

include h in
private theorem conj_torusWord (α : p.rootIndex) (a : kˣ) :
    MulAut.conj (H α a) =
      pinnedSteinbergTorusAction p (D := D) r (p.torusCocharacterPoint (p.rootDatum.coroot α) a) := by
  let t := p.torusCocharacterPoint (p.rootDatum.coroot α) a
  have hlift := h.liftAut_unique (MulAut.conj (rationalPoints.map p.inclusion t))
    (MulAut.conj (H α a)) (fun e => by
      simp only [MulAut.conj_apply, map_mul, map_inv, projection_torusWord, t])
  exact hlift.trans (pinnedSteinbergTorusAction_eq_liftAut p M r h t).symm

private theorem coroot_character (α β : p.rootIndex) (a : kˣ) :
    (pinnedTorusRootCharacters p (D := D) r (p.torusCocharacterPoint (p.rootDatum.coroot α) a) :
      p.rootIndex → kˣ) β = a ^ p.rootDatum.pairing β α := by
  rw [pinnedTorusRootCharacters_apply]
  change p.charEval (p.rootDatum.root β) (p.torusCocharacterPoint (p.rootDatum.coroot α) a) = _
  rw [p.charEval_torusCocharacterPoint, ← p.isRootDatum.1, p.rootDatum.root_coroot_eq_pairing]

include h in
/-- Conjugation by a torus word scales a root generator by the appropriate Cartan power. -/
theorem conj_torusWord_rootGenerator (α β : p.rootIndex) (a : kˣ) (z : k) :
    MulAut.conj (H α a) (X β z) =
      X β (((a ^ p.rootDatum.pairing β α : kˣ) : k) * z) := by
  rw [conj_torusWord p M r h]
  change SteinbergGroup.characterAction S
    (pinnedTorusRootCharacters p r (p.torusCocharacterPoint (p.rootDatum.coroot α) a)) (X β z) = _
  rw [SteinbergGroup.characterAction_rootGenerator, coroot_character]

include h in
/-- A root generator is a commutator of any lifts of its coroot point at `a`
and its root point at the parameter divided by `a² - 1`. -/
theorem rootGenerator_eq_commutator (α : p.rootIndex) (a : kˣ) (ha : (a : k) ^ 2 ≠ 1)
    (z : k) (t x : SteinbergGroup k S)
    (ht : π t = π (H α a)) (hx : π x = π (X α (((a : k) ^ 2 - 1)⁻¹ * z))) :
    X α z = ⁅t, x⁆ := by
  rw [h.isCentralExtension.commutatorElement_eq_of_map_eq ht hx]
  have hs (y : k) : ⁅H α a, X α y⁆ = X α (((a : k) ^ 2 - 1) * y) := by
    change MulAut.conj (H α a) (X α y) * (X α y)⁻¹ = _
    rw [conj_torusWord_rootGenerator p M r h, p.rootDatum.pairing_same, zpow_ofNat,
      Units.val_pow_eq_pow_val]
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [(SteinbergGroup.rootGenerator_satisfiesSteinbergRelations S).1 α,
      sub_mul, one_mul, sub_add_cancel]
  rw [hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr ha), one_mul]

include h in
/-- A conjugation carrying the coroot point and scaling the base root line
acts on the lifted root generator with exactly the same change of parameter. -/
theorem conj_rootGenerator (α β : p.rootIndex) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (g : SteinbergGroup k S) (c : kˣ)
    (ht : π (g * H α v * g⁻¹) = π (H β v))
    (hx : ∀ z, π (g * X α z * g⁻¹) = π (X β ((c : k) * z)))
    (z : k) : g * X α z * g⁻¹ = X β ((c : k) * z) := by
  let t := (((v : k) ^ 2 - 1)⁻¹ : k)
  have hα := rootGenerator_eq_commutator p M r h α v hv z (H α v) (X α (t * z)) rfl rfl
  have hroot : π (g * X α (t * z) * g⁻¹) = π (X β (t * ((c : k) * z))) := by
    rw [hx, mul_left_comm (c : k) t]
  have hβ := rootGenerator_eq_commutator p M r h β v hv ((c : k) * z)
    (g * H α v * g⁻¹) (g * X α (t * z) * g⁻¹) ht hroot
  rw [hα, conjugate_commutatorElement]
  exact hβ.symm

include h in
/-- An element whose image carries the coroot points and the two root lines of `α`
to those of `β`, scaling the root lines by `c` and `c⁻¹`, transforms each torus
defect at `α` into torus defects at `β`:
`d_α(a, b) = d_β(a, c)⁻¹ d_β(b, c)⁻¹ d_β(a, b) d_β(ab, c)`. -/
theorem defect_eq_of_conjugation (α β : p.rootIndex) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (g : SteinbergGroup k S) (c : kˣ)
    (ht : ∀ a, π (g * H α a * g⁻¹) = π (H β a))
    (hx : ∀ z, π (g * X α z * g⁻¹) = π (X β ((c : k) * z)))
    (hy : ∀ z, π (g * X ((S).opposite α) z * g⁻¹) = π (X ((S).opposite β) ((↑c⁻¹ : k) * z)))
    (a b : kˣ) :
    defect p M r α a b = ((defect p M r β a c)⁻¹ * (defect p M r β b c)⁻¹) *
      defect p M r β a b * defect p M r β (a * b) c := by
  let W := SteinbergGroup.weylWord (F := k) S
  let d := defect p M r β
  have htop : π (g * H ((S).opposite α) v * g⁻¹) = π (H ((S).opposite β) v) := by
    have hcoroot (i : p.rootIndex) (t : kˣ) : π (H ((S).opposite i) t) = π (H i t⁻¹) := by
      simp only [projection_model_torusWord, chevalleySteinbergData_opposite, negIndex_apply,
        M.corootPt_opposite]
    simpa only [map_mul, map_inv, hcoroot] using ht v⁻¹
  have hX (z : k) : MulAut.conj g (X α z) = X β ((c : k) * z) :=
    conj_rootGenerator p M r h α β v hv g c (ht v) hx z
  have hY (z : k) : MulAut.conj g (X ((S).opposite α) z) = X ((S).opposite β) ((↑c⁻¹ : k) * z) :=
    conj_rootGenerator p M r h ((S).opposite α) ((S).opposite β) v hv g c⁻¹ htop hy z
  have hW (t : kˣ) : MulAut.conj g (W α t) = W β (c * t) := by
    change MulAut.conj g (X α (t : k) * X ((S).opposite α) (-(t : k)⁻¹) * X α (t : k)) = _
    rw [map_mul, map_mul, hX, hY]
    simp only [W, SteinbergPresentationData.weylWord, Units.val_mul,
      Units.val_inv_eq_inv_val, mul_inv, mul_neg]
  have hH (t : kˣ) : MulAut.conj g (H α t) = ((d t c)⁻¹ : (π).ker).val * H β t := by
    change MulAut.conj g (W α t * W α (-1)) = _
    rw [map_mul, hW, hW, mul_neg_one]
    rw [SteinbergPresentationData.weylWord_mul_weylWord_neg_eq_torusWord (D := S)
      (SteinbergGroup.rootGenerator_satisfiesSteinbergRelations S).1, mul_comm c t]
    change H β (t * c) * (H β c)⁻¹ = (H β t * H β c * (H β (t * c))⁻¹)⁻¹ * H β t
    group
  apply Subtype.ext
  let z := defect p M r α a b
  have hz : MulAut.conj g (z : SteinbergGroup k S) = z := by
    rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp (h.isCentralExtension.2 z.property) g,
      mul_inv_cancel_right]
  change (z : SteinbergGroup k S) =
    (((d a c).val)⁻¹ * ((d b c).val)⁻¹) * (d a b).val * (d (a * b) c).val
  rw [← hz]
  change MulAut.conj g (H α a * H α b * (H α (a * b))⁻¹) = _
  rw [map_mul, map_mul, map_inv, hH, hH, hH]
  change (((d a c).val)⁻¹ * H β a) * (((d b c).val)⁻¹ * H β b) *
      (((d (a * b) c).val)⁻¹ * H β (a * b))⁻¹ =
    (((d a c).val)⁻¹ * ((d b c).val)⁻¹) * (H β a * H β b * (H β (a * b))⁻¹) *
      (d (a * b) c).val
  have hcomm := Subgroup.mem_center_iff.mp
    ((Subgroup.center _).inv_mem (h.isCentralExtension.2 (d b c).property)) (H β a)
  rw [mul_assoc ((d a c).val)⁻¹, ← mul_assoc (H β a), hcomm]
  group

include h in
/-- Transport a Milnor-symbol formula along a conjugation of the projected
rank-one pair, allowing reciprocal changes of the two root parameters. -/
theorem map_defect_of_conjugation (Q : WeylInvariantQuadraticForm p)
    (φ : (π).ker →* MilnorK2 k) (α β : p.rootIndex) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (g : SteinbergGroup k S) (c : kˣ)
    (ht : ∀ a, π (g * H α a * g⁻¹) = π (H β a))
    (hx : ∀ z, π (g * X α z * g⁻¹) = π (X β ((c : k) * z)))
    (hy : ∀ z, π (g * X ((S).opposite α) z * g⁻¹) = π (X ((S).opposite β) ((↑c⁻¹ : k) * z)))
    (hQ : Q.form (p.rootDatum.coroot β) = Q.form (p.rootDatum.coroot α))
    (hβ : ∀ a b, φ (defect p M r β a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot β))
    (a b : kˣ) :
    φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α) := by
  let s := MilnorK2.symbol k
  let n := Q.form (p.rootDatum.coroot β)
  rw [← hQ, defect_eq_of_conjugation p M r h α β v hv g c ht hx hy a b]
  simp only [map_mul, map_inv, hβ]
  change ((s a c ^ n)⁻¹ * (s b c ^ n)⁻¹) * s a b ^ n * s (a * b) c ^ n = s a b ^ n
  rw [s.map_mul_left, mul_zpow, mul_right_comm, ← _root_.mul_inv, _root_.inv_mul_cancel,
    _root_.one_mul]

include h in
private theorem map_defect_of_model_conjugation (Q : WeylInvariantQuadraticForm p)
    (φ : (π).ker →* MilnorK2 k) (α β : p.rootIndex) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (n : rationalPoints M.H) (c : kˣ)
    (ht : ∀ a, MulAut.conj n (M.corootPt α a) = M.corootPt β a)
    (hx : ∀ z, MulAut.conj n (M.steinbergX α z) = M.steinbergX β ((c : k) * z))
    (hy : ∀ z, MulAut.conj n (M.steinbergX ((S).opposite α) z) =
      M.steinbergX ((S).opposite β) ((↑c⁻¹ : k) * z))
    (hQ : Q.form (p.rootDatum.coroot β) = Q.form (p.rootDatum.coroot α))
    (hβ : ∀ a b, φ (defect p M r β a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot β)) :
    ∀ a b, φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α) := by
  obtain ⟨g, hg⟩ := h.isCentralExtension.1 (ψ n)
  refine map_defect_of_conjugation p M r h Q φ α β v hv g c ?_ ?_ ?_ hQ hβ
  · intro a
    simpa only [MulAut.conj_apply, map_mul, map_inv, hg, projection_model_torusWord] using
      congrArg ψ (ht a)
  · intro z
    simpa only [MulAut.conj_apply, map_mul, map_inv, hg, projection_model_rootGenerator] using
      congrArg ψ (hx z)
  · intro z
    simpa only [MulAut.conj_apply, map_mul, map_inv, hg, projection_model_rootGenerator] using
      congrArg ψ (hy z)

private theorem sl2Weyl_mul_upper (t : k) :
    sl2Weyl * sl2Upper t = sl2Lower (-t) * sl2Weyl := by
  apply Subtype.ext
  change !![(0 : k), 1; -1, 0] * !![1, t; 0, 1] = !![1, 0; -t, 1] * !![0, 1; -1, 0]
  simp

private theorem sl2Weyl_mul_lower (t : k) :
    sl2Weyl * sl2Lower t = sl2Upper (-t) * sl2Weyl := by
  apply Subtype.ext
  change !![(0 : k), 1; -1, 0] * !![1, 0; t, 1] = !![1, -t; 0, 1] * !![0, 1; -1, 0]
  simp

include h in
private theorem map_defect_of_long_positive (Q : WeylInvariantQuadraticForm p)
    (φ : (π).ker →* MilnorK2 k) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (hsimple : ∀ i : p.base.support,
      (∀ j, (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs) →
      ∀ a b, φ (defect p M r i a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot i))
    (α : p.rootIndex) (hpos : p.base.IsPos α)
    (hlong : ∀ j, (p.rootDatum.pairing j α).natAbs ≤ (p.rootDatum.pairing α j).natAbs) :
    ∀ a b, φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α) := by
  obtain ⟨i, w, n, _, hw, _, _, hn⟩ := M.exists_rootRankOne_eq_conj_simple α hpos
  have hpair (i j : p.rootIndex) :
      p.rootDatum.pairing (p.rootDatum.weylGroupToPerm w i) (p.rootDatum.weylGroupToPerm w j) = p.rootDatum.pairing i j :=
    w.val.toHom.pairing
  have hi (j : p.rootIndex) : (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs := by
    simpa only [← hw, hpair] using hlong (p.rootDatum.weylGroupToPerm w j)
  have hQ : Q.form (p.rootDatum.coroot i) = Q.form (p.rootDatum.coroot α) := by
    have hinv := Q.weyl_invariant ⟨MulOpposite.op w.1, w.2⟩ (p.rootDatum.coroot α)
    change Q.form (w.val.coweightMap (p.rootDatum.coroot α)) = Q.form (p.rootDatum.coroot α) at hinv
    rw [RootPairing.Hom.coroot_coweightMap_apply, ← hw] at hinv
    rw [← hw]
    refine Eq.trans (congrArg (fun x => Q.form (p.rootDatum.coroot x)) ?_) hinv
    exact (Equiv.symm_apply_apply _ _).symm
  have hRankOne (x : Matrix.SpecialLinearGroup (Fin 2) k) :
      MulAut.conj n⁻¹ (M.rootRankOne α x) = M.rootRankOne i x := by
    rw [hn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, MulAut.one_apply]
  refine map_defect_of_model_conjugation p M r h Q φ α i v hv n⁻¹ 1 ?_ ?_ ?_ hQ
    (hsimple i hi)
  · intro a
    simpa only [M.rootRankOne_diag] using hRankOne (sl2Diag a)
  · intro z
    simpa only [M.rootRankOne_upper, Units.val_one, one_mul] using hRankOne (sl2Upper z)
  · intro z
    simpa only [M.rootRankOne_lower, chevalleySteinbergData_opposite, inv_one,
      Units.val_one, one_mul] using hRankOne (sl2Lower z)

include h in
private theorem map_defect_of_opposite (Q : WeylInvariantQuadraticForm p) (φ : (π).ker →* MilnorK2 k)
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (α : p.rootIndex)
    (hα : ∀ a b, φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α)) :
    ∀ a b, φ (defect p M r ((S).opposite α) a b) =
      MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot ((S).opposite α)) := by
  let R := M.rootRankOne α
  let n := R sl2Weyl
  have hQ := (isWeylInvariant_iff_coreflection p Q.form).mp Q.weyl_invariant α (p.rootDatum.coroot α)
  rw [← p.rootDatum.coroot_reflectionPerm] at hQ
  refine map_defect_of_model_conjugation p M r h Q φ ((S).opposite α) α v hv n (-1) ?_ ?_ ?_
    hQ.symm hα
  · intro a
    simp only [chevalleySteinbergData_opposite, negIndex_apply, M.corootPt_opposite]
    rw [← M.rootRankOne_diag, ← M.rootRankOne_diag]
    change MulAut.conj n (R (sl2Diag a⁻¹)) = R (sl2Diag a)
    rw [MulAut.conj_apply, ← map_mul, sl2Weyl_mul_diag, inv_inv, map_mul, mul_inv_cancel_right]
  · intro z
    simp only [chevalleySteinbergData_opposite, Units.val_neg, Units.val_one, neg_one_mul]
    rw [← M.rootRankOne_lower, ← M.rootRankOne_upper]
    change MulAut.conj n (R (sl2Lower z)) = R (sl2Upper (-z))
    rw [MulAut.conj_apply, ← map_mul, sl2Weyl_mul_lower, map_mul, mul_inv_cancel_right]
  · intro z
    simp only [chevalleySteinbergData_opposite, negIndex_negIndex, inv_neg, inv_one,
      Units.val_neg, Units.val_one, neg_one_mul]
    rw [← M.rootRankOne_upper, ← M.rootRankOne_lower]
    change MulAut.conj n (R (sl2Upper z)) = R (sl2Lower (-z))
    rw [MulAut.conj_apply, ← map_mul, sl2Weyl_mul_upper, map_mul, mul_inv_cancel_right]

include h in
/-- The commutator of torus words is the inverse defect in the second root,
at the unit specified by evaluating that root on the first coroot point. -/
theorem commutator_torusWord_torusWord (α β : p.rootIndex) (a b : kˣ) :
    ⁅H α a, H β b⁆ = (SteinbergGroup.torusDefect S β b (a ^ p.rootDatum.pairing β α))⁻¹ := by
  change MulAut.conj (H α a) (H β b) * (H β b)⁻¹ = _
  rw [conj_torusWord p M r h]
  change SteinbergGroup.characterAction S
    (pinnedTorusRootCharacters p r (p.torusCocharacterPoint (p.rootDatum.coroot α) a)) (H β b) *
    (H β b)⁻¹ = _
  rw [SteinbergGroup.characterAction_torusWord, coroot_character,
    mul_comm (a ^ p.rootDatum.pairing β α) b]
  change H β (b * a ^ p.rootDatum.pairing β α) * (H β (a ^ p.rootDatum.pairing β α))⁻¹ *
    (H β b)⁻¹ = (H β b * H β (a ^ p.rootDatum.pairing β α) *
      (H β (b * a ^ p.rootDatum.pairing β α))⁻¹)⁻¹
  group

private theorem pairing_mul_coroot_value (Q : WeylInvariantQuadraticForm p)
    (α β : p.rootIndex) :
    p.rootDatum.pairing α β * Q.form (p.rootDatum.coroot α) = p.rootDatum.pairing β α * Q.form (p.rootDatum.coroot β) := by
  have hQ := (isWeylInvariant_iff_coreflection p Q.form).mp Q.weyl_invariant
  have hB := polarization_comm Q.form (p.rootDatum.coroot α) (p.rootDatum.coroot β)
  change Q.form.polarBilin (p.rootDatum.coroot α) (p.rootDatum.coroot β) =
    Q.form.polarBilin (p.rootDatum.coroot β) (p.rootDatum.coroot α) at hB
  rw [Dual.polarBilin_coroot P Q.form α (hQ α),
    Dual.polarBilin_coroot P Q.form β (hQ β), p.rootDatum.root'_coroot_eq_pairing,
    p.rootDatum.root'_coroot_eq_pairing, mul_comm (Q.form (p.rootDatum.coroot α)),
    mul_comm (Q.form (p.rootDatum.coroot β))] at hB
  exact hB

private theorem pairingIn_eq_pairing (i j : p.rootIndex) : p.rootDatum.pairingIn ℤ i j = p.rootDatum.pairing i j := by
  simpa only [Algebra.algebraMap_self_apply] using p.rootDatum.algebraMap_pairingIn ℤ i j

private theorem pairing_mul_root_length (B : p.rootDatum.RootPositiveForm ℤ) (i j : p.rootIndex) :
    p.rootDatum.pairing j i * B.rootLength i = p.rootDatum.pairing i j * B.rootLength j := by
  simpa only [pairingIn_eq_pairing p] using B.pairingIn_mul_eq_pairingIn_mul_swap i j

private theorem pairing_reflection_left (i j l : p.rootIndex) :
    p.rootDatum.pairing (p.rootDatum.reflectionPerm i j) l = p.rootDatum.pairing j l - p.rootDatum.pairing j i * p.rootDatum.pairing i l := by
  change p.rootDatum.toLinearMap (p.rootDatum.root (p.rootDatum.reflectionPerm i j)) (p.rootDatum.coroot l) = _
  rw [p.rootDatum.root_reflectionPerm, p.rootDatum.reflection_apply_root]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    RootPairing.root_coroot_eq_pairing, smul_eq_mul]

private theorem long_simple_rootLength_max (B : p.rootDatum.RootPositiveForm ℤ)
    (hI : p.base.cartanMatrix.IsIndecomposable)
    (a : p.rootIndex) (ha : ∀ i, B.rootLength i ≤ B.rootLength a)
    (i : p.base.support)
    (hi : ∀ j, (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs) :
    B.rootLength i = B.rootLength a := by
  let meets (j : p.base.support) :=
    ∃ b, B.rootLength b = B.rootLength a ∧ p.rootDatum.pairing b j ≠ 0
  have hl (j l : p.rootIndex) :
      B.rootLength (p.rootDatum.reflectionPerm j l) = B.rootLength l := by
    rw [← Algebra.algebraMap_self_apply (B.rootLength (p.rootDatum.reflectionPerm j l)),
      B.algebraMap_rootLength, p.rootDatum.root_reflectionPerm,
      (show ∀ x y, B.form (p.rootDatum.reflection j x) (p.rootDatum.reflection j y) = B.form x y
        from B.isOrthogonal_reflection j),
      ← B.algebraMap_rootLength, Algebra.algebraMap_self_apply]
  have hmeet : meets i := by
    by_contra hno
    obtain ⟨j, hj, hja⟩ := p.base.exists_mem_support_pos_pairingIn_ne_zero a
    have hja' : p.rootDatum.pairing j a ≠ 0 := by
      simpa only [pairingIn_eq_pairing p] using hja
    have hjm : meets ⟨j, hj⟩ := ⟨a, rfl, fun h => hja' (p.rootDatum.pairing_eq_zero_iff'.mp h)⟩
    obtain ⟨l, j, hlm, hjm, hlj⟩ :=
      Langlands.LinearAlgebra.FiniteCartanMatrix.indecomposable_exists_crossing
        hI meets ⟨j, hj⟩ i hjm hno
    obtain ⟨b, hb, hbj⟩ := hjm
    have hbl : p.rootDatum.pairing b l = 0 := by
      by_contra h
      exact hlm ⟨b, hb, h⟩
    have hrl : p.rootDatum.pairing (p.rootDatum.reflectionPerm j b) l = 0 := by
      by_contra h
      exact hlm ⟨p.rootDatum.reflectionPerm j b, (hl j b).trans hb, h⟩
    rw [pairing_reflection_left p, hbl, zero_sub, neg_eq_zero, mul_eq_zero] at hrl
    exact hlj (p.base.cartanMatrix_apply_eq_zero_iff_pairing.mpr
      (p.rootDatum.pairing_eq_zero_iff'.mp (hrl.resolve_left hbj)))
  obtain ⟨b, hb, hbi⟩ := hmeet
  have habs := congrArg Int.natAbs (pairing_mul_root_length p B i b)
  simp only [Int.natAbs_mul] at habs
  have hpos : 0 < (p.rootDatum.pairing i b).natAbs :=
    Int.natAbs_pos.mpr (fun h => hbi (p.rootDatum.pairing_eq_zero_iff'.mp h))
  have hle : (B.rootLength b).natAbs ≤ (B.rootLength i).natAbs := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      _ = (p.rootDatum.pairing b i).natAbs * (B.rootLength i).natAbs := habs.symm
      _ ≤ _ := Nat.mul_le_mul_right _ (hi b)
  have hle' : B.rootLength b ≤ B.rootLength i := by
    rw [← Int.natAbs_of_nonneg (B.rootLength_pos b).le,
      ← Int.natAbs_of_nonneg (B.rootLength_pos i).le]
    exact_mod_cast hle
  exact le_antisymm (ha i) (hb ▸ hle')

private theorem exists_long_simple_coroot_value (Q : WeylInvariantQuadraticForm p)
    (hI : p.base.cartanMatrix.IsIndecomposable) :
    ∃ n : ℤ, ∀ i : p.base.support,
      (∀ j, (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs) → Q.form (p.rootDatum.coroot i) = n := by
  classical
  let : Fintype p.rootIndex := Fintype.ofFinite _
  by_cases h : ∃ i : p.base.support, ∀ j, (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs
  · obtain ⟨i, hi⟩ := h
    let B := p.rootDatum.posRootForm ℤ
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset p.rootIndex)
      B.rootLength ⟨i, Finset.mem_univ _⟩
    have hl := long_simple_rootLength_max p B hI a (fun j => ha j (Finset.mem_univ _))
    let weighted (l : p.base.support) := Q.form (p.rootDatum.coroot l) * B.rootLength l
    have hedge (j l : p.base.support) (hjl : p.base.cartanMatrix j l ≠ 0) :
        weighted j = weighted l := by
      have hne : p.rootDatum.pairing j l ≠ 0 :=
        fun h => hjl (p.base.cartanMatrix_apply_eq_zero_iff_pairing.mpr h)
      apply mul_left_cancel₀ hne
      calc
        _ = (p.rootDatum.pairing j l * Q.form (p.rootDatum.coroot j)) * B.rootLength j := by ring
        _ = (p.rootDatum.pairing l j * Q.form (p.rootDatum.coroot l)) * B.rootLength j := by
          rw [pairing_mul_coroot_value p Q j l]
        _ = Q.form (p.rootDatum.coroot l) * (p.rootDatum.pairing l j * B.rootLength j) := by ring
        _ = Q.form (p.rootDatum.coroot l) * (p.rootDatum.pairing j l * B.rootLength l) := by
          rw [pairing_mul_root_length p B j l]
        _ = _ := by ring
    refine ⟨Q.form (p.rootDatum.coroot i), fun j hj => ?_⟩
    have he : weighted j = weighted i := by
      by_contra hne
      obtain ⟨s, t, hs, ht, hst⟩ :=
        Langlands.LinearAlgebra.FiniteCartanMatrix.indecomposable_exists_crossing
          hI (fun l => weighted l = weighted i) i j rfl hne
      exact hs ((hedge s t hst).trans ht)
    dsimp only [weighted] at he
    rw [hl j hj, hl i hi] at he
    exact mul_right_cancel₀ (B.rootLength_pos a).ne' he
  · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩

include h in
/-- If the second root evaluates on the first coroot with exponent `1` or `-1`,
the Milnor formula on the first root forces the formula on the second. -/
theorem map_defect_of_unit_pairing (Q : WeylInvariantQuadraticForm p)
    (φ : (π).ker →* MilnorK2 k) {α β : p.rootIndex}
    (hpair : p.rootDatum.pairing β α = 1 ∨ p.rootDatum.pairing β α = -1)
    (hα : ∀ a b, φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α))
    (a b : kˣ) :
    φ (defect p M r β a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot β) := by
  let m := p.rootDatum.pairing α β
  let n := p.rootDatum.pairing β α
  have hn : n * n = 1 := by
    change p.rootDatum.pairing β α * p.rootDatum.pairing β α = 1
    rcases hpair with e | e <;> rw [e] <;> norm_num
  have hdefect : defect p M r β a ((b ^ n) ^ n) = (defect p M r α (b ^ n) (a ^ m))⁻¹ := by
    apply Subtype.ext
    change SteinbergGroup.torusDefect S β a ((b ^ n) ^ n) =
      (SteinbergGroup.torusDefect S α (b ^ n) (a ^ m))⁻¹
    rw [← inv_inv (SteinbergGroup.torusDefect S β a ((b ^ n) ^ n)),
      ← commutator_torusWord_torusWord p M r h α β, commutatorElement_inv,
      commutator_torusWord_torusWord p M r h β α]
  rw [← _root_.zpow_mul, hn, zpow_one] at hdefect
  rw [hdefect, map_inv, hα]
  let c := (MilnorK2.symbol k).toPairing
  change (c (b ^ n) (a ^ m) ^ Q.form (p.rootDatum.coroot α))⁻¹ = c a b ^ Q.form (p.rootDatum.coroot β)
  have hpow : c (b ^ n) (a ^ m) = c b a ^ (m * n) := by
    rw [map_zpow c b n, MonoidHom.zpow_apply, map_zpow (c b) a m, ← _root_.zpow_mul]
  have hswap : c a b = (c b a)⁻¹ := (MilnorK2.symbol k).swap b a
  rw [hpow, ← _root_.zpow_mul, ← _root_.inv_zpow, ← hswap]
  congr 1
  have hQ : m * Q.form (p.rootDatum.coroot α) = n * Q.form (p.rootDatum.coroot β) :=
    pairing_mul_coroot_value p Q α β
  calc
    (m * n) * Q.form (p.rootDatum.coroot α) = n * (m * Q.form (p.rootDatum.coroot α)) := by ring
    _ = Q.form (p.rootDatum.coroot β) := by rw [hQ, ← mul_assoc, hn, one_mul]

include h in
/-- A Milnor formula on the roots that satisfy the long-root pairing criterion
forces the formula on all roots. -/
theorem map_defect_of_long (Q : WeylInvariantQuadraticForm p)
    (φ : (π).ker →* MilnorK2 k)
    (hlong : ∀ α : p.rootIndex,
      (∀ β : p.rootIndex, (p.rootDatum.pairing β α).natAbs ≤ (p.rootDatum.pairing α β).natAbs) →
      ∀ a b, φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α)) :
    ∀ α : p.rootIndex, ∀ a b,
      φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α) := by
  classical
  let : Fintype p.rootIndex := Fintype.ofFinite _
  let form := p.rootDatum.posRootForm ℤ
  let good (α : p.rootIndex) : Prop :=
    ∀ a b, φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α)
  let bad := Finset.univ.filter fun α => ¬ good α
  change ∀ α, good α
  intro β
  by_contra hβ
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image bad form.rootLength
    ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
  have hbad : ¬ good i := (Finset.mem_filter.mp hi).2
  have hnotLong : ¬ ∀ j : p.rootIndex,
      (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs :=
    fun hiLong => hbad (hlong i hiLong)
  push Not at hnotLong
  obtain ⟨j, hlt⟩ := hnotLong
  have hlen := pairing_mul_root_length p form j i
  have hcases := p.rootDatum.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  simp only [pairingIn_eq_pairing p, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hcases
  have ⟨hunit, hlength⟩ :
      (p.rootDatum.pairing i j = 1 ∨ p.rootDatum.pairing i j = -1) ∧ form.rootLength i < form.rootLength j := by
    have hpos := form.rootLength_pos i
    rcases hcases with e | e | e | e | e | e | e | e | e | e | e | e | e
    all_goals (rw [e.1, e.2] at hlt hlen; rw [e.1])
    all_goals norm_num at hlt
    all_goals norm_num at hlen ⊢
    all_goals omega
  have hj : good j := by
    by_contra hbadj
    exact (not_le_of_gt hlength) (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadj⟩))
  exact hbad (map_defect_of_unit_pairing p M r h Q φ hunit hj)

include h in
/-- The Milnor formula on long simple roots determines the image of every torus defect. -/
theorem map_defect_of_long_simple (Q : WeylInvariantQuadraticForm p)
    (φ : (π).ker →* MilnorK2 k) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (hsimple : ∀ i : p.base.support,
      (∀ j, (p.rootDatum.pairing j i).natAbs ≤ (p.rootDatum.pairing i j).natAbs) →
      ∀ a b, φ (defect p M r i a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot i)) :
    ∀ α : p.rootIndex, ∀ a b,
      φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α) := by
  apply map_defect_of_long p M r h Q φ
  intro α hα
  by_cases hpos : p.base.IsPos α
  · exact map_defect_of_long_positive p M r h Q φ v hv hsimple α hpos hα
  · let β := (S).opposite α
    have hβ : p.base.IsPos β :=
      (RootPairing.Base.IsPos.neg_iff_not p.base α).mpr hpos
    have hl : ∀ j, (p.rootDatum.pairing j β).natAbs ≤ (p.rootDatum.pairing β j).natAbs :=
      fun j => by
        change (p.rootDatum.pairing j (p.rootDatum.reflectionPerm α α)).natAbs ≤
          (p.rootDatum.pairing (p.rootDatum.reflectionPerm α α) j).natAbs
        simpa only [p.rootDatum.pairing_reflectionPerm_self_right, p.rootDatum.pairing_reflectionPerm_self_left,
          Int.natAbs_neg] using hα j
    simpa only [β, (S).opposite_involutive α] using
      map_defect_of_opposite p M r h Q φ v hv β
        (map_defect_of_long_positive p M r h Q φ v hv hsimple β hβ hl)

include h in
/-- A Matsumoto comparison gives the kernel map for a Weyl-invariant quadratic
form once the coefficient symbol is mapped to the Milnor symbol. The common
long-coroot exponent scales the map, and the formula holds at every root. -/
theorem exists_normalized_kernelHom (Q : WeylInvariantQuadraticForm p)
    (hI : p.base.cartanMatrix.IsIndecomposable) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    {A : Type*} [CommGroup A] (c : kˣ → kˣ → A)
    (hM : SteinbergGroup.HasMatsumotoKernel π
      {α | α ∈ p.base.support ∧ ∀ j,
        (p.rootDatum.pairing j α).natAbs ≤ (p.rootDatum.pairing α j).natAbs} c)
    (milnor : A →* MilnorK2 k) (hmilnor : ∀ a b, milnor (c a b) = MilnorK2.symbol k a b) :
    ∃ φ : (π).ker →* MilnorK2 k, ∀ α a b,
      φ (defect p M r α a b) = MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α) := by
  obtain ⟨_, e, he⟩ := hM
  obtain ⟨n, hn⟩ := exists_long_simple_coroot_value p Q hI
  let φ := (zpowGroupHom n : MilnorK2 k →* MilnorK2 k).comp (milnor.comp e.symm.toMonoidHom)
  refine ⟨φ, map_defect_of_long_simple p M r h Q φ v hv ?_⟩
  intro i hi a b
  have hdef : e (c a b) = defect p M r i a b :=
    Subtype.ext (he i ⟨i.property, hi⟩ a b)
  change milnor (e.symm (defect p M r i a b)) ^ n = _
  rw [← hdef, e.symm_apply_apply, hmilnor, hn i hi]

end Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect
