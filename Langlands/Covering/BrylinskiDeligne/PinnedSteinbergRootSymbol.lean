import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefectComparison
import Langlands.GroupScheme.SplitExistence.Weyl
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneTorusCocycle

/-!
# The symbol map at one root of the pinned Steinberg group

When the pinned Steinberg projection is a universal central extension, the root
generators `x_{±α}` of a single root satisfy the rank-one relation (B′) inside the
pinned Steinberg group. They therefore define a homomorphism from the rank-one
Steinberg group, and the symbol map of the rank-one torus cocycle gives a homomorphism
`SymplecticSteinbergK2 k →* ker π` sending each symbol `c(a, b)` to the torus defect
`h_α(a) h_α(b) h_α(ab)⁻¹`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupTheory Langlands.KTheory

set_option backward.isDefEq.respectTransparency false

universe u

/-- The rank-one presentation data on the two roots `true` and `false = -true`. -/
def rootPairData : SteinbergPresentationData Bool where
  rank := .one
  opposite := not
  opposite_involutive := Bool.not_not
  commutatorTerms _ _ _ := []

/-- The two indices of `rootPairData` form one pair of opposite roots. -/
theorem rootPairData_roots :
    ∃ β : Bool, rootPairData.opposite β ≠ β ∧ ∀ e : Bool, e = β ∨ e = rootPairData.opposite β :=
  ⟨true, by decide, by decide⟩

private theorem sl2Diag_mul_comm {R : Type*} [CommRing R] (a v : Rˣ) :
    sl2Diag a * sl2Diag v = sl2Diag v * sl2Diag a := by
  apply Subtype.ext
  change !![(a : R), 0; 0, ((a⁻¹ : Rˣ) : R)] * !![(v : R), 0; 0, ((v⁻¹ : Rˣ) : R)] =
    !![(v : R), 0; 0, ((v⁻¹ : Rˣ) : R)] * !![(a : R), 0; 0, ((a⁻¹ : Rˣ) : R)]
  simp [mul_comm]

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
local notation "W" => SteinbergGroup.weylWord (F := k) S
local notation "H" => SteinbergGroup.torusWord (F := k) S
set_option quotPrecheck false in
local notation "ψ" => rationalPoints.map (p.chevalleyIso M).groupIso.hom

/-- The projection of a root generator is the transported root point of the model. -/
theorem model_projection_rootGenerator (α : p.rootIndex) (t : k) :
    π (X α t) = ψ (M.steinbergX α t) :=
  pinnedSteinbergProjection_rootGenerator p M r α t

/-- The projection of a torus word is the transported coroot point of the model. -/
theorem model_projection_torusWord (α : p.rootIndex) (a : kˣ) :
    π (H α a) = ψ (M.corootPt α a) := by
  rw [pinnedSteinbergProjection, MonoidHom.comp_apply, chevalleySteinbergProjection_torusWord]

/-- The projection of a Weyl word is the transported Weyl point of the model. -/
theorem model_projection_weylWord (α : p.rootIndex) (a : kˣ) :
    π (W α a) = ψ (M.steinbergW α a) := by
  rw [pinnedSteinbergProjection, MonoidHom.comp_apply, SteinbergGroup.weylWord,
    SteinbergPresentationData.map_weylWord]
  simp only [chevalleySteinbergProjection_rootGenerator]
  rw [chevalleySteinbergData_weylWord]

variable (h : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection p M r))

include h in
/-- The rank-one relation (B′) holds for every root in the pinned Steinberg group. -/
theorem weylWord_rootGenerator_weylWord (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (α : p.rootIndex) (a : kˣ) (z : k) :
    W α a * X α z * W α (-a) = X ((S).opposite α) (-((a : k) ^ (-2 : ℤ)) * z) := by
  let c : kˣ := -(a⁻¹ ^ 2)
  have hc : ((c : kˣ) : k) = -((a : k) ^ (-2 : ℤ)) := by
    simp only [c, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      _root_.zpow_neg, inv_pow]
    norm_cast
  have ht : π (W α a * H α v * (W α a)⁻¹) = π (H ((S).opposite α) v) := by
    rw [map_mul, map_mul, map_inv, model_projection_weylWord, model_projection_torusWord,
      model_projection_torusWord, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [chevalleySteinbergData_opposite, negIndex_apply, M.corootPt_opposite,
      M.steinbergW_eq_rankOne, ← M.rootRankOne_diag, ← M.rootRankOne_diag, ← map_inv,
      ← map_mul, ← map_mul]
    congr 1
    calc sl2Diag a * sl2Weyl * sl2Diag v * (sl2Diag a * sl2Weyl)⁻¹ =
          sl2Diag a * (sl2Weyl * sl2Diag v) * sl2Weyl⁻¹ * (sl2Diag a)⁻¹ := by group
      _ = sl2Diag a * sl2Diag v⁻¹ * (sl2Diag a)⁻¹ := by
          rw [Langlands.GroupScheme.SplitExistence.sl2Weyl_mul_diag]; group
      _ = sl2Diag v⁻¹ := by rw [sl2Diag_mul_comm, mul_inv_cancel_right]
  have hx (y : k) : π (W α a * X α y * (W α a)⁻¹) = π (X ((S).opposite α) ((c : k) * y)) := by
    rw [map_mul, map_mul, map_inv, model_projection_weylWord, model_projection_rootGenerator,
      model_projection_rootGenerator, ← map_inv, ← map_mul, ← map_mul, M.steinbergW_inv,
      M.steinbergW_conj, chevalleySteinbergData_opposite]
    simp only [c, Units.val_neg, Units.val_pow_eq_pow_val]
  have hconj := conj_rootGenerator p M r h α ((S).opposite α) v hv (W α a) c ht hx z
  rw [SteinbergGroup.weylWord_neg, hconj, hc]

/-- The root generators of `α` and `-α`, indexed by `true` and `false`. -/
def rootPairFamily (α : p.rootIndex) (b : Bool) (t : k) : SteinbergGroup k S :=
  X (cond b α ((S).opposite α)) t

include h in
/-- The root generators of `±α` satisfy the additivity relation and the rank-one
relation (B′). -/
theorem rootPairFamily_satisfiesSteinbergRelations (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (α : p.rootIndex) :
    rootPairData.SatisfiesSteinbergRelations (rootPairFamily p (D := D) r α) := by
  refine ⟨fun β s t => (SteinbergGroup.rootGenerator_satisfiesSteinbergRelations S).1 _ s t,
    fun β a u => ?_⟩
  cases β
  · have he := weylWord_rootGenerator_weylWord p M r h v hv ((S).opposite α) a u
    simp only [SteinbergGroup.weylWord, SteinbergPresentationData.weylWord,
      (S).opposite_involutive α] at he
    exact he
  · exact weylWord_rootGenerator_weylWord p M r h v hv α a u

/-- The homomorphism from the rank-one Steinberg group onto the pair of root generators
of `±α`. -/
def rootPairHom (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (α : p.rootIndex) :
    SteinbergGroup k rootPairData →* SteinbergGroup k S :=
  SteinbergGroup.evaluate rootPairData (rootPairFamily p (D := D) r α)
    (rootPairFamily_satisfiesSteinbergRelations p M r h v hv α)

/-- The rank-one homomorphism sends the torus defects of `true` and `false` to the torus
defects of `α` and `-α`. -/
theorem rootPairHom_torusDefect (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (α : p.rootIndex)
    (β : Bool) (a b : kˣ) :
    rootPairHom p M r h v hv α (SteinbergGroup.torusDefect rootPairData β a b) =
      SteinbergGroup.torusDefect S (cond β α ((S).opposite α)) a b := by
  rw [SteinbergGroup.torusDefect, SteinbergPresentationData.map_torusDefectWord]
  simp only [rootPairHom, SteinbergGroup.evaluate_rootGenerator]
  cases β
  · simp only [SteinbergGroup.torusDefect, SteinbergPresentationData.torusDefectWord,
      SteinbergPresentationData.torusWord, SteinbergPresentationData.weylWord, rootPairFamily,
      rootPairData, cond, Bool.not_false, (S).opposite_involutive α]
  · rfl

include h in
/-- The symbol map at a root: a homomorphism from Matsumoto's symplectic symbol group to the
kernel of the projection sending each symbol to the torus defect at that root. -/
theorem exists_rootSymbolHom (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (α : p.rootIndex) :
    ∃ φ : SymplecticSteinbergK2 k →* (π).ker, ∀ a b : kˣ,
      φ (SymplecticSteinbergK2.symbol a b) = defect p M r α a b := by
  let emb := rootPairHom p M r h v hv α
  let κ := SteinbergGroup.rankOneTorusKernelMap (F := k) rootPairData rfl rootPairData_roots true
  let f : SymplecticSteinbergK2 k →* SteinbergGroup k S :=
    emb.comp ((SteinbergGroup.toTorusDefectQuotient (F := k) rootPairData).ker.subtype.comp κ)
  have hker : (SteinbergGroup.toTorusDefectQuotient (F := k) rootPairData).ker ≤
      ((π).comp emb).ker := by
    rw [SteinbergGroup.ker_toTorusDefectQuotient]
    apply Subgroup.normalClosure_le_normal
    simp only [Set.iUnion_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      MonoidHom.mem_ker, MonoidHom.comp_apply]
    intro β a b
    rw [rootPairHom_torusDefect]
    exact (defect p M r (cond β α ((S).opposite α)) a b).property
  refine ⟨f.codRestrict (π).ker (fun x => hker (κ x).property), fun a b => ?_⟩
  apply Subtype.ext
  change emb ((κ (SymplecticSteinbergK2.symbol a b) : SteinbergGroup k rootPairData)) = _
  rw [SteinbergGroup.coe_rankOneTorusKernelMap_symbol, rootPairHom_torusDefect]
  rfl

end Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect
