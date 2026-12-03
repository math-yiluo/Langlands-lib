import Langlands.Geometry.Building.TameDescent.FixedPointExtendedRootDepth
import Langlands.GroupScheme.Rational.RootSubgroupMultipleInclusion

/-! # The doubled-root intersection in a weighted restricted root filtration -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ H} [Mono i.hom.hom.left] [IsAffineHom H.X.hom]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω)
  (y : D.Apartment) (q : S ⟶ T) (α : characterLattice S)

/-- The weighted filtration at each depth lies in the actual restricted root group. -/
theorem torusRestrictedDepthFiltration_le_rootGroupPoints [Smooth H.X.hom]
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp) (hα : α ≠ 0) (d : DepthIndex) :
    D.torusRestrictedDepthFiltration y q α d ≤
      rootGroupPoints (CommGroupScheme.groupHom q ≫ i) α := by
  have hord (r : ℝ) := torusRestrictedRootDepthSubgroup_le_rootGroupPoints
    hS hT y.isValuation q α hα r
  induction d using DepthIndex.ind with
  | ord r => simpa only [torusRestrictedDepthFiltration_ord] using hord r
  | strict r =>
    rw [torusRestrictedDepthFiltration_strict]
    exact iSup_le fun s => hord s
  | top =>
    rw [torusRestrictedDepthFiltration_top]
    exact bot_le

end KPApartmentData

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (BG : BuildingData F G) (BH : BuildingData F H)
  (c : G ⟶ H) (h : rationalPoints H) (q : BG.S ⟶ BH.S)
  (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)
  (htor : CommGroupScheme.groupHom q ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c)
  (emb : BG.ReducedBuilding → BH.ReducedBuilding)
  (he : ∀ g x, emb (g • x) = rationalPoints.map c g • emb x)
  (ha : ∀ x, emb (BG.apartmentMap x) = h • BH.apartmentMap (a x))
  (hroots : ∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i)

set_option maxHeartbeats 1300000 in
include htor he ha hroots in
private theorem torusRestrictedRootDepthSubgroup_inf_double
    (x : BG.Apartment) (α : relativeRoots BG.i) (hα2 : (2 : ℕ) • α.val ≠ 0) (r : ℝ) :
    torusRestrictedRootDepthSubgroup (a x).isValuation q α.val r ⊓
      rootGroupPoints (CommGroupScheme.groupHom q ≫ BH.i) (2 • α.val) =
      torusRestrictedRootDepthSubgroup (a x).isValuation q (2 • α.val) (2 * r) := by
  have hlin := equivariantApartmentLinearPart F G H BG BH c h q a htor emb he ha
  obtain ⟨y, -, -, htrans⟩ := exists_rootDepth_translate_to_zero BG BH q a hlin hroots x α r
  let : Smooth H.X.hom := BH.isConnectedReductive.smooth
  have hS := BG.isMaximalSplitTorus.isSplitSubtorus.1
  let hE : RelativeRoot.HasOppositeFactorPairs BH.i := fun b hb g hg hg1 =>
    ((rootRankOneFactorization (UnramifiedClosure F) H BH.isConnectedReductive
      BH.S BH.i BH.isMaximalSplitTorus) b hb g hg hg1).1.exists
  have hshift (β : characterLattice BG.S) (s : ℝ)
      (hb : ∀ (b : relativeRoots BH.i) (m : ℕ), q ≫ b.val = m • β →
        BH.apartment.filtration (a y) b 0 = BH.apartment.filtration (a x) b (m * s)) :
      torusRestrictedRootDepthSubgroup (a y).isValuation q β 0 =
        torusRestrictedRootDepthSubgroup (a x).isValuation q β s := by
    unfold torusRestrictedRootDepthSubgroup
    simp only [mul_zero]
    congr 1
    funext b
    congr 1
    funext hbr
    congr 1
    funext m
    congr 1
    funext hm
    congr 1
    funext hbm
    exact hb ⟨b, hbr⟩ m hbm
  have hαShift := hshift α.val r (fun b m hb => (htrans b m hb).1)
  have hα2Shift := hshift (2 • α.val) (2 * r) (by
    intro b m hb
    have hb' : q ≫ b.val = (m * 2) • α.val := by rw [hb, Nat.mul_comm m 2, mul_nsmul]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using (htrans b (m * 2) hb').1)
  have hfix (β : characterLattice BG.S) (hβ : β ≠ 0) :=
    BH.apartment.restrictedRootGroupPoints_inf_reducedFixer_eq_depthZero
      BH.isConnectedReductive BH.isMaximalSplitTorus hS hE q β hβ (a y)
  have hle : rootGroupPoints (CommGroupScheme.groupHom q ≫ BH.i) (2 • α.val) ≤
      rootGroupPoints (CommGroupScheme.groupHom q ≫ BH.i) α.val :=
    RelativeRoot.double_subgroup_le (CommGroupScheme.groupHom q ≫ BH.i) α.val
      (Over.mk (𝟙 _))
  rw [← hαShift, ← hα2Shift, ← hfix α.val α.property.1, ← hfix (2 • α.val) hα2,
    inf_right_comm, inf_eq_right.mpr hle]

include htor he ha hroots in
/-- Intersecting the weighted filtration on the `α` ray with the actual
restricted `2 • α` root group gives the doubled filtration at `2 • d`. -/
theorem torusRestrictedDepthFiltration_inf_doubleRootGroupPoints
    (x : BG.Apartment) (α : relativeRoots BG.i) (hα2 : (2 : ℕ) • α.val ≠ 0) (d : DepthIndex) :
    BH.apartment.torusRestrictedDepthFiltration (a x) q α.val d ⊓
      rootGroupPoints (CommGroupScheme.groupHom q ≫ BH.i) (2 • α.val) =
      BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) (2 • d) := by
  have hord := torusRestrictedRootDepthSubgroup_inf_double BG BH c h q a htor emb he ha
    hroots x α hα2
  induction d using DepthIndex.ind with
  | ord r =>
    rw [DepthIndex.nsmul_ord, KPApartmentData.torusRestrictedDepthFiltration_ord,
      KPApartmentData.torusRestrictedDepthFiltration_ord]
    exact hord r
  | top =>
    rw [DepthIndex.nsmul_top _ two_pos, KPApartmentData.torusRestrictedDepthFiltration_top,
      KPApartmentData.torusRestrictedDepthFiltration_top, bot_inf_eq]
  | strict r =>
    rw [DepthIndex.nsmul_strict _ two_pos, KPApartmentData.torusRestrictedDepthFiltration_strict,
      KPApartmentData.torusRestrictedDepthFiltration_strict]
    change (_ ⊓ _) = ⨆ t : Set.Ioi (2 * r),
      torusRestrictedRootDepthSubgroup (a x).isValuation q (2 • α.val) t
    let : Nonempty (Set.Ioi r) := ⟨⟨r + 1, show r < r + 1 by linarith⟩⟩
    let : Nonempty (Set.Ioi (2 * r)) := ⟨⟨2 * r + 1, show 2 * r < 2 * r + 1 by linarith⟩⟩
    have hdir := BH.apartment.torusRestrictedRootDepthSubgroup_directed (a x) q α.val r
    have hdir2 := BH.apartment.torusRestrictedRootDepthSubgroup_directed (a x) q (2 • α.val) (2 * r)
    ext g
    rw [Subgroup.mem_inf, Subgroup.mem_iSup_of_directed hdir,
      Subgroup.mem_iSup_of_directed hdir2]
    constructor
    · rintro ⟨⟨s, hs⟩, hz⟩
      have hs' : 2 * r < 2 * (s : ℝ) := mul_lt_mul_of_pos_left s.property two_pos
      exact ⟨⟨2 * s, hs'⟩, hord s ▸ ⟨hs, hz⟩⟩
    · rintro ⟨t, ht⟩
      have ht' : 2 * r < (t : ℝ) := t.property
      let s : Set.Ioi r := ⟨t / 2, show r < (t : ℝ) / 2 by linarith⟩
      have hs : 2 * (s : ℝ) = t := by change 2 * ((t : ℝ) / 2) = t; ring
      rw [← hs, ← hord] at ht
      exact ⟨⟨s, ht.1⟩, ht.2⟩

end MaximalUnramified

namespace MaximalUnramified

/-- If the depth `e` is at most `2 • d`, the two weighted terms meet in the
weighted doubled term at depth `2 • d`. -/
def FixedPointDoubleRootDepthStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (BG : BuildingData F G) (BH : BuildingData F H)
    (c : G ⟶ H) (h : rationalPoints H) (q : BG.S ⟶ BH.S)
    (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)
    (emb : BG.ReducedBuilding → BH.ReducedBuilding),
    CommGroupScheme.groupHom q ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c →
    (∀ g x, emb (g • x) = rationalPoints.map c g • emb x) →
    (∀ x, emb (BG.apartmentMap x) = h • BH.apartmentMap (a x)) →
    (∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i) →
    ∀ (x : BG.Apartment) (α : relativeRoots BG.i), (2 : ℕ) • α.val ≠ 0 →
      ∀ d e : DepthIndex, e ≤ 2 • d →
        BH.apartment.torusRestrictedDepthFiltration (a x) q α.val d ⊓
          BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) e =
          BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) (2 • d)

theorem torusRestrictedDepthFiltration_inf_double : FixedPointDoubleRootDepthStatement.{u} := by
  intro F _ _ _ _ G H _ _ BG BH c h q a emb htor he ha hroots x α hα2 d e hle
  let : Smooth H.X.hom := BH.isConnectedReductive.smooth
  have hB := BH.apartment.torusRestrictedDepthFiltration_le_rootGroupPoints (a x) q (2 • α.val)
    BG.isMaximalSplitTorus.isSplitSubtorus.1 BH.isMaximalSplitTorus.isSplitSubtorus.1 hα2 e
  have hEq := torusRestrictedDepthFiltration_inf_doubleRootGroupPoints BG BH c h q a htor
    emb he ha hroots x α hα2 d
  exact le_antisymm ((inf_le_inf_left _ hB).trans hEq.le)
    (le_inf (hEq.symm.le.trans inf_le_left)
      (BH.apartment.torusRestrictedDepthFiltration_antitone (a x) q _ hle))

end MaximalUnramified

end Langlands.Geometry.Building
