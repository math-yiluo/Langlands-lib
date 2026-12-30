import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.RadicalChart
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction
import Langlands.Endoscopy.MW.PointedSpaceProof
import Langlands.GroupScheme.Rational.LeviRetraction
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Rational charts for a twisted parabolic with a prescribed Levi embedding -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The algebraic data for a parabolic with fixed Levi inclusion and origin.
The twisted adjoint action preserves the radical as a group scheme. -/
structure SchemeParabolic (X M : SourceSpace F) (i : M.G ⟶ X.G) (z : rationalPoints X.G) where
  P : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  [affineU : IsAffineHom U.X.hom]
  [finiteU : LocallyOfFiniteType U.X.hom]
  incl : P ⟶ X.G
  levi : M.G ⟶ P
  radical : U ⟶ P
  parabolic : IsParabolicSubgroup incl
  rational : IsRationalLeviSubgroup levi
  unipotent : LeviSubgroup.IsGeometricUnipotentRadical radical
  decomposition : IsIso (subgroupMultiplication levi radical)
  inclusion : levi ≫ incl = i
  twist : M.α.hom ≫ i = i ≫ (adjointAt X.α z).hom
  action : rationalPoints M.G → (U ≅ U)
  square : ∀ m, (action m).hom ≫ radical ≫ incl =
    (radical ≫ incl) ≫ (adjointAt X.α (rationalPoints.map i m * z)).hom

attribute [instance] SchemeParabolic.affineU SchemeParabolic.finiteU

namespace SchemeParabolic

variable {X M : SourceSpace F} {i : M.G ⟶ X.G} {z : rationalPoints X.G}
  (A : SchemeParabolic X M i z)

/-- The subgroup of ambient rational points of the radical. -/
abbrev points : Subgroup (rationalPoints X.G) := (rationalPoints.map (A.radical ≫ A.incl)).range

private theorem affineRadical : IsAffine A.U.X.left := isAffine_of_isAffineHom A.U.X.hom

private theorem affineParabolic : IsAffine A.P.X.left := by
  have := A.rational.isAffineHom
  exact isAffine_of_isAffineHom A.P.X.hom

attribute [local instance] affineRadical affineParabolic

include A in
theorem closedEmbedding : IsClosedEmbedding (rationalPoints.map i) := by
  have hi : IsClosedSubgroup i := A.inclusion ▸
    A.rational.isClosedSubgroup.comp A.parabolic.isClosedSubgroup
  have : IsClosedImmersion i.hom.hom.left := hi
  exact isClosedEmbedding_rationalPointMap F i.hom.hom

private theorem closedRadical :
    IsClosedEmbedding (rationalPoints.map (A.radical ≫ A.incl)) := by
  have h : IsClosedSubgroup (A.radical ≫ A.incl) :=
    A.unipotent.1.isClosedSubgroup.comp A.parabolic.isClosedSubgroup
  have : IsClosedImmersion (A.radical ≫ A.incl).hom.hom.left := h
  exact isClosedEmbedding_rationalPointMap F (A.radical ≫ A.incl).hom.hom

theorem closed : IsClosed (A.points : Set (rationalPoints X.G)) :=
  A.closedRadical.isClosed_range

private def radicalEquiv : rationalPoints A.U ≃ₜ* A.points := by
  let f := rationalPoints.map (A.radical ≫ A.incl)
  let g := f.codRestrict A.points (fun x => ⟨x, rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => A.closedRadical.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let e := MulEquiv.ofBijective g hg
  refine { e with
    continuous_toFun := A.closedRadical.continuous.subtype_mk _
    continuous_invFun := A.closedRadical.isInducing.continuous_iff.mpr ?_ }
  have h : f ∘ e.symm = Subtype.val := funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  change Continuous (f ∘ e.symm)
  rw [h]
  exact continuous_subtype_val

private def adU (m : rationalPoints M.G) : A.points ≃ₜ* A.points :=
  let e : rationalPoints A.U ≃ₜ* rationalPoints A.U :=
    { toMulEquiv := rationalPoints.mapEquiv (A.action m)
      continuous_toFun := continuous_rationalPointMap F (A.action m).hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F (A.action m).inv.hom.hom }
  (A.radicalEquiv.symm.trans e).trans A.radicalEquiv

private theorem restrict (m : rationalPoints M.G) (u : A.points) :
    (A.adU m u).val = (rationalTwist X.α).ad (rationalPoints.map i m * z) u.val := by
  obtain ⟨x, rfl⟩ := A.radicalEquiv.surjective u
  rw [rationalTwist_ad_eq]
  simp only [adU, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_apply]
  change rationalPoints.map (A.radical ≫ A.incl) (rationalPoints.map (A.action m).hom x) =
    rationalPoints.map _ (rationalPoints.map (A.radical ≫ A.incl) x)
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, A.square]

/-- Multiplication by the radical is a homeomorphism onto the parabolic on rational points. -/
private def decompositionHomeomorph :
    rationalPoints M.G × rationalPoints A.U ≃ₜ rationalPoints A.P := by
  have := A.decomposition
  have : IsClosedImmersion A.incl.hom.hom.left := A.parabolic.isClosedSubgroup
  have : LocallyOfFiniteType A.P.X.hom := by
    rw [← A.incl.hom.hom.w]
    infer_instance
  have hl : Continuous (rationalPoints.map A.levi) :=
    continuous_rationalPointMap F A.levi.hom.hom
  have hr : Continuous (rationalPoints.map A.radical) :=
    continuous_rationalPointMap F A.radical.hom.hom
  exact
    { toFun := fun q => rationalPoints.map A.levi q.1 * rationalPoints.map A.radical q.2
      invFun := fun p => (leviComponent A.levi A.radical p, radicalComponent A.levi A.radical p)
      left_inv := fun q => Prod.ext (leviComponent_product A.levi A.radical q.1 q.2)
        (radicalComponent_product A.levi A.radical q.1 q.2)
      right_inv := fun p => leviComponent_mul_radicalComponent A.levi A.radical p
      continuous_toFun := (hl.comp continuous_fst).mul (hr.comp continuous_snd)
      continuous_invFun :=
        (continuous_rationalPointMap F (inv (subgroupMultiplication A.levi A.radical) ≫
          CartesianMonoidalCategory.fst M.G.X A.U.X)).prodMk
        (continuous_rationalPointMap F (inv (subgroupMultiplication A.levi A.radical) ≫
          CartesianMonoidalCategory.snd M.G.X A.U.X)) }

theorem product : IsClosedEmbedding (fun q : rationalPoints M.G × A.points =>
    rationalPoints.map i q.1 * q.2.val) := by
  have : IsClosedImmersion A.incl.hom.hom.left := A.parabolic.isClosedSubgroup
  have hi : IsClosedEmbedding (rationalPoints.map A.incl) :=
    isClosedEmbedding_rationalPointMap F A.incl.hom.hom
  let e := (Homeomorph.refl (rationalPoints M.G)).prodCongr A.radicalEquiv.symm.toHomeomorph
  have h : (fun q : rationalPoints M.G × A.points => rationalPoints.map i q.1 * q.2.val) =
      rationalPoints.map A.incl ∘ A.decompositionHomeomorph ∘ e := by
    funext ⟨m, u⟩
    obtain ⟨x, rfl⟩ := A.radicalEquiv.surjective u
    change rationalPoints.map i m * rationalPoints.map (A.radical ≫ A.incl) x =
      rationalPoints.map A.incl (rationalPoints.map A.levi m *
        rationalPoints.map A.radical (A.radicalEquiv.symm (A.radicalEquiv x)))
    rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, A.inclusion]
  rw [h]
  exact hi.comp (A.decompositionHomeomorph.isClosedEmbedding.comp e.isClosedEmbedding)

private theorem adU_val (m : rationalPoints M.G) (u : A.points) :
    (A.adU m u).val = (rationalPoints.map i m * z) * rationalPoints.mapEquiv X.α u.val *
      (rationalPoints.map i m * z)⁻¹ := by
  rw [A.restrict, rationalTwist_ad_eq]
  exact MW.OriginChange.mapRat X.α _ _

private theorem twistedProduct :
    IsClosedEmbedding (fun q : rationalPoints M.G × A.points =>
      (rationalTwist X.α).right (rationalPoints.map i q.1 * z) q.2.val) := by
  let e := (Homeomorph.refl (rationalPoints M.G)).prodCongr (A.adU 1).toHomeomorph
  have h : (fun q : rationalPoints M.G × A.points =>
      (rationalTwist X.α).right (rationalPoints.map i q.1 * z) q.2.val) =
      (Homeomorph.mulRight z) ∘ (fun q : rationalPoints M.G × A.points =>
        rationalPoints.map i q.1 * q.2.val) ∘ e := by
    funext ⟨m, u⟩
    change rationalPoints.map i m * z * rationalPoints.mapEquiv X.α u.val =
      rationalPoints.map i m * (A.adU 1 u).val * z
    rw [A.adU_val, map_one, one_mul]
    group
  rw [h]
  exact (Homeomorph.mulRight z).isClosedEmbedding.comp (A.product.comp e.isClosedEmbedding)

private theorem haarChar_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (e f : G ≃ₜ* G) (B : Set G) (hB : 1 ∈ B) (hc : IsCompact B) (ho : IsOpen B)
    (he : e ⁻¹' B = f ⁻¹' B) : mulEquivHaarChar e = mulEquivHaarChar f := by
  have h1 := mulEquivHaarChar_smul_preimage (X := B) Measure.haar e
  have h2 := mulEquivHaarChar_smul_preimage (X := B) Measure.haar f
  rw [he] at h1
  have hpos : Measure.haar (f ⁻¹' B) ≠ 0 :=
    (ho.preimage f.continuous).measure_ne_zero _ ⟨1, by simpa using hB⟩
  have hfin : Measure.haar (f ⁻¹' B) ≠ ∞ :=
    (f.toHomeomorph.isClosedEmbedding.isCompact_preimage hc).measure_lt_top.ne
  exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hpos hfin).mp (h1.trans h2.symm))

private theorem locCompact : LocallyCompactSpace A.points := A.closed.locallyCompactSpace

attribute [local instance] locCompact

variable (K : Subgroup (rationalPoints X.G))
  (hc : IsCompact (K : Set (rationalPoints X.G))) (ho : IsOpen (K : Set (rationalPoints X.G)))

include hc ho in
private theorem smooth : IsLocallyConstant (fun y => mulEquivHaarChar (A.adU y)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  have hcont : Continuous (fun t => rationalPoints.map i t * (rationalPoints.map i y)⁻¹) :=
    A.closedEmbedding.continuous.mul continuous_const
  have hn : ∀ᶠ t in 𝓝 y, rationalPoints.map i t * (rationalPoints.map i y)⁻¹ ∈ K :=
    hcont.continuousAt.eventually (ho.eventually_mem (by simp))
  filter_upwards [hn] with t ht
  let B := (Subtype.val : A.points → rationalPoints X.G) ⁻¹' (K : Set (rationalPoints X.G))
  apply haarChar_eq _ _ B K.one_mem (A.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
    (ho.preimage continuous_subtype_val)
  ext u
  let k := rationalPoints.map i t * (rationalPoints.map i y)⁻¹
  have h : (A.adU t u).val = k * (A.adU y u).val * k⁻¹ := by
    rw [A.adU_val, A.adU_val]
    dsimp [k]
    group
  change (A.adU t u).val ∈ K ↔ (A.adU y u).val ∈ K
  rw [h]
  constructor
  · intro hmem
    have hh := K.mul_mem (K.mul_mem (K.inv_mem ht) hmem) ht
    change k⁻¹ * (k * _ * k⁻¹) * k ∈ K at hh
    simpa only [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, inv_mul_cancel,
      one_mul] using hh
  · exact fun hu => K.mul_mem (K.mul_mem ht hu) (K.inv_mem ht)

include A in
private theorem right (y m : rationalPoints M.G) :
    rationalPoints.map i ((rationalTwist M.α).right y m) * z =
      (rationalTwist X.α).right (rationalPoints.map i y * z) (rationalPoints.map i m) := by
  have h : rationalPoints.map i (rationalPoints.map M.α.hom m) =
      rationalPoints.map (adjointAt X.α z).hom (rationalPoints.map i m) := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, A.twist]
  change rationalPoints.map i (y * rationalPoints.map M.α.hom m) * z =
    rationalPoints.map i y * z * rationalPoints.mapEquiv X.α (rationalPoints.map i m)
  rw [map_mul, h]
  change rationalPoints.map i y * rationalPoints.mapEquiv (adjointAt X.α z) _ * z = _
  rw [MW.OriginChange.mapRat, mul_assoc, inv_mul_cancel_right, mul_assoc]

private def chart : ParabolicChart (rationalTwist X.α) (rationalTwist M.α) := by
  have : LocallyCompactSpace K := hc.isClosed.locallyCompactSpace
  refine {
    ambient := rationalTwist_isTopological X.α
    levi := rationalTwist_isTopological M.α
    i := ⟨rationalPoints.map i, A.closedEmbedding.continuous⟩
    inj := A.closedEmbedding.injective
    j := fun m => rationalPoints.map i m * z
    left := fun m y => by
      change rationalPoints.map i (m * y) * z = rationalPoints.map i m * (rationalPoints.map i y * z)
      rw [map_mul, mul_assoc]
    right := A.right
    U := A.points
    closed := A.closed
    product := A.twistedProduct
    K := K
    compact := hc
    du := Measure.haar
    dk := Measure.haar
    adU := A.adU
    restrict := A.restrict
    root := fun y => NNReal.sqrt (mulEquivHaarChar (A.adU y))
    positive := fun y => NNReal.sqrt_pos.2 (mulEquivHaarChar_pos _)
    smooth := (A.smooth K hc ho).comp _
    modulus := ?_ }
  intro y
  have hn : (mulEquivHaarChar (A.adU y) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (mulEquivHaarChar_pos (A.adU y)).ne'
  have hs := mulEquivHaarChar_smul_map Measure.haar (A.adU y)
  rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
  conv_rhs => rw [← hs]
  rw [ENNReal.smul_def (mulEquivHaarChar (A.adU y)), smul_smul,
    ENNReal.inv_mul_cancel hn ENNReal.coe_ne_top, one_smul]

/-- Coordinates with a specified compact open subgroup and initial Haar measures. -/
def toCoordinates : LeviCoordinates X.α M.α where
  reductive := X.D.reductive
  finiteOrder := X.D.finiteOrder
  leviOrder := M.D.finiteOrder
  P := A.P
  U := A.U
  incl := A.incl
  levi := A.levi
  radical := A.radical
  parabolic := A.parabolic
  rational := A.rational
  unipotent := A.unipotent
  decomposition := A.decomposition
  z := z
  twist := by rw [A.inclusion]; exact A.twist
  chart := A.chart K hc ho
  points := fun m => by rw [A.inclusion]; rfl
  origin := fun _ => rfl
  range := rfl
  action := A.action
  square := A.square

#check toCoordinates

end SchemeParabolic
end Langlands.Stabilization.Local.WeightedPadic
