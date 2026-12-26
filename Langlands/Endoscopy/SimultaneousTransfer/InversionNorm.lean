import Langlands.Endoscopy.SimultaneousTransfer.TrivialAuxiliary
import Langlands.Endoscopy.SimultaneousTransfer.InversionRegular
import Langlands.Endoscopy.SimultaneousTransfer.InversionDensity
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.Reductive.PinningConstruction
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # The geometric norm chart for the inversion twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion
open Langlands.GroupScheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 70000

section Pinning
variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X]
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (h : IsSplitTorus T.toGrp) (i : T.toGrp ≅ G)

/-- The pinned maximal torus is the entire geometric group in the chosen chart. -/
def torusPinning : SplitPinning G := by
  have hg := (IsSplitTorus.of_iso i.symm h).isConnectedReductive
  have hi : IsMaximalTorus i.hom := by
    simpa only [Category.id_comp] using (PointTarget.splitPair T h).2.1.comp_iso i
  let R := rootDatumExistenceIndependent K G hg T h i.hom hi
  let J := R.choose
  letI : Finite J := R.choose_spec.choose
  let P := R.choose_spec.choose_spec.choose
  have hP := R.choose_spec.choose_spec.choose_spec
  exact SplitPinning.ofRootDatum hg h i.hom hi P hP.1 hP.2 (by
    rw [roots_eq_empty_of_isCommMonObj h]
    exact fun _ hχ => False.elim hχ)

theorem empty_roots : IsEmpty (torusPinning T h i).rootIndex := by
  let P := torusPinning T h i
  refine ⟨fun j => ?_⟩
  have hmem : P.rootDatum.root j ∈ Set.range P.rootDatum.root := ⟨j, rfl⟩
  rw [P.isRootDatum.2.1, roots_eq_empty_of_isCommMonObj P.isSplitTorus] at hmem
  exact hmem

/-- No root vectors need to be chosen for the action of a torus automorphism. -/
def pinnedAut (a : T.toGrp ≅ T.toGrp) (b : G ≅ G) (sq : i.hom ≫ b.hom = a.hom ≫ i.hom) :
    (torusPinning T h i).Iso (torusPinning T h i) where
  torusIso := CommGroupScheme.isoOfGroupIso (T := T) (U := T) a
  groupIso := b
  square := sq
  indexEquiv := Equiv.refl _
  root_eq j := ((empty_roots T h i).false j).elim
  coroot_eq j := ((empty_roots T h i).false j).elim
  simple_iff _ := Iff.rfl
  rootVector_eq j := ((empty_roots T h i).false j.val).elim

end Pinning

variable (F : Type) [Field F] [CharZero F]
local notation "Ω" => AlgebraicClosure F
local notation "b" => toAlgebraicClosure F
local notation "G" => geometricGroup (torus F)
local notation "H" => geometricGroup (PointTarget.group F)
local notation "T" => Gm (Spec (CommRingCat.of Ω))
private abbrev targetTorus (K : Type) [Field K] :=
  (CommGroupScheme.baseChange (toAlgebraicClosure K)).obj
    (trivialCommGroupScheme (Spec (CommRingCat.of K)))
local notation "U" => targetTorus F
local notation "α" => geometricTwist (twist F)
local notation "θ" => geometricTwist (PointTarget.twist F)

local instance commG : IsCommMonObj (G).X :=
  ((CommGroupScheme.baseChange b).obj (Gm (Spec (CommRingCat.of F)))).comm
local instance commH : IsCommMonObj (H).X := (U).comm

omit [CharZero F] in
/-- The base change of the trivial target still has just one geometric point. -/
theorem target_unique : Subsingleton (rationalPoints H) := by
  refine ⟨fun x y => ?_⟩
  apply (baseChangePointsEquiv b (PointTarget.group F) (Over.mk (𝟙 _))).injective
  exact CartesianMonoidalCategory.toUnit_unique _ _

omit [CharZero F] in
theorem comp_geometric_inverse {V : Over (Spec (CommRingCat.of Ω))} (x : V ⟶ (G).X) :
    x ≫ (α).hom.hom.hom = x⁻¹ := by
  apply (baseChangePointsEquiv b (torus F) V).injective
  change baseChangePointsEquiv b (torus F) V
    (x ≫ ((Over.pullback b).mapGrp.map (inverseMap F)).hom.hom) = _
  rw [baseChangePointsEquiv_comp, comp_inverseMap, map_inv]

omit [CharZero F] in
theorem inverse_square : (Gm.baseChangeIso b).inv ≫ (α).hom =
    (twist Ω).hom ≫ (Gm.baseChangeIso b).inv := by
  apply hom_ext_points
  intro V x
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    comp_geometric_inverse]
  change _ = (x ≫ (inverseMap Ω).hom.hom) ≫ _
  rw [comp_inverseMap, GrpObj.inv_comp]

omit [CharZero F] in
theorem inversion_coboundary (t : rationalPoints (torus Ω)) :
    ∃ s, t = s * (rationalPoints.map (inverseMap Ω) s)⁻¹ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (scalar t).val (n := 2) (by decide)
  have hn : z ≠ 0 := by
    intro h
    apply (scalar t).ne_zero
    rw [← hz, h, zero_pow (by decide : 2 ≠ 0)]
  let s := scalar.symm (Units.mk0 z hn)
  refine ⟨s, ?_⟩
  have hi : rationalPoints.map (inverseMap Ω) s = s⁻¹ := comp_inverseMap Ω s
  rw [hi, inv_inv]
  apply scalar.injective
  rw [map_mul, show scalar s = Units.mk0 z hn from scalar.apply_symm_apply _]
  exact Units.ext (by simpa [pow_two] using hz.symm)

/-- The quotient of the split torus by `1 - inversion` is the trivial torus. -/
def inversionChart : NormChart α θ where
  P := torusPinning T isSplitTorus_gm (Gm.baseChangeIso b).symm
  Q := torusPinning U ((isSplitTorus_trivial _).baseChange b) (Iso.refl H)
  e := 1
  e' := 1
  a := pinnedAut T isSplitTorus_gm (Gm.baseChangeIso b).symm (twist Ω) α (inverse_square F)
  pinned := by
    apply Iso.ext
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
    rfl
  central := by
    apply Iso.ext
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
    exact (GroupScheme.baseChange b).map_id _
  ξ := 0
  onto := fun y => ⟨1, (target_unique F).elim _ y⟩
  kernel := fun t => ⟨fun _ => inversion_coboundary F t, fun _ => (target_unique F).elim _ _⟩
  torusAffine := inferInstanceAs (IsAffineHom (torus Ω).X.hom)
  torusFinite := inferInstanceAs (LocallyOfFiniteType (torus Ω).X.hom)

omit [CharZero F] in
theorem chart_weyl : (inversionChart F).WeylCompatibility := by
  intro y _ _
  refine ⟨1, ?_, fun t => ⟨t, ?_, (target_unique F).elim _ _⟩⟩
  · rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]
  · rw [inv_one, one_mul, mul_one]

theorem chart_det : (inversionChart F).twistDet = 2 := by
  have h := movingDet_eq (1 : rationalPoints (torus Ω))
  rw [adjointDifferential, adjoint_eq] at h
  exact h

/-- The norm from the twisted multiplicative group to the point, over the ground field. -/
def normData : NormData (twist F) (PointTarget.twist F) where
  chart := inversionChart F
  weyl := chart_weyl F
  det := 2
  nonzero := by norm_num
  descends := by rw [chart_det, map_ofNat]

omit [CharZero F] in
theorem chart_related (δ : rationalPoints H) (p : rationalPoints G) :
    (inversionChart F).Related δ p := by
  obtain ⟨t, ht⟩ := (rationalPoints.mapEquiv (Gm.baseChangeIso b).symm).surjective p
  refine ⟨t, 1, 1, ?_, (target_unique F).elim _ _⟩
  rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one,
    show (inversionChart F).e = 1 from rfl, mul_one]
  exact ht

theorem norm_related (δ : rationalPoints (PointTarget.group F)) (p : rationalPoints (torus F)) :
    (normData F).Related δ p := chart_related F _ _

theorem norm_strong (δ : rationalPoints (PointTarget.group F)) : (normData F).Strong δ :=
  ⟨_, chart_related F _ _, (regularModel (1 : rationalPoints (torus F))).geometric⟩

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
