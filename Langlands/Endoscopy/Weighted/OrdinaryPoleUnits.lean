import Langlands.Endoscopy.Weighted.PoleTorusUnits
import Langlands.Endoscopy.Weighted.OrdinaryShift
import Langlands.Endoscopy.Weighted.IntegralBaseComparison
import Langlands.GroupScheme.Reductive.AdjointOuterFiniteOrder

/-! # Character test for integral centralizer points at a simple discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Nonstandard Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence RationalLie
open GroupScheme.TorusPointsTensorGalois
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie RationalLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 14000

namespace PoleTorus
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {T V : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "BG" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private theorem action {j : T.toGrp ⟶ M} {i : V.toGrp ⟶ M} {g : Points K M}
    {c : (BC).obj T ≅ (BC).obj V} (hc : ConjugatesTori K j i g c)
    (t : Points K T.toGrp) :
    overField K M (rationalPoints.map ((BG).map i)
        (rationalPoints.map (CommGroupScheme.groupHom c.hom) (sectionOver K t))) =
      g * (t ≫ j.hom.hom) * g⁻¹ := by
  have he : rationalPoints.map ((BG).map i)
        (rationalPoints.map (CommGroupScheme.groupHom c.hom) (sectionOver K t)) =
      rationalPoints.map (((BG).obj M).innerIso (sectionOver K g)).hom
        (rationalPoints.map ((BG).map j) (sectionOver K t)) := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom]
    rw [show CommGroupScheme.groupHom c.hom ≫ (BG).map i = _ from hc]
  rw [he, rationalPoints_map_innerIso_hom, map_mul, map_mul, map_inv, overField_map]
  change (overField K M) ((overField K M).symm g) *
      ((overField K T.toGrp) ((overField K T.toGrp).symm t) ≫ j.hom.hom) *
      ((overField K M) ((overField K M).symm g))⁻¹ = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

private theorem centralizes [IsAffineHom M.X.hom] {y : Space M}
    {j : T.toGrp ⟶ M} (hj : (Lie.elementCentralizer M y.toMul).IsRepresentedBy j)
    {d : Points K M} (hd : d • (GeometricLie.extend K M y).val = (GeometricLie.extend K M y).val)
    (t : Points K T.toGrp) : Commute d (t ≫ j.hom.hom) := by
  have h := (Lie.mem_elementCentralizer_adjoint_iff M y.toMul d).mpr hd
  rw [← hj.2, SubgroupFunctor.mem_range] at h
  obtain ⟨s, rfl⟩ := h
  change (s ≫ j.hom.hom) * (t ≫ j.hom.hom) = (t ≫ j.hom.hom) * (s ≫ j.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm s t]

private theorem change_origin {G : Type*} [Group G] {g d a j : G}
    (h : Commute (g⁻¹ * (d * a)) j) :
    a * j * a⁻¹ = d⁻¹ * (g * j * g⁻¹) * d := by
  calc
    _ = d⁻¹ * g * ((g⁻¹ * (d * a)) * j) * a⁻¹ := by group
    _ = _ := by rw [h.eq]; group

private theorem cancel_units {G : Type*} [Group G] (H : Subgroup G) {k : G} (hk : k ∈ H)
    (d t : G) : (d * k)⁻¹ * t * (d * k) ∈ H ↔ d⁻¹ * t * d ∈ H := by
  rw [mul_inv_rev, mul_assoc k⁻¹ d⁻¹ t, mul_assoc k⁻¹ (d⁻¹ * t) (d * k),
    ← mul_assoc (d⁻¹ * t), H.mul_mem_cancel_left (H.inv_mem hk), H.mul_mem_cancel_right hk]

end PoleTorus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

namespace LocalLieFamily.OrdinaryChart
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {b : RegularParameter π ρ S}
    {Z : ToralPoint D (SeparableClosure F)} {i : D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    (A : U.OrdinaryChart b Z) (N : C.ToralModel)
local notation "P" => C.P.toSplitPinning
local notation "T₀" => baseChanged F (inertiaFixedField F) A.T.toGrp
local notation "gT" => _root_.CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))) A.T
local notation "τ" t => towerPoint (SeparableClosure F) A.T.toGrp t
local notation "v₀" t => sectionOver (SeparableClosure F) (τ t)
local notation "v₁" t => rationalPoints.map (CommGroupScheme.groupHom A.c.hom) (v₀ t)
local notation "j₁" => rationalPoints.map C.P.toSplitPinning.inclusion

private theorem point_criterion (a : rationalPoints C.M) {d : Points Ω C.M}
    (hd : C.Diagonalizes (a • U.y b) Z d) (t : rationalPoints T₀) :
    t ∈ torusUnits (A.j ≫ (C.M.innerIso a).hom) N.levi ↔
      d⁻¹ * overField Ω C.M (j₁ (v₁ t)) * d ∈ modelPoints N.levi := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  have hδ : (A.g⁻¹ * (d * rationalImage Ω a)) • (GeometricLie.extend Ω C.M (U.y b)).val =
      (GeometricLie.extend Ω C.M (U.y b)).val := by
    rw [mul_smul, inv_smul_eq_iff, mul_smul]
    have he := LocalLevi.diagonalizes_iff.mp hd
    rw [GeometricLie.extend_smul] at he
    exact he.trans (LocalLevi.diagonalizes_iff.mp A.diagonalizes).symm
  have hc := PoleTorus.centralizes A.hj hδ (τ t)
  rw [torusUnits, Subgroup.mem_comap, ← towerPoint_mem_modelPoints_iff,
    towerPoint_map, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    rationalImage_constant, PoleTorus.change_origin hc, ← PoleTorus.action A.conj (τ t)]
  rfl

private theorem read_character (t : rationalPoints T₀) (x : D.X) :
    torusCharEval (P).torus (C.L.weight x) (v₁ t) =
      torusCharEval gT (A.characters x) (v₀ t) :=
  PoleTorus.eval_map A.c.hom _ _

local notation "valχ" t:arg x:arg => (torusCharEval gT (A.characters x) (v₀ t) : SeparableClosure F)

private theorem character_test (t : rationalPoints T₀) :
    (∀ χ, ν (torusCharEval (P).torus χ (v₁ t) : Ω) = 0) ↔
    ∀ x : D.X, ν (valχ t x) = 0 := by
  refine ⟨fun h x => ?_, fun h χ => ?_⟩
  · rw [← A.read_character]
    exact h _
  · obtain ⟨x, rfl⟩ := C.L.weight.surjective χ
    rw [A.read_character]
    exact h x

private theorem opposite_test (t : rationalPoints T₀) (hu : ∀ x : D.X, ν (valχ t x) = 0)
    (x : D.X) : ν ((valχ t (-x)) - 1) = ν ((valχ t x) - 1) := by
  have he : torusCharEval gT (A.characters (-x)) (v₀ t) =
      (torusCharEval gT (A.characters x) (v₀ t))⁻¹ := by
    change (PoleTorus.evalHom (T := gT) (v₀ t) (A.characters (-x))).toMul = _
    rw [map_neg, map_neg]
    rfl
  have hm : ((valχ t (-x)) - 1) * (valχ t x) = -((valχ t x) - 1) := by
    rw [sub_mul, he, Units.inv_mul, one_mul, neg_sub]
  have hv := congrArg (ν) hm
  rwa [AddValuation.map_mul, hu, add_zero, AddValuation.map_neg] at hv

private theorem exceptional_test (R : N.RamifiedDiagonalization (U.y b) Z i)
    (ht : ToralPoint.OnePair F Z S i (1/2)) (t : rationalPoints T₀)
    (hu : ∀ x : D.X, ν (valχ t x) = 0) :
    ν ((torusCharEval (P).torus ((P).rootDatum.root R.a) (v₁ t) : Ω) - 1) =
      ν ((valχ t (D.datum.root i)) - 1) := by
  have hp : (C.L.index R.a).val = i ∨ (C.L.index R.a).val = D.datum.reflectionPerm i i := by
    by_contra! he
    exact R.exceptional.exceptional (by rw [R.value_eq]; exact ht.unit _ (C.L.index R.a).property he.1 he.2)
  rw [← C.L.root, A.read_character]
  rcases hp with he | he
  · rw [he]
  · rw [he, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      A.opposite_test t hu]

/-- In the ordinary chart, the integral subgroup at an integral translate is
cut out by character units and one congruence at depth one half. -/
theorem translated_units_iff (h : U.Integral)
    (hr : ∀ a ∈ S, ∀ b ∈ S, D.datum.reflectionPerm a b ∈ S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hb : b.Integral) (ht : ToralPoint.OnePair F Z S i (1/2))
    (ho : FML.ord F (lieDiscriminant F (U.y b)) = 1)
    (a : rationalPoints C.M) (ha : a • U.y b ∈ lattice N.levi) (t : rationalPoints T₀) :
    t ∈ torusUnits (A.j ≫ (C.M.innerIso a).hom) N.levi ↔
      (∀ x : D.X, ν (valχ t x) = 0) ∧
      ((1/2 : ℝ) : WithTop ℝ) ≤ ν ((valχ t (D.datum.root i)) - 1) := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  obtain ⟨R⟩ := U.ramifiedDiagonalization h N hr p hw A.hx hb ht
  obtain ⟨r⟩ : Nonempty (KostantRootMaps (P) (fun _ => 1)) :=
    PinnedOrbit.rootMaps C.weylM (by simp)
  obtain ⟨W⟩ := N.exists_fixedLift h.pinning R.a
  have hc : GeometricConjugate (U.y b) (a • U.y b) :=
    ⟨rationalImage Ω a, (GeometricLie.extend_smul Ω C.M a _).symm⟩
  obtain ⟨X⟩ := R.poleForm p ht h.pinning (toralRegular_of_toralOrbit b A.hx)
    ((b.integral_iff A.hx).mp hb) ho r W ha hc
  have hp := LocalLevi.ToralModel.RamifiedDiagonalization.odd (C := C) p R.a
  have hk := (towerPoint_ramified_integral_iff N.levi R.Q X.k).mpr X.integral
  rw [A.point_criterion N a X.diagonal, map_mul, PoleTorus.cancel_units _ hk,
    N.upperAt_spec, ← map_inv, ← map_mul, ← map_mul, overField_mem_modelPoints_iff]
  refine (N.pole_torus_criterion r W h.pinning p hp X.order (v₁ t)).trans ?_
  rw [A.character_test]
  exact and_congr_right fun hu => by rw [A.exceptional_test N R ht t hu]

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
