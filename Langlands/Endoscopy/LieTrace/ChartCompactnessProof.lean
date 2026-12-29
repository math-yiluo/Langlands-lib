import Langlands.Endoscopy.LieTrace.ChartCompactness
import Langlands.GroupScheme.Torus.ToralCoordinates
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Rational.MaximalTorusRationalConjugacyFinitenessProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.Endoscopy.Weighted.WeightTwoDescent

/-! # Compact representatives from integral torus charts -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel ToralCoordinates ValuativeRel Weighted.StableToralClassProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 5000

namespace ChartCompactness

variable {F K : Type u} [Field F] [ValuativeRel F] [Field K] [Algebra F K] [IsAlgClosure F K]

omit [IsAlgClosure F K] in
private theorem integral_map (z : F) : IsIntegral 𝒪[F] (algebraMap F K z) ↔ z ∈ 𝒪[F] := by
  let f := IsScalarTower.toAlgHom ↥𝒪[F] F K
  change IsIntegral 𝒪[F] (f z) ↔ _
  rw [isIntegral_algHom_iff f (algebraMap F K).injective, IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨a,h⟩ => h ▸ a.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem detects (z : K) (hz : z ≠ 0) :
    ∃ d : F, ¬ IsIntegral 𝒪[F] (algebraMap F K d * z) := by
  have h : IsAlgebraic 𝒪[F] z⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ↥𝒪[F] F K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨b,hb,hbz⟩ := h.exists_integral_multiple
  obtain ⟨a,ha⟩ := Valuation.IsNontrivial.exists_one_lt (v := valuation F)
  have hb' : (b : F) ≠ 0 := fun h => hb (Subtype.ext h)
  refine ⟨a / (b : F), fun hi => ha.not_ge ?_⟩
  have he : algebraMap F K a = algebraMap F K (a / (b : F)) * z * (b • z⁻¹) := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ↥𝒪[F] F K]
    change _ = _ * z * (algebraMap F K (b : F) * z⁻¹)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hz, mul_one, ← map_mul, div_mul_cancel₀ _ hb']
  apply (integral_map (K := K) a).mp
  rw [he]
  exact hi.mul hbz

private theorem box {n : ℕ} {I : Type*} (χ : I → (Fin n → F) → K)
    (hχ : ∀ x, x ≠ 0 → ∃ i, χ i x ≠ 0)
    (hs : ∀ i (a : F) x, χ i (a • x) = algebraMap F K a * χ i x)
    (U : F → Set (Fin n → F)) (hu : ∀ d, IsClosed (U d))
    (he : ∀ d x, x ∈ U d ↔ ∀ i, IsIntegral 𝒪[F] (algebraMap F K d * χ i x))
    (c : F) (hc : c ≠ 0) : ∃ L, IsCompact L ∧ U c ⊆ L := by
  classical
  let B : Set (Fin n → F) := {x | ∀ i, x i ∈ 𝒪[F]}
  have hO : IsCompact (𝒪[F] : Set F) := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have hB : IsCompact B := by
    have h : B = Set.univ.pi (fun _ => (𝒪[F] : Set F)) := by ext; simp [B, Set.mem_pi]
    rw [h]
    exact isCompact_univ_pi fun _ => hO
  let S := B ∩ ⋃ i : Fin n, {x : Fin n → F | x i = 1}
  have hS : IsCompact S := hB.inter_right (isClosed_iUnion_of_finite
    fun i => isClosed_eq (continuous_apply i) continuous_const)
  have hcover : S ⊆ ⋃ d : F, (U d)ᶜ := by
    rintro x ⟨-,hx⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have hx0 : x ≠ 0 := by
      change x i = 1 at hi
      rintro rfl
      exact zero_ne_one hi
    obtain ⟨j,hj⟩ := hχ x hx0
    obtain ⟨d,hd⟩ := detects (F := F) _ hj
    exact Set.mem_iUnion.mpr ⟨d, fun h => hd ((he d x).mp h j)⟩
  obtain ⟨s,hs'⟩ := hS.elim_finite_subcover _ (fun d => (hu d).isOpen_compl) hcover
  let f (d : F) (p : F × (Fin n → F)) := (p.1 * (d / c)) • p.2
  refine ⟨B ∪ ⋃ d ∈ s, f d '' ((𝒪[F] : Set F) ×ˢ S),
    hB.union (s.isCompact_biUnion fun d _ =>
      (hO.prod hS).image (by unfold f; fun_prop)), ?_⟩
  intro x hx
  by_cases h : x ∈ B
  · exact Or.inl h
  right
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => valuation F (x k))
    ⟨j, Finset.mem_univ j⟩
  let a := x i
  have ha : a ≠ 0 := by
    intro hz
    have hj' := hi j (Finset.mem_univ j)
    rw [show x i = 0 from hz, map_zero] at hj'
    exact hj (hj'.trans zero_le_one)
  have hSx : a⁻¹ • x ∈ S := by
    refine ⟨fun k => ?_, Set.mem_iUnion.mpr ⟨i,inv_mul_cancel₀ ha⟩⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact (valuation F).vle_one_iff.mp ((div_vle_one_iff ha).mpr
      ((valuation F).vle_iff_le.mpr (hi k (Finset.mem_univ k))))
  obtain ⟨d,hd,hout⟩ := Set.mem_iUnion₂.mp (hs' hSx)
  have hn : d / (a * c) ∉ 𝒪[F] := by
    intro hd'
    apply hout
    rw [he]
    intro k
    have hm := ((integral_map (K := K) _).mpr hd').mul ((he _ _).mp hx k)
    rw [hs, ← mul_assoc, ← map_mul]
    rw [← mul_assoc, ← map_mul] at hm
    rwa [show d / (a * c) * c = d * a⁻¹ by field_simp] at hm
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (by simp)
  have hin : a * c / d ∈ 𝒪[F] := by
    rw [← inv_div]
    exact ((valuation F).valuationSubring.mem_or_inv_mem (d / (a * c))).resolve_left hn
  refine Set.mem_iUnion₂.mpr ⟨d, hd, (a * c / d, a⁻¹ • x), ⟨hin,hSx⟩, ?_⟩
  change (a * c / d * (d / c)) • a⁻¹ • x = x
  rw [smul_smul, show a * c / d * (d / c) * a⁻¹ = 1 by field_simp, one_smul]

variable [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
private theorem one_torus (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j)
    (U : F → Set (Space G)) (hu : ∀ d, IsClopen (U d))
    (he : ∀ d x (X : TorusChart x), x ∈ U d ↔ X.Integral K d)
    (c : F) (hc : c ≠ 0) :
    ∃ L : Set (Space G), IsCompact L ∧ ∀ v : Additive (lieKernel T.toGrp F),
      Additive.ofMul (Lie.targetMap j F v.toMul) ∈ U c →
      Additive.ofMul (Lie.targetMap j F v.toMul) ∈ L := by
  let : IsAffineHom T.toGrp.X.hom := hj.2.1.isAffineHom
  let := hj.1.smooth
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let n := Module.finrank F (Space T.toGrp)
  let e : (Fin n → F) ≃ₗ[F] Space T.toGrp := (Module.finBasis F (Space T.toGrp)).equivFun.symm
  let f := (Lie.targetMapLinear j F).comp e.toLinearMap
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f
  let TK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T
  have ht : IsSplitTorus TK.toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hj.1
  let E := (Lie.kernelBaseChangeLinearEquiv F K T.toGrp K).symm
  let A := lieKernelMapLinear T.toGrp (Algebra.ofId F K)
  let χ := fun (i : characterLattice TK) (x : Fin n → F) => toralCoord TK (E (A (e x))) i
  have hχ : ∀ x, x ≠ 0 → ∃ i, χ i x ≠ 0 := by
    intro x hx
    by_contra! h
    apply hx
    apply e.injective
    apply Lie.lieKernelMapLinear_base_injective F K T.toGrp
    apply E.injective
    apply (toralCoord_bijective ht).injective
    simp only [map_zero]
    exact AddMonoidHom.ext h
  have hs : ∀ i (a : F) x, χ i (a • x) = algebraMap F K a * χ i x := by
    intro i a x
    unfold χ
    rw [e.map_smul, LinearMap.map_smulₛₗ, E.map_smul, map_smul]
    rfl
  have hm (d : F) (x : Fin n → F) : x ∈ f ⁻¹' U d ↔
      ∀ i, IsIntegral 𝒪[F] (algebraMap F K d * χ i x) :=
    he d (f x) ⟨T,j,hj,(e x).toMul,rfl⟩
  obtain ⟨B,hB,hsub⟩ := box χ hχ hs (fun d => f ⁻¹' U d)
    (fun d => (hu d).isClosed.preimage hf) hm c hc
  refine ⟨f '' B, hB.image hf, fun v hv => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective v
  exact ⟨x,hsub hv,rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem stable_chart (ht : TorusChartsStatement.{u}) (hG : IsConnectedReductive G)
    {x y : Space G} (X : TorusChart x) (hy : y ∈ stable G K x) : Nonempty (TorusChart y) := by
  let := hG.smooth
  let : IsAffineHom X.T.toGrp.X.hom := X.maximal.2.1.isAffineHom
  let j := (GroupScheme.baseChange (algebraBaseMap F K)).map X.i
  have hj : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj X.T) j :=
    (maximalTorusBaseChange F K G X.T X.i X.maximal.1 X.maximal.2.1).mp X.maximal
  let v := (Lie.kernelBaseChangeEquiv F K X.T.toGrp K).symm
    (lieKernelMap X.T.toGrp (Algebra.ofId F K) X.t)
  obtain ⟨g,hg⟩ := hy
  apply ht G hG (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj X.T) j hj y g⁻¹ v
  rw [← hg, adjoint_inv_apply]
  change Additive.ofMul (lieKernelMap G (Algebra.ofId F K) x.toMul) =
    Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
      (Lie.targetMap ((GroupScheme.baseChange (algebraBaseMap F K)).map X.i) K v))
  rw [← X.point, Lie.kernelBaseChangeEquiv_target X.i v]
  unfold v
  rw [MulEquiv.apply_symm_apply, lieKernelTarget_map]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [LocallyOfFiniteType G.X.hom] in
theorem move_chart {y : Space G} (Y : TorusChart y)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ G}
    (h : SubgroupConjugate Y.i j) :
    ∃ (g : rationalPoints G) (t : lieKernel T.toGrp F),
      g • y = Additive.ofMul (Lie.targetMap j F t) := by
  obtain ⟨g,a,ha⟩ := h
  refine ⟨g,Lie.targetMap a.hom F Y.t,?_⟩
  rw [GradedNilpotent.smul_eq_targetMapLinear_innerIso]
  apply Additive.toMul.injective
  change Lie.targetMap (G.innerIso g).hom F y.toMul =
    Lie.targetMap j F (Lie.targetMap a.hom F Y.t)
  rw [← Y.point, ← Lie.targetMap_comp_apply, ha, Lie.targetMap_comp_apply]

end ChartCompactness
open ChartCompactness

theorem chartCompactnessReduction : ChartCompactnessReductionStatement.{u} := by
  intro hcut ht F K _ _ _ _ _ _ _ _ G _ _ hG c hc
  obtain ⟨U,hu,hinv,hstable,he,-⟩ := hcut (K := K) G hG
  obtain ⟨n,T,j,hj,hcover⟩ := maximalTorusRationalConjugacyFiniteness F G hG
  choose L hL hmem using fun i => one_torus (T i) (j i) (hj i) U hu he c hc
  refine ⟨⋃ i, L i, isCompact_iUnion hL, ?_⟩
  rintro y ⟨x,X,hX,hy⟩
  obtain ⟨Y⟩ := stable_chart ht hG X hy
  obtain ⟨i,hi⟩ := hcover Y.T Y.i Y.maximal
  obtain ⟨g,t,hgy⟩ := move_chart (T := T i) Y hi
  refine ⟨g,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  rw [hgy]
  apply hmem i (Additive.ofMul t)
  change Additive.ofMul (Lie.targetMap (j i) F t) ∈ U c
  rw [← hgy, hinv, ← hstable c x y hy, he c x X]
  exact hX

end Langlands.Endoscopy.LieTrace
