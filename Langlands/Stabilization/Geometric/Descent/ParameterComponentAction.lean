import Langlands.Stabilization.Geometric.Descent.ParameterFixedRoots
import Langlands.GroupScheme.Torus.EtaleLocalMaximalConjugacyProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.RootKernelTorus
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # Representing components of a centralizer by torus actions -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.IdentityComponent

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
  {i : T.toGrp ⟶ G} {c : C ⟶ G} {d e : T ≅ T} {p q : RationalComponentQuotient C}

/-- A component is represented by the given action if it has a representative
 inducing that torus automorphism under the map to the ambient group. -/
def ComponentAction (c : C ⟶ G) (i : T.toGrp ⟶ G) (q : RationalComponentQuotient C)
    (d : T ≅ T) : Prop :=
  ∃ n : rationalPoints C, rationalComponentProjection C n = q ∧
    IsNormalizingPoint i (rationalPoints.map c n) d

namespace ComponentAction

theorem one (c : C ⟶ G) (i : T.toGrp ⟶ G) : ComponentAction c i 1 (Iso.refl T) :=
  ⟨1, map_one _, by rw [map_one]; exact IsNormalizingPoint.one⟩

theorem mul (hp : ComponentAction c i p d) (hq : ComponentAction c i q e) :
    ComponentAction c i (p * q) (e ≪≫ d) := by
  obtain ⟨x, rfl, hx⟩ := hp
  obtain ⟨y, rfl, hy⟩ := hq
  exact ⟨x * y, map_mul _ _ _, by rw [map_mul]; exact hx.mul hy⟩

theorem inv (hp : ComponentAction c i p d) : ComponentAction c i p⁻¹ d.symm := by
  obtain ⟨x, rfl, hx⟩ := hp
  exact ⟨x⁻¹, map_inv _ _, by rw [map_inv]; exact hx.inv⟩

/-- Trivial component means the same action has a representative in the
 identity component. -/
theorem neutral : ComponentAction c i 1 d ↔
    ∃ y : rationalPoints (identityComponent C),
      IsNormalizingPoint i (rationalPoints.map (identityComponentι C ≫ c) y) d := by
  constructor
  · rintro ⟨n, hn, hd⟩
    rw [← MonoidHom.mem_ker, ker_rationalComponentProjection, mem_rationalIdentitySubgroup] at hn
    obtain ⟨y, rfl⟩ := hn
    refine ⟨y, ?_⟩
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using hd
  · rintro ⟨y, hy⟩
    refine ⟨y ≫ (identityComponentι C).hom.hom, ?_, ?_⟩
    · rw [← MonoidHom.mem_ker, ker_rationalComponentProjection, mem_rationalIdentitySubgroup]
      exact ⟨y, rfl⟩
    · simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using hy

/-- A torus action determines the component when the ambient torus is
 maximal in a connected reductive group and factors through the neutral subgroup. -/
theorem unique (hG : IsConnectedReductive G) (hi : IsMaximalTorus i) (hc : IsClosedSubgroup c)
    (j : T.toGrp ⟶ identityComponent C) (hj : j ≫ identityComponentι C ≫ c = i)
    (hp : ComponentAction c i p d) (hq : ComponentAction c i q d) : p = q := by
  have h := hp.inv.mul hq
  rw [show d ≪≫ d.symm = Iso.refl T by ext; simp] at h
  obtain ⟨x, hx, hx'⟩ := h
  have hz := centralizerPoints_le_torusCentralizer i hx'
  rw [maximalTorusCentralizer k G hG T i hi] at hz
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hz
  have hr : rationalComponentProjection C x = 1 := by
    rw [← MonoidHom.mem_ker, ker_rationalComponentProjection, mem_rationalIdentitySubgroup]
    refine ⟨z ≫ j.hom.hom, ?_⟩
    have := hc.mono_overHom
    apply (cancel_mono c.hom.hom).mp
    rw [← hj, Grp.comp_hom_hom, Grp.comp_hom_hom, rationalPoints.map_apply] at hz
    simpa only [Category.assoc] using hz
  rw [hx] at hr
  exact (inv_mul_eq_one.mp hr)

/-- Over an algebraically closed field the identity component supplies a
 correction making any given representative normalize the maximal torus. -/
theorem exists_action [IsAlgClosed k] (j : T.toGrp ⟶ C) (hj : IsMaximalTorus j)
    (hcomp : j ≫ c = i) (q : RationalComponentQuotient C) : ∃ d, ComponentAction c i q d := by
  obtain ⟨x, rfl⟩ := rationalComponentProjection_surjective C q
  obtain ⟨y, e, he, hy⟩ := maximalTorusConjugacy_in_identity C (j ≫ (C.innerIso x).hom) j
    (hj.comp_iso _) hj
  have h₀ : rationalComponentProjection C y = 1 := by
    rw [← MonoidHom.mem_ker, ker_rationalComponentProjection, mem_rationalIdentitySubgroup_iff]
    apply _root_.ConnectedComponents.coe_eq_coe'.mpr
    exact hy ⟨basePoint k, rfl⟩
  let d : T ≅ T := {
    hom := Additive.ofMul e.hom
    inv := Additive.ofMul e.inv
    hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
    inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  change (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ C.X) at y
  have hn : IsNormalizingPoint j (y * x) d := by
    rw [IsNormalizingPoint, innerIso_mul_hom, ← Category.assoc]
    exact he
  refine ⟨d, y * x, by rw [map_mul, h₀, one_mul], ?_⟩
  rw [← hcomp]
  exact hn.comp c

section Point

variable (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hs : IsSplitTorus T.toGrp) (t : rationalPoints T.toGrp)
local notation "Z" => fullCentralizer hG (rationalPoints.map i t)

/-- The automorphism of a normalizing point fixes a section exactly when
 the point centralizes its ambient image. -/
theorem fixes_iff (hi : IsMaximalTorus i) {n : rationalPoints G} (hn : IsNormalizingPoint i n d) :
    t ≫ (CommGroupScheme.groupHom d.hom).hom.hom = t ↔
      n ∈ (G.pointCentralizer (rationalPoints.map i t)).carrier (𝟙_ _) := by
  have := hi.2.1.mono_overHom
  have h : (t ≫ (CommGroupScheme.groupHom d.hom).hom.hom) ≫ i.hom.hom =
      n * (t ≫ i.hom.hom) * n⁻¹ := by
    have he := congrArg (fun u : T.toGrp ⟶ G => t ≫ u.hom.hom) hn
    have hconst : G.constantPoint n (Over.mk (𝟙 (Spec (CommRingCat.of k)))) = n := by
      unfold constantPoint
      exact (congrArg (fun f => f ≫ n) (toUnit_unique _ (𝟙 _))).trans (Category.id_comp _)
    simp only [Grp.comp_hom_hom, ← Category.assoc] at he
    rw [comp_innerIso_hom, hconst] at he
    exact he.symm
  rw [← cancel_mono i.hom.hom, h, mul_inv_eq_iff_eq_mul, mem_pointCentralizer,
    toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp, rationalPoints.map_apply]

variable [CharZero k]

include hi in
theorem exists_component_iff :
    (∃ q, ComponentAction (Z).hom i q d) ↔
    (∃ n : rationalPoints G, IsNormalizingPoint i n d) ∧
      t ≫ (CommGroupScheme.groupHom d.hom).hom.hom = t := by
  constructor
  · rintro ⟨q, x, _, hx⟩
    refine ⟨⟨_, hx⟩, (fixes_iff t hi hx).mpr ?_⟩
    exact (Z).represents.2.le _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  · rintro ⟨⟨n, hn⟩, he⟩
    have hm := (fixes_iff t hi hn).mp he
    rw [← (Z).represents.2] at hm
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hm
    exact ⟨_, x, rfl, hn⟩

include hi hs in
theorem component_unique {u v : RationalComponentQuotient (Z).group}
    (hu : ComponentAction (Z).hom i u d) (hv : ComponentAction (Z).hom i v d) : u = v :=
  unique hG hi (Z).closed (neutralTorus i t hG hs) (neutralTorus_comp i t hG hs) hu hv

include hi hs in
theorem component_exists [IsAlgClosed k] (u : RationalComponentQuotient (Z).group) :
    ∃ d, ComponentAction (Z).hom i u d := by
  let j := neutralTorus i t hG hs ≫ identityComponentι (Z).group
  have he : j ≫ (Z).hom = i := (Category.assoc _ _ _).trans (neutralTorus_comp i t hG hs)
  exact exists_action j (IsMaximalTorus.of_comp (Z).closed (he.symm ▸ hi)) he u

end Point

end ComponentAction

end Langlands.Stabilization.Geometric.Descent.Parameter
