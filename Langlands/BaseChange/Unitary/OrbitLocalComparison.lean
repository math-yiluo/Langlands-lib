import Langlands.BaseChange.Unitary.OrbitPointAssembly
import Langlands.BaseChange.Unitary.IntegralBlockComparison
import Langlands.BaseChange.Unitary.IntegralBlockOrbitTopology
import Langlands.BaseChange.Unitary.SimilitudeLevelCenter

/-! # Topology and integral points in assembled orbit coordinates -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open scoped TensorProduct CategoryTheory.MonObj ValuativeRel
universe t r u v

namespace Langlands.BaseChange.Unitary.OrbitCoordinates

open IntegralBlockProduct GroupScheme

variable {k : Type t} [Field k] [TopologicalSpace k] [ValuativeRel k]
  {n : ℕ} {I : Type t}
  {D : I → IntegralBlockOrbit ↥𝒪[k] n} {S : Type r} [CommRing S] [TopologicalSpace S]
  {C : SimilitudeModel.{u,v} S n} (X : OrbitCoordinates D k C)

set_option quotPrecheck false in
local notation "V" => Over.mk (Spec.algebraMap ↥𝒪[k] k)

/-- The coefficient topologies, integral entries and detection of scalar units. -/
structure LocalComparison where
  topology : ∀ i, TopologicalSpace ((D i).scalarRing k)
  topRing : ∀ i, let _ := topology i
                 IsTopologicalRing ((D i).scalarRing k)
  tmul : ∀ i, let _ := topology i
              ∀ r : (D i).R, Continuous (fun z : k => r ⊗ₜ[𝒪[k]] z)
  cont : ∀ i w, let _ := topology i
                let _ := moduleTopology ((D i).scalarRing k) ((D i).entryRing k w)
                Continuous (X.entry i w)
  integral : ∀ i w (z : (D i).entryRing k w),
    (∃ t : (D i).E w, (1 : (D i).scalarRing k) ⊗ₜ[(D i).R] t = z) ↔
      X.entry i w z ∈ (C.unitary.localData (X.index ⟨i,w⟩)).Integers
  unit : ∀ i (z : ((D i).scalarRing k)ˣ),
    (∀ w, X.entry i w (z.val ⊗ₜ[(D i).R] (1 : (D i).E w)) ∈
      (C.unitary.localData (X.index ⟨i,w⟩)).Integers) →
    (∀ w, X.entry i w ((z⁻¹).val ⊗ₜ[(D i).R] (1 : (D i).E w)) ∈
      (C.unitary.localData (X.index ⟨i,w⟩)).Integers) →
    ∃ r : (D i).Rˣ, algebraMap (D i).R ((D i).scalarRing k) r.val = z.val

namespace LocalComparison
attribute [local instance] IntegralBlockProduct.pointTopology

variable {X} [Finite I] [NeZero n] [IsTopologicalRing S] [T2Space S]
  (L : X.LocalComparison)

include L in
theorem continuous_hom : Continuous X.hom := by
  let _ := (ambient D).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of ↥𝒪[k]) k)

  have hv : Continuous (fun x : V ⟶ (ambient D).X => (C.matrixUnit (X.hom x)).val) := by
    refine continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => ?_
    obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
    let _ := L.topology i
    let _ : TopologicalSpace (V ⟶ (D i).ambient.X) := (D i).ambient.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of ↥𝒪[k]) k)
    let _ := L.topRing i
    let _ := moduleTopology ((D i).scalarRing k) ((D i).entryRing k w)
    have hp := (ambient D).continuous_affinePointsTarget
      (CommAlgCat.of (CommRingCat.of ↥𝒪[k]) k) (ambientπ D i)
    exact ((L.cont i w).comp (((D i).continuous_entry k (L.tmul i) w a b).comp hp)).congr
      (fun x => (X.hom_entry x i w a b).symm)
  apply C.isClosedEmbedding_matrixUnit.isEmbedding.continuous_iff.mpr
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  have hi := hv.comp ((ambient D).affinePointsContinuousInv
    (CommAlgCat.of (CommRingCat.of ↥𝒪[k]) k)).continuous_inv
  simpa only [Function.comp_def, map_inv] using! hi


include L in
omit [NeZero n] [IsTopologicalRing S] [T2Space S] in
theorem order_iff (x : V ⟶ (ambient D).X) : (C.matrixUnit (X.hom x)).val ∈ C.unitary.order ↔
    ∀ i w a b, ∃ t : (D i).E w, (1 : (D i).scalarRing k) ⊗ₜ[(D i).R] t =
      (coordinates D x i).val.1.val.val w a b := by
  constructor
  · intro hx i w a b
    apply (L.integral i w _).mpr
    have he := hx (X.index ⟨i,w⟩) a b
    rw [X.hom_entry] at he
    exact he
  · intro hx j a b
    obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
    rw [X.hom_entry]
    exact (L.integral i w _).mp (hx i w a b)

omit [TopologicalSpace k] in
theorem scalar_mem (x : V ⟶ (ambient D).X) (hx : X.hom x ∈ C.K.subgroup) (i : I) (w : (D i).W) :
    X.entry i w ((factors D k x i).val.2.val ⊗ₜ[(D i).R] (1 : (D i).E w)) ∈
      (C.unitary.localData (X.index ⟨i,w⟩)).Integers := by
  have h : C.scalar (C.multiplier (X.hom x)).val (X.index ⟨i,w⟩) ∈
      (C.unitary.localData (X.index ⟨i,w⟩)).Integers := (Valuation.mem_integer_iff _ _).mpr
    (C.valuation_scalar_multiplier_le_one (g := X.hom x) hx.1 (X.index ⟨i,w⟩))
  rw [X.hom_scalar, ← X.scalar_entry] at h
  exact h

include L in
theorem hom_level (x : V ⟶ (ambient D).X) : X.hom x ∈ C.K.subgroup ↔ ∀ i,
    (∀ w a b, ∃ t : (D i).E w, (1 : (D i).scalarRing k) ⊗ₜ[(D i).R] t =
      (coordinates D x i).val.1.val.val w a b) ∧
    ∃ r : (D i).Rˣ, algebraMap (D i).R ((D i).scalarRing k) r.val = (coordinates D x i).val.2.val := by
  constructor
  · intro hx i
    refine ⟨(L.order_iff x).mp hx.1 i, L.unit i (factors D k x i).val.2 (scalar_mem x hx i) ?_⟩
    have hi : X.hom x⁻¹ ∈ C.K.subgroup := by rw [map_inv]; exact C.K.subgroup.inv_mem hx
    intro w
    have h := scalar_mem x⁻¹ hi i w
    rw [map_inv] at h
    exact h
  · intro hx
    have hi := IsFractionRing.injective ↥𝒪[k] k
    have he : ExtendsToSection (G := ambient D) x := (extends_iff D x).mpr fun i =>
      ((D i).extends_entries k hi _).mpr (hx i)
    have he' : ExtendsToSection (G := ambient D) x⁻¹ := by
      rw [extendsToSection_iff ↥𝒪[k] k] at he ⊢
      obtain ⟨y,hy⟩ := he
      exact ⟨y⁻¹, by rw [map_inv,hy]⟩
    have hm := (L.order_iff x⁻¹).mpr (fun i =>
      (((D i).extends_entries k hi _).mp ((extends_iff D _).mp he' i)).1)
    rw [map_inv, map_inv] at hm
    exact ⟨(L.order_iff x).mpr (fun i => (hx i).1),hm⟩

variable {G : Type t} [Group G] [TopologicalSpace G] (B : PrincipalSeries.BorelData G)
  (j : G →* C.G) (hj : IsEmbedding j) (hr : X.hom.range = j.range)

/-- Identify the product with the given embedded group by their common image. -/
def equivalence : (V ⟶ (ambient D).X) ≃* G :=
  ((MonoidHom.ofInjective X.hom_injective).trans (MulEquiv.subgroupCongr hr)).trans
    (MonoidHom.ofInjective hj.injective).symm

omit [NeZero n] [IsTopologicalRing S] [T2Space S] [TopologicalSpace k] in
theorem equivalence_apply (x : V ⟶ (ambient D).X) :
    j (equivalence j hj hr x) = X.hom x :=
  MonoidHom.apply_ofInjective_symm hj.injective
    (MulEquiv.subgroupCongr hr (MonoidHom.ofInjective X.hom_injective x))

set_option maxHeartbeats 3600000 in
/-- The comparison for any embedded group whose level and Borel data are the intersections
with those of the given similitude group. -/
def comparison (L : X.LocalComparison)
    (hl : ∀ g, g ∈ B.level.subgroup ↔ j g ∈ C.K.subgroup)
    (ht : ∀ g, g ∈ B.borel.M ↔ j g ∈ C.T)
    (hb : ∀ g, g ∈ B.borel.P ↔ j g ∈ C.B)
    (hu : ∀ g, g ∈ B.borel.U ↔ j g ∈ C.N) : Comparison D B where
  equiv := equivalence j hj hr
  continuous := hj.continuous_iff.mpr (L.continuous_hom.congr fun x =>
    (equivalence_apply j hj hr x).symm)
  level x := by rw [hl,equivalence_apply]; exact L.hom_level x
  torus x := by rw [ht,equivalence_apply]; exact X.hom_torus x
  borel x := by rw [hb,equivalence_apply]; exact X.hom_borel x
  radical x := by rw [hu,equivalence_apply]; exact X.hom_radical x

end LocalComparison
end Langlands.BaseChange.Unitary.OrbitCoordinates
