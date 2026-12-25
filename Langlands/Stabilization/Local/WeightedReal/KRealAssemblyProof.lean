import Langlands.Stabilization.Local.WeightedReal.KRealAssembly
import Mathlib.LinearAlgebra.DFinsupp

/-! # Separating the semisimple supports in a finite relation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

private theorem separate_component {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
    (c : KOrbital.Component α) {S T : Set c.orbital.X}
    (hS : IsClosed S) (hT : IsClosed T) (hd : Disjoint S T) (f : c.orbital.tests.Test) :
    ∃ g : c.orbital.tests.Test, g ∈ c.orbital.away S ∧ f - g ∈ c.orbital.away T := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ : ChartedSpace c.V (rationalPoints G) := c.charts
  let _ : LieGroup 𝓘(ℝ, c.V) ∞ (rationalPoints G) := c.lie
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space ℝ G
  let _ : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace ℝ G
  let _ : FiniteDimensional ℝ c.V :=
    FiniteDimensional.of_locallyCompact_manifold (rationalPoints G) 𝓘(ℝ, c.V)
  change IsClosed (X := rationalPoints G) S at hS
  change IsClosed (X := rationalPoints G) T at hT
  obtain ⟨b, hb, hb', -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, c.V) (M := rationalPoints G) (n := ⊤) hS hT hd
  let a := fun x : rationalPoints G => (b x : ℂ)
  have ha : ContMDiff 𝓘(ℝ, c.V) 𝓘(ℝ, ℂ) ∞ a :=
    Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff
  let g : c.orbital.tests.Test := ⟨fun y => a y * c.orbital.value f y,
    ArchTest.source_multipliers (I := 𝓘(ℝ, c.V)) (G := rationalPoints G) a ha f⟩
  refine ⟨g, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro x hx hs
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [hb.filter_mono (nhds_le_nhdsSet hs)] with y hy
    change (b y : ℂ) * c.orbital.value f y = 0
    rw [hy, Complex.ofReal_zero, zero_mul]
  · intro x hx ht
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [hb'.filter_mono (nhds_le_nhdsSet ht)] with y hy
    rw [map_sub, Pi.sub_apply]
    change c.orbital.value f y - (b y : ℂ) * c.orbital.value f y = 0
    rw [hy, Complex.ofReal_one, one_mul, sub_self]

variable {J : Type} {K : MW.KSpace} (C : KOrbital.Data K) (O : J → Set K.points)

private theorem family_indep (h : kClosedFibres C O) :
    iSupIndep (fun i => geomOver C (O i)) := by
  classical
  apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr
  intro s v hv hv0 i hi
  apply (dual C).injective
  rw [map_zero]
  funext j
  let c := C j
  let S : J → Set c.orbital.X := fun k => overSemisimple (K.θ j) (part (O k) j)
  have hS : (∀ k, IsClosed (S k)) ∧ Pairwise (fun k l => Disjoint (S k) (S l)) := h j
  let T := ⋃ k ∈ s.erase i, S k
  have hT : IsClosed T := (s.erase i).finite_toSet.isClosed_biUnion fun k _ => hS.1 k
  have hd : Disjoint T (S i) := by
    apply Set.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (hS.2 (Finset.mem_erase.mp hk).1) hxk hxi
  let w := fun k => dual C (v k) j
  have hs (k : J) (hk : k ∈ s) : w k ∈ c.orbital.supported (S k) :=
    ((mem_over C (O k) (v k)).mp (hv k hk) j).2
  have hw : ∑ k ∈ s, w k = 0 := by
    have e := congrArg (dual C) hv0
    rw [map_sum, map_zero] at e
    simpa only [w, Finset.sum_apply, Pi.zero_apply] using congrFun e j
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨f, rfl⟩ := c.orbital.proj_surjective q
  obtain ⟨g, hg, hfg⟩ := separate_component c hT (hS.1 i) hd f
  have hg0 : w i (c.orbital.proj g) = 0 := by
    have e := congrArg (fun d => d (c.orbital.proj g)) hw
    rw [sum_apply, Finset.sum_eq_single_of_mem i hi] at e
    · exact e
    intro k hk hki
    apply hs k hk g
    exact Disjoint.mono_right (Set.subset_biUnion_of_mem (Finset.mem_erase.mpr ⟨hki, hk⟩)) hg
  have e := hs i hi (f - g) hfg
  rw [map_sub, map_sub, hg0, sub_zero] at e
  exact e

private theorem coord_include (i : J) (d : geomOver C (O i) ⊗[ℂ] DualMes C) :
    (distCoord C ↥(kGeomFamily C O) (kGeomInclude C O i d)).val =
      (distCoord C ↥(geomOver C (O i)) d).val := by
  induction d using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

private theorem family_restriction (h : iSupIndep (fun i => geomOver C (O i))) :
    Function.Bijective (fun F : Module.Dual ℂ (kGeomFamily C O ⊗[ℂ] DualMes C) =>
      fun i => F.comp (kGeomInclude C O i)) := by
  classical
  let D := fun i => geomOver C (O i)
  let A := DFinsupp.lsum ℕ fun i => (D i).subtype
  have hr : LinearMap.range A = kGeomFamily C O := (Submodule.iSup_eq_range_dfinsupp_lsum D).symm
  let e₀ := (LinearEquiv.ofInjective A h.dfinsupp_lsum_injective).trans (LinearEquiv.ofEq _ _ hr)
  let e := e₀.trans (distCoord C ↥(kGeomFamily C O)).symm
  let b := fun i => distCoord C ↥(D i)
  have he (i : J) (x : D i) :
      e (DFinsupp.single i x) = kGeomInclude C O i ((b i).symm x) := by
    apply (distCoord C ↥(kGeomFamily C O)).injective
    apply Subtype.ext
    rw [coord_include]
    change (distCoord C ↥(kGeomFamily C O)
      ((distCoord C _).symm (e₀ (DFinsupp.single i x)))).val =
      (b i ((b i).symm x)).val
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change A (DFinsupp.single i x) = x.val
    exact DFinsupp.lsum_single ℕ (fun j => (D j).subtype) i x
  constructor
  · intro F G hFG
    have hv : F.comp e.toLinearMap = G.comp e.toLinearMap := by
      apply DFinsupp.lhom_ext
      intro i x
      change F (e (DFinsupp.single i x)) = G (e (DFinsupp.single i x))
      rw [he]
      exact LinearMap.congr_fun (congrFun hFG i) ((b i).symm x)
    apply LinearMap.ext
    intro d
    obtain ⟨w, rfl⟩ := e.surjective d
    exact LinearMap.congr_fun hv w
  · intro L
    let P := DFinsupp.lsum ℕ fun i => (L i).comp (b i).symm.toLinearMap
    refine ⟨P.comp e.symm.toLinearMap, ?_⟩
    funext i
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (b i).symm.surjective x
    change P (e.symm (kGeomInclude C O i ((b i).symm y))) = L i ((b i).symm y)
    rw [← he, LinearEquiv.symm_apply_apply]
    exact DFinsupp.lsum_single ℕ (fun j => (L j).comp (b j).symm.toLinearMap) i y

/-- Classwise extension on the geometric sum with its dual Haar line. -/
theorem kRealAssembly : KRealAssemblyStatement := by
  intro J K C O h
  have hD := family_indep C O h
  exact ⟨hD, iSup_le (fun _ => inf_le_left), family_restriction C O hD⟩

end Langlands.Stabilization.Local.WeightedReal
