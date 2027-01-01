import Langlands.Endoscopy.Weighted.RelativeFunction
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.RingEquivTransport
import Mathlib.Data.Nat.Factorization.Basic

/-! # Powers of elements unipotent in the adjoint action -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.CharZeroLocalField Langlands.LocalGalois
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

/-- The loss in divisibility of `choose (p ^ n) (i+1)` is bounded independently of `n`. -/
private theorem pow_dvd_choose_succ {p : ℕ} (hp : p.Prime) (n i : ℕ) :
    p ^ (n - (i+1).factorization p) ∣ (p ^ n).choose (i+1) := by
  by_cases hz : (p ^ n).choose (i+1) = 0
  · rw [hz]
    exact dvd_zero _
  have hd : p ^ n ∣ (p ^ n).choose (i+1) * (i+1) := by
    have he : p ^ n - 1 + 1 = p ^ n := Nat.sub_add_cancel (pow_pos hp.pos n)
    have h := Nat.add_one_mul_choose_eq (p ^ n - 1) i
    rw [he] at h
    exact ⟨_, h.symm⟩
  have h := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hz (Nat.succ_ne_zero i))).1 hd
  rw [Nat.factorization_mul hz (Nat.succ_ne_zero i), Finsupp.add_apply] at h
  exact (hp.pow_dvd_iff_le_factorization hz).2 (Nat.sub_le_iff_le_add.mpr h)

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private theorem tendsto_choose_succ (i : ℕ) :
    Tendsto (fun n : ℕ => (((residueChar F ^ n).choose (i+1) : ℕ) : F)) atTop (𝓝 0) := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  have h := (LocalField.valuation_lt_one_iff_tendsto_pow _).mp (valuation_residueChar_lt_one F)
  have ht := h.comp (tendsto_sub_atTop_nat ((i+1).factorization (residueChar F)))
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  obtain ⟨b, hb⟩ := pow_dvd_choose_succ (residueChar_prime F) n i
  dsimp only [Function.comp_apply]
  rw [hb, Nat.cast_mul, Nat.cast_pow, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F b)

variable {F}

/-- Evaluate the binomial expansion against a linear functional. Only finitely many
terms occur uniformly in the power because the difference from the identity is nilpotent. -/
private theorem tendsto_unipotent_entry {V : Type u} [AddCommGroup V] [Module F V]
    {A : Module.End F V} (hA : IsNilpotent (A - 1)) (l : Module.End F V →ₗ[F] F) :
    Tendsto (fun n : ℕ => l (A ^ (residueChar F ^ n))) atTop (𝓝 (l 1)) := by
  let N := A - 1
  obtain ⟨m, hm⟩ := hA
  let t := fun (r i : ℕ) => (r.choose (i+1) : F) * l (N ^ (i+1))
  have ht (i : ℕ) : Tendsto (fun n : ℕ => t (residueChar F ^ n) i) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_choose_succ F i).mul_const (l (N ^ (i+1)))
  have hs : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range m, t (residueChar F ^ n) i) + l 1)
      atTop (𝓝 (l 1)) := by
    simpa using (tendsto_finsetSum (Finset.range m) (fun i _ => ht i)).add_const (l 1)
  have he (r : ℕ) : l (A ^ r) = (∑ i ∈ Finset.range r, t r i) + l 1 := by
    have heA : A = N + 1 := (sub_add_cancel A 1).symm
    rw [heA, (Commute.one_right N).add_pow, Finset.sum_range_succ', map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [t]
      rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    · simp
  apply hs.congr'
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (residueChar_prime F).one_lt).eventually
    (eventually_ge_atTop m)] with n hn
  rw [he]
  congr 1
  refine Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_
  have hmi := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
  have hz : N ^ (i+1) = 0 := pow_eq_zero_of_le (Nat.le_succ_of_le hmi) hm
  simp only [t, hz, map_zero, mul_zero]

open Langlands.Endoscopy.SimultaneousTransfer

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

private local instance affineTarget : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
private local instance pointTopology : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X

local notation "Ad" => (fun g : rationalPoints G =>
  adjoint G F (AffineWeil.sectionsCoeffEquiv F G g))

private theorem continuous_ad_entry (x : Additive (lieKernel G F))
    (l : Additive (lieKernel G F) →ₗ[F] F) : Continuous fun g => l (Ad g x) := by
  convert RelativeBlock.continuous_adjoint_entry (Iso.refl G) x l using 1
  funext g
  rw [adjointDifferential, adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp,
    Lie.targetMapLinear_innerIso, Geometry.Building.constantPoint_eq_sectionsCoeffEquiv]

/-- In a compact subgroup an adjoint-unipotent element has some residue-characteristic
power in every open set containing the kernel of the adjoint representation. -/
theorem exists_residueChar_pow_mem_of_adjoint_unipotent
    (K : Subgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (U : Set (rationalPoints G)) (hU : IsOpen U) (hker : ∀ a, Ad a = 1 → a ∈ U)
    {g : rationalPoints G} (hg : g ∈ K) (hn : IsNilpotent (Ad g - 1)) :
    ∃ n : ℕ, g ^ (residueChar F ^ n) ∈ U := by
  let : NontriviallyNormedField F := localNormedField F
  let f := fun n : ℕ => g ^ (residueChar F ^ n)
  obtain ⟨a, -, ha⟩ := hK.exists_mapClusterPt (u := f) (f := atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall fun n => K.pow_mem hg _)))
  have ha1 : Ad a = 1 := by
    refine LinearMap.ext fun x => sub_eq_zero.mp ?_
    apply (Module.forall_dual_apply_eq_zero_iff F _).mp
    intro l
    rw [map_sub, sub_eq_zero]
    let e := fun y : rationalPoints G => l (Ad y x)
    have ht : Tendsto (e ∘ f) atTop (𝓝 (l ((1 : Module.End F (Additive (lieKernel G F))) x))) := by
      simpa only [e, f, Function.comp_def, map_pow, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply] using tendsto_unipotent_entry hn (l.comp (LinearMap.applyₗ x))
    have hc : MapClusterPt (e a) atTop (e ∘ f) :=
      ha.continuousAt_comp (continuous_ad_entry x l).continuousAt
    let : NeBot (𝓝 (e a) ⊓ map (e ∘ f) atTop) := hc
    exact tendsto_nhds_unique (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left (inf_le_right.trans ht))
  exact (ha.frequently (p := fun y => y ∈ U) (hU.mem_nhds (hker a ha1))).exists

end Langlands.Endoscopy.Weighted.Facet
