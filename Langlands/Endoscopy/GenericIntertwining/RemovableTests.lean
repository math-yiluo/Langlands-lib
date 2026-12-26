import Langlands.Endoscopy.GenericIntertwining.CompactTesting
import Mathlib.Analysis.Meromorphic.Order

/-! # Removing singularities on finite spans of smooth vectors -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.CompactTesting

universe u v

variable {U : Type u} [AddCommGroup U] [Module ℂ U]
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A vector has a finite expansion with coefficients analytic at zero.
There is no topology on its ambient space. -/
def Regular (f : ℂ → V) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (v : Fin n → V),
    (∀ i, AnalyticAt ℂ (a i) 0) ∧ ∀ᶠ z in 𝓝 (0 : ℂ), f z = ∑ i, a i z • v i

/-- On a fixed finite span one only needs meromorphic, frequently bounded
scalar tests separating the points of that span. -/
def Separates (W : Submodule ℂ V) (f : ℂ → V) : Prop :=
  ∀ x ∈ W, x ≠ 0 → ∃ l : Module.Dual ℂ V, l x ≠ 0 ∧
    MeromorphicAt (fun z => l (f z)) 0 ∧
    ∃ C : ℝ, ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖l (f z)‖ ≤ C

theorem removable_scalar {f : ℂ → ℂ} (hm : MeromorphicAt f 0)
    (hb : ∃ C : ℝ, ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ C) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ f =ᶠ[𝓝[≠] (0 : ℂ)] a := by
  apply hm.meromorphicOrderAt_nonneg_iff.mp
  by_contra! h
  obtain ⟨C, hC⟩ := hb
  have ht := tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_cobounded_of_meromorphicOrderAt_neg h)
  exact hC ((ht.eventually (eventually_gt_atTop C)).mono fun _ hz => not_le.mpr hz)

theorem Regular.test {f : ℂ → V} (hf : Regular f) (l : Module.Dual ℂ V) :
    AnalyticAt ℂ (fun z => l (f z)) 0 := by
  obtain ⟨n, a, v, ha, he⟩ := hf
  apply AnalyticAt.congr (f := fun z => ∑ i, a i z * l (v i))
  · exact Finset.analyticAt_fun_sum _ fun i _ => (ha i).mul analyticAt_const
  filter_upwards [he] with z hz
  simp only [hz, map_sum, map_smul, smul_eq_mul]

/-- Specialization commutes with applying a varying linear map to a varying
vector when both have regular expansions on constant inputs. -/
theorem Regular.test_apply {f : ℂ → U} (hf : Regular f)
    (A : ℂ → U →ₗ[ℂ] V) (hA : ∀ x, Regular (fun z => A z x)) (l : Module.Dual ℂ V) :
    AnalyticAt ℂ (fun z => l (A z (f z))) 0 := by
  obtain ⟨n, a, v, ha, he⟩ := hf
  apply AnalyticAt.congr (f := fun z => ∑ i, a i z * l (A z (v i)))
  · exact Finset.analyticAt_fun_sum _ fun i _ => (ha i).mul ((hA (v i)).test l)
  filter_upwards [he] with z hz
  simp only [hz, map_sum, map_smul, smul_eq_mul]

variable {W : Submodule ℂ V} [FiniteDimensional ℂ W] {f : ℂ → V}

theorem Separates.extend (hs : Separates W f) (hw : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ W) :
    ∃ b : ℂ → V, Regular b ∧ ∀ z, z ≠ 0 → b z = f z := by
  classical
  let g z := W.subtype.leftInverse (f z)
  have hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (g z).val = f z := by
    filter_upwards [hw] with z hz
    exact congrArg W.subtype (LinearMap.leftInverse_apply_of_inj W.ker_subtype (⟨f z, hz⟩ : W))
  let T : Submodule ℂ (Module.Dual ℂ W) :=
    { carrier := {p | ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
          (fun z => p (g z)) =ᶠ[𝓝[≠] (0 : ℂ)] a}
      zero_mem' := ⟨fun _ => 0, analyticAt_const, EventuallyEq.rfl⟩
      add_mem' := by
        rintro p q ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
        exact ⟨_, ha.add hb, ea.add eb⟩
      smul_mem' := by
        rintro c p ⟨a, ha, ea⟩
        exact ⟨_, (analyticAt_const (v := c)).mul ha, ea.mono fun z hz => congrArg (c * ·) hz⟩ }
  have ht : T.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw'
    change w = 0
    apply Subtype.ext
    by_contra h
    obtain ⟨p, hp, hm, hb⟩ := hs _ w.property h
    obtain ⟨a, ha, ea⟩ := removable_scalar hm hb
    exact hp ((Submodule.mem_dualCoannihilator w).mp hw' (p.comp W.subtype)
      ⟨a, ha, (hg.and ea).mono fun z hz => (congrArg p hz.1).trans hz.2⟩)
  have htop : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), ht,
      Submodule.dualAnnihilator_bot]
  let B := Module.finBasis ℂ W
  have hcoord (i : Fin (Module.finrank ℂ W)) :
      ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ (fun z => B.coord i (g z)) =ᶠ[𝓝[≠] (0 : ℂ)] a := by
    show B.coord i ∈ T
    rw [htop]
    exact Submodule.mem_top
  choose a ha ea using hcoord
  let b (z : ℂ) := ∑ i, a i z • (B i).val
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), b z = f z := by
    filter_upwards [hg, eventually_all.mpr ea] with z hz h
    have e := congrArg W.subtype (B.sum_repr (g z))
    simp only [Submodule.subtype_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower] at e
    unfold b
    simp_rw [← h, Module.Basis.coord_apply]
    exact e.trans hz
  refine ⟨fun z => if z = 0 then b z else f z,
    ⟨_, a, fun i => (B i).val, ha, ?_⟩, fun z hz => ite_eq_right hz⟩
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  split
  · rfl
  · exact (hz ‹z ≠ 0›).symm

/-- A punctured equality of weakly continuous families holds at the origin. -/
theorem eq_zero_of_tests {a b : ℂ → V}
    (ha : ∀ l : Module.Dual ℂ V, AnalyticAt ℂ (fun z => l (a z)) 0)
    (hb : ∀ l : Module.Dual ℂ V, AnalyticAt ℂ (fun z => l (b z)) 0)
    (he : ∀ z, z ≠ 0 → a z = b z) : a 0 = b 0 := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  apply tendsto_nhds_unique ((ha l).continuousAt.continuousWithinAt (s := {0}ᶜ))
  apply (hb l).continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact congrArg l (he z hz).symm

/-- Removable singularities on individual inputs give one family of linear
maps agreeing on the entire punctured line, even for infinite-dimensional
modules. The span and the separating tests may depend on the input. -/
theorem extend_linear (A : ℂ → U →ₗ[ℂ] V)
    (h : ∀ x, ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), A z x ∈ W) ∧ Separates W (fun z => A z x)) :
    ∃ B : ℂ → U →ₗ[ℂ] V, (∀ x, Regular (fun z => B z x)) ∧
      ∀ z, z ≠ 0 → B z = A z := by
  have hv (x : U) : ∃ b : ℂ → V, Regular b ∧ ∀ z, z ≠ 0 → b z = A z x := by
    obtain ⟨W, hW, hw, hs⟩ := h x
    exact hs.extend hw
  choose b hb he using hv
  have hadd (x y : U) (z : ℂ) (hz : z ≠ 0) : b (x + y) z = b x z + b y z := by
    rw [he _ z hz, he _ z hz, he _ z hz, map_add]
  have hsmul (c : ℂ) (x : U) (z : ℂ) (hz : z ≠ 0) : b (c • x) z = c • b x z := by
    rw [he _ z hz, he _ z hz, map_smul]
  refine ⟨fun z => { toFun := fun x => b x z, map_add' := ?_, map_smul' := ?_ }, hb, ?_⟩
  · intro x y
    by_cases hz : z = 0
    · subst z
      apply eq_zero_of_tests ((hb _).test) _ (hadd x y)
      intro l
      simp only [map_add]
      exact ((hb x).test l).add ((hb y).test l)
    · exact hadd x y z hz
  · intro c x
    by_cases hz : z = 0
    · subst z
      apply eq_zero_of_tests ((hb _).test) _ (hsmul c x)
      intro l
      simp only [map_smul, smul_eq_mul]
      exact (analyticAt_const (v := c)).mul ((hb x).test l)
    · exact hsmul c x z hz
  · intro z hz
    exact LinearMap.ext fun x => he x z hz

/-- A regular extension retains equivariance for actions depending regularly
on the parameter. Apply separately to each group element. -/
theorem intertwines_zero (A : ℂ → U →ₗ[ℂ] V) (P : ℂ → U →ₗ[ℂ] U) (Q : ℂ → V →ₗ[ℂ] V)
    (hA : ∀ x, Regular (fun z => A z x)) (hP : ∀ x, Regular (fun z => P z x))
    (hQ : ∀ x, Regular (fun z => Q z x))
    (he : ∀ z, z ≠ 0 → ∀ x, A z (P z x) = Q z (A z x)) (x : U) :
    A 0 (P 0 x) = Q 0 (A 0 x) :=
  eq_zero_of_tests ((hP x).test_apply A hA) ((hA x).test_apply Q hQ) (fun z hz => he z hz x)

end Langlands.Endoscopy.GenericIntertwining.CompactTesting
