import Langlands.Endoscopy.CoTempered.CompactTests
import Langlands.Endoscopy.CoTempered.MixedSpecializationProof
import Langlands.Endoscopy.CoTempered.MixedPoles
import Langlands.Representation.Character.Basic
import Langlands.Representation.Hecke.FiniteSampling

/-! # Character limits in a compact picture of normalized induction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open Filter MeasureTheory HarmonicAnalysis
open scoped Classical _root_.Topology
universe g r t w

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {S : Type t} (Y : Series.{g,r,t} S K)
  {ι : Type w} {l : Filter ι} {p : ι → S} {o : S}

/-- Pointwise convergence on Levi elements. No topology on the inducing
representation or even on the parameter set is needed. -/
def TwistLimit (l : Filter ι) (p : ι → S) (o : S) : Prop :=
  ∀ m : Y.D.M, Tendsto (fun i => ((Y.χ (p i)).val m : ℂ)) l (𝓝 ((Y.χ o).val m : ℂ))

abbrev smooth (s : S) : SmoothRep.{0,g,max g r} ℂ G :=
  SmoothRep.of (Y.induced s).act (Induction.smoothInduced_smooth _ _)

private abbrev level (J : OpenSubgroup G) (s : S) :=
  fixedVectors (Y.induced s).act J.toSubgroup

private theorem chart_mem {J : OpenSubgroup G} (hJ : J ≤ K) (s t : S)
    (v : Y.level J s) : Y.chart s t v.val ∈ Y.level J t := by
  intro j
  let k : K := ⟨j.val, hJ j.property⟩
  have hv : (Y.induced s).act k.val v.val = v.val := v.property j
  change (Y.induced t).act k.val (Y.chart s t v.val) = Y.chart s t v.val
  rw [← Y.chart_act s t k, hv]

private def levelChart {J : OpenSubgroup G} (hJ : J ≤ K) (s t : S) :
    Y.level J s ≃ₗ[ℂ] Y.level J t where
  toFun v := ⟨_, Y.chart_mem hJ s t v⟩
  invFun v := ⟨_, Y.chart_mem hJ t s v⟩
  map_add' v w := Subtype.ext (map_add (Y.chart s t) v.val w.val)
  map_smul' a v := Subtype.ext (map_smul (Y.chart s t) a v.val)
  left_inv v := Subtype.ext ((Y.chart s t).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((Y.chart s t).apply_symm_apply v.val)

private theorem action_limit (h : Y.TwistLimit l p o) (v : (Y.induced o).Sec)
    (x : G) (k : K) (ω : Module.Dual ℂ Y.A) :
    let a := fun s => ω (Y.restrict s ((Y.induced s).act x (Y.chart o s v)) k)
    Tendsto (fun i => a (p i)) l (𝓝 (a o)) := by
  obtain ⟨q,j,hq⟩ := Y.iwasawa (k.val * x)
  let m := Y.D.split.projection q
  let δ : ℂ := Y.D.half.toMonoidHom q
  let c := ω (δ • Y.A.representation m (v.1.1 j.val))
  have he (s : S) : ω (Y.restrict s ((Y.induced s).act x (Y.chart o s v)) k) =
      ((Y.χ s).val m : ℂ) * c := by
    change ω ((Y.chart o s v).1.1 (k.val * x)) = _
    rw [hq]
    refine (congrArg ω ((Y.chart o s v).1.2 q j.val)).trans ?_
    change ω (δ • (((Y.χ s).val m : ℂ) • Y.A.representation m
      ((Y.chart o s v).1.1 j.val))) = _
    rw [Y.chart_eval, smul_comm, map_smul, smul_eq_mul]
  dsimp only
  simp_rw [he]
  exact (h m).mul tendsto_const_nhds

variable [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {J : OpenSubgroup G} {f : SchwartzBruhat G}

private def levelAction (o : S) (hJ : J ≤ K)
    (hf : f ∈ Hecke.TestFunction.biInvariant J.toSubgroup J.toSubgroup) (s : S) :
    Module.End ℂ (Y.level J o) :=
  (Y.levelChart hJ s o).conj
    ((Hecke.integratedActionToFixed μ (Y.induced s).act (Y.smooth s).isSmooth hf).comp
      (Y.level J s).subtype)

private theorem operator_trace (o : S) (hJ : J ≤ K)
    (hf : f ∈ Hecke.TestFunction.biInvariant J.toSubgroup J.toSubgroup) (s : S)
    (ha : IsAdmissible (Y.induced s).act) :
    LinearMap.trace ℂ _ (Y.levelAction μ o hJ hf s) =
      Character.distribution μ (Y.induced s).act ha f := by
  rw [levelAction, LinearMap.trace_conj']
  exact (Character.distribution_eq_fixedVectors μ _ ha J hf).symm

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem operator_limit (h : Y.TwistLimit l p o) (hJ : J ≤ K)
    (hf : f ∈ Hecke.TestFunction.biInvariant J.toSubgroup J.toSubgroup)
    (v : Y.level J o) (k : K) (ω : Module.Dual ℂ Y.A) :
    let a := fun s => ω (Y.restrict o (Y.levelAction μ o hJ hf s v).val k)
    Tendsto (fun i => a (p i)) l (𝓝 (a o)) := by
  let d := Hecke.fixedLevelActionSamples μ J f hf.2
  have he (s : S) : ω (Y.restrict o (Y.levelAction μ o hJ hf s v).val k) =
      ∑ i, d.coefficients i * ω (Y.restrict s
        ((Y.induced s).act (d.points i) (Y.chart o s v.val)) k) := by
    change ω (Y.restrict o (Y.chart s o (Hecke.integratedAction μ (Y.induced s).act
      (Y.smooth s).isSmooth f (Y.chart o s v.val))) k) = _
    rw [Y.restrict_chart, Hecke.fixedLevelActionSamples_action μ J f hf.2 _ _ _
      (Y.chart_mem hJ o s v), map_sum, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, Pi.smul_apply, map_smul, smul_eq_mul]
  dsimp only
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
    (Y.action_limit h v.val (d.points i) k ω)

/-- In finite dimension the linear functionals with convergent values form
a subspace. It suffices to show that they separate points. -/
private theorem tendsto_of_separating {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a : ι → V) (b : V)
    (sep : ∀ x : V, (∀ φ : Module.Dual ℂ V, Tendsto (fun i => φ (a i)) l (𝓝 (φ b)) →
      φ x = 0) → x = 0) (φ : Module.Dual ℂ V) : Tendsto (fun i => φ (a i)) l (𝓝 (φ b)) := by
  let M : Submodule ℂ (Module.Dual ℂ V) :=
    { carrier := {ψ | Tendsto (fun i => ψ (a i)) l (𝓝 (ψ b))}
      zero_mem' := tendsto_const_nhds
      add_mem' := fun {_ _} h h' => h.add h'
      smul_mem' := fun _ _ h => tendsto_const_nhds.mul h }
  have hco : M.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    exact fun x hx => sep x ((Submodule.mem_dualCoannihilator x).mp hx)
  have htop : M = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := M), hco,
      Submodule.dualAnnihilator_bot]
  exact show φ ∈ M from htop ▸ Submodule.mem_top

private theorem tendsto_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a : ι → Module.End ℂ V) (b : Module.End ℂ V)
    (sep : ∀ v x : V, (∀ φ : Module.Dual ℂ V, Tendsto (fun i => φ (a i v)) l (𝓝 (φ (b v))) →
      φ x = 0) → x = 0) :
    Tendsto (fun i => LinearMap.trace ℂ V (a i)) l (𝓝 (LinearMap.trace ℂ V b)) := by
  let e := Module.finBasis ℂ V
  simp_rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  exact tendsto_finsetSum _ fun i _ => tendsto_of_separating (fun j => a j (e i)) (b (e i))
    (sep (e i)) (e.coord i)

/-- It suffices to assume admissibility at the limiting parameter. -/
theorem characterLimit (h : Y.TwistLimit l p o) (ha : IsAdmissible (Y.induced o).act) :
    ∀ f : SchwartzBruhat G, Tendsto (fun i => Character.distribution μ (Y.induced (p i)).act
      (Y.admissible o (p i) ha) f) l (𝓝 (Character.distribution μ (Y.induced o).act ha f)) := by
  intro f
  obtain ⟨J,hJ,_,hs⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} K
  have hf := hs f (Finset.mem_singleton_self _)
  let T := Y.levelAction μ o hJ hf
  have he (s : S) : Character.distribution μ (Y.smooth s).representation
      (Y.admissible o s ha) f = LinearMap.trace ℂ _ (T s) :=
    (Y.operator_trace μ o hJ hf s (Y.admissible o s ha)).symm
  change Tendsto (fun i => Character.distribution μ (Y.smooth (p i)).representation
    (Y.admissible o (p i) ha) f) l (𝓝 (Character.distribution μ (Y.smooth o).representation
      (Y.admissible o o ha) f))
  simp_rw [he]
  let E := Y.level J o
  let _ : Module.Finite ℂ E := ha.2 J
  refine tendsto_trace (fun i => T (p i)) (T o) ?_
  intro v x hx
  apply Subtype.ext
  apply Y.restrict_injective o
  rw [Submodule.coe_zero, map_zero]
  funext k
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ω
  let φ := ω.comp ((LinearMap.proj k).comp ((Y.restrict o).comp E.subtype))
  exact hx φ (Y.operator_limit μ h hJ hf v k ω)

omit [LocallyCompactSpace G] [T2Space G] [NonarchimedeanGroup G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] in
/-- The rational presentations in the mixed exponent space include this
analyticity condition on the source twists of each arrow. -/
theorem EntireTwists.twistLimit {b : ℕ+} {k : ℕ}
    {A : Series.{g,r,0} (Mixed.Parameters b k) K}
    {q : ι → Mixed.Parameters b k} {z : Mixed.Parameters b k}
    (h : A.EntireTwists) (hq : Tendsto q l (𝓝 z)) : A.TwistLimit l q z :=
  fun m => (h m z (Set.mem_univ _)).continuousAt.tendsto.comp hq

end Langlands.Endoscopy.CoTempered.MainDiagram.Series
