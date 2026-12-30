import Langlands.Endoscopy.Generic.TensorCharts
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Pairing group classes through the product of the Lie charts -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory MulAction Filter
open ActionOrbital

universe g h k n
namespace TensorCharts

private theorem localTensors {Y : Type*} {Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] {G : Type g} {H : Type h} [TopologicalSpace G] [TopologicalSpace H]
    [T2Space G] [T2Space H] (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H)
    {V : Set Y} {W : Set Z} (φ : SchwartzBruhat (Y × Z)) (b : SchwartzBruhat (G × H))
    (h : Function.support φ ⊆ V ×ˢ W) (hc : InChart (e.prod e') φ b) :
    ∃ (n : ℕ) (f : Fin n → SchwartzBruhat Y) (g : Fin n → SchwartzBruhat Z)
      (u : Fin n → SchwartzBruhat G) (v : Fin n → SchwartzBruhat H),
      (∀ i, Function.support (f i) ⊆ V ∧ InChart e (f i) (u i)) ∧
      (∀ i, Function.support (g i) ⊆ W ∧ InChart e' (g i) (v i)) ∧
      φ = ∑ i, SchwartzBruhat.tensor (f i) (g i) ∧
      ∀ y : G × H, b y = ∑ i, u i y.1 * v i y.2 := by
  let U := Prod.fst '' Function.support φ
  let T := Prod.snd '' Function.support φ
  have hk := Hecke.TestFunction.isCompact_support φ
  have ho := φ.continuous.isOpen_support
  have hU : IsClopen U := ⟨(hk.image continuous_fst).isClosed, isOpenMap_fst _ ho⟩
  have hT : IsClopen T := ⟨(hk.image continuous_snd).isClosed, isOpenMap_snd _ ho⟩
  obtain ⟨n, f₀, g₀, h₀⟩ := SchwartzBruhat.exists_tensor_expansion φ
  let f := fun i => SchwartzBruhat.cutoff hU (f₀ i)
  let g := fun i => SchwartzBruhat.cutoff hT (g₀ i)
  have hf (i) : Function.support (f i) ⊆ V ∩ e.source := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := SchwartzBruhat.mem_of_cutoff_ne_zero hU (f₀ i) hx
    exact ⟨(h hp).1, (hc.1 hp).1⟩
  have hg (i) : Function.support (g i) ⊆ W ∩ e'.source := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := SchwartzBruhat.mem_of_cutoff_ne_zero hT (g₀ i) hx
    exact ⟨(h hp).2, (hc.1 hp).2⟩
  choose u hu using fun i => GermDilation.transport e (f i) ((hf i).trans Set.inter_subset_right)
  choose v hv using fun i => GermDilation.transport e' (g i) ((hg i).trans Set.inter_subset_right)
  have eq (x : Y) (y : Z) : φ (x, y) = ∑ i, f i x * g i y := by
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ T
      · simpa only [f, g, SchwartzBruhat.cutoff_apply, Set.indicator_of_mem hx,
          Set.indicator_of_mem hy] using h₀ x y
      · have : φ (x, y) = 0 := not_ne_iff.mp fun hn => hy ⟨(x,y), hn, rfl⟩
        simp [g, SchwartzBruhat.cutoff_apply, hy, this]
    · have : φ (x, y) = 0 := not_ne_iff.mp fun hn => hx ⟨(x,y), hn, rfl⟩
      simp [f, SchwartzBruhat.cutoff_apply, hx, this]
  refine ⟨n, f, g, u, v, fun i => ⟨(hf i).trans Set.inter_subset_left, hu i⟩,
    fun i => ⟨(hg i).trans Set.inter_subset_left, hv i⟩, ?_, ?_⟩
  · ext ⟨x,y⟩
    simp only [Submodule.coe_sum, Finset.sum_apply]
    exact eq x y
  · rintro ⟨x,y⟩
    by_cases ht : (x,y) ∈ (e.prod e').target
    · obtain ⟨a, ha, rfl⟩ := e.surjOn ht.1
      obtain ⟨d, hd, rfl⟩ := e'.surjOn ht.2
      refine (hc.2.2 (a,d) ⟨ha,hd⟩).trans ((eq a d).trans ?_)
      exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
        ((hu i).2.2 a ha).symm ((hv i).2.2 d hd).symm
    · have hb : b (x,y) = 0 := not_ne_iff.mp fun hn => ht (hc.2.1 hn)
      rw [hb]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact not_ne_iff.mp fun hn => ht ⟨(hu i).2.1 (left_ne_zero_of_mul hn),
        (hv i).2.1 (right_ne_zero_of_mul hn)⟩

private theorem flipChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {φ : SchwartzBruhat X} {f : SchwartzBruhat Y}
    (h : InChart e.symm f φ) : InChart e φ f := by
  refine ⟨h.2.1, h.1, fun x hx => ?_⟩
  exact (h.2.2 (e x) (e.map_source hx)).symm.trans (congrArg φ (e.left_inv hx))

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Z : Type} [TopologicalSpace Z] [AddCommGroup Z] [Module F Z]
    [IsModuleTopology F Z] [MulAction H Z]

private theorem groupOnChart (A : OrbitRow ν Z) (c : A.Classes) {r : ℕ} {t : Fˣ}
    {a : OpenPartialHomeomorph Z H} (hc : ∀ i, (c i).InChartAt a r t)
    {φ : SchwartzBruhat Z} {u : SchwartzBruhat H} (hu : InChart a φ u) :
    A.groupValue c u = dilationRadius t ^ r * A.value (scalarDilation ((t ^ 2)⁻¹) φ) := by
  rw [OrbitRow.groupValue, OrbitRow.value, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hc i).1, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  let := (A.term i).space
  have he : (c i).functionOnQuotient u =
      orbitFunction H (A.term i).x (scalarDilation ((t ^ 2)⁻¹) φ) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change u (g⁻¹ * (c i).γ * g) = scalarDilation ((t ^ 2)⁻¹) φ (g⁻¹ • (A.term i).x)
      rw [scalarDilation_apply, inv_inv]
      obtain ⟨hh, hx⟩ := (hc i).2 g
      by_cases h : t ^ 2 • (g⁻¹ • (A.term i).x) ∈ a.source
      · rw [← hx h, hu.2.2 _ h]
      · exact (not_ne_iff.mp fun hn => h (hh.mpr (hu.2.1 hn))).trans
          (not_ne_iff.mp fun hn => h (hu.1 hn)).symm
  rw [OrbitTerm.GroupClass.integral, he]
  rfl

variable {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
    [SecondCountableTopology H] [SecondCountableTopology K]
    {P : Type} [TopologicalSpace P] [AddCommGroup P] [Module F P]
    [MulAction K P] [MulAction (H × K) (Z × P)] [T2Space Z] [T2Space P]

omit [IsModuleTopology F Z] in
private theorem pairedClass (A : OrbitTerm ν Z) (B : OrbitTerm ρ P)
    (T : OrbitTerm (ν.prod ρ) (Z × P)) (ht : TensorTerm A B T)
    (act : ∀ (g : H × K) (x : Z × P), g • x = (g.1 • x.1, g.2 • x.2))
    {a : OpenPartialHomeomorph Z H} {b : OpenPartialHomeomorph P K} {r s : ℕ} {t : Fˣ}
    (u : A.GroupClass) (v : B.GroupClass) (hu : u.InChartAt a r t) (hv : v.InChartAt b s t) :
    ∃ c : T.GroupClass, c.InChartAt (a.prod b) (r+s) t := by
  refine ⟨⟨(u.γ, v.γ), u.weight * v.weight, ?_⟩, ?_, ?_⟩
  · rintro ⟨g,h⟩
    rw [mem_stabilizer_iff, act, ht.1, Prod.mk.injEq]
    rw [Prod.ext_iff]
    exact and_congr (u.centralizer g) (v.centralizer h)
  · change u.weight * v.weight = _
    rw [hu.1, hv.1, ht.2.1, pow_add, mul_mul_mul_comm]
  · rintro ⟨g,h⟩
    obtain ⟨h₁,e₁⟩ := hu.2 g
    obtain ⟨h₂,e₂⟩ := hv.2 h
    dsimp only
    rw [act, ht.1]
    exact ⟨and_congr h₁ h₂, fun x => Prod.ext (e₁ x.1) (e₂ x.2)⟩

end
end TensorCharts
open TensorCharts

set_option maxHeartbeats 1200000 in
theorem tensorCharts : TensorChartsStatement.{g,h,k,n} := by
  intro F _ _ _ _ G _ _ _ _ _ μ H _ _ _ _ _ _ _ ν K _ _ _ _ _ _ _ ρ Y Z P
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q X A B T e a b d r s M ha hb act hT hval hM
  obtain ⟨U,hU,V,hV,W,hW,hm⟩ := hM
  refine ⟨U,hU,(V ∩ a.target) ×ˢ (W ∩ b.target),
    prod_mem_nhds (inter_mem hV (a.open_target.mem_nhds ha))
      (inter_mem hW (b.open_target.mem_nhds hb)), ?_⟩
  intro t f g hf hg hfg
  obtain ⟨φ, hφ⟩ := GermDilation.transport (a.prod b).symm g
    (fun _ hx => ⟨(hg hx).1.2, (hg hx).2.2⟩)
  obtain ⟨m,u,v,y,z,hu,hv,eg,hφ'⟩ := localTensors a.symm b.symm (V := V) (W := W) g φ
    (fun _ hx => ⟨(hg hx).1.1, (hg hx).2.1⟩) hφ
  rw [eg]
  apply hm t f m u v hf (fun i => (hu i).1) (fun i => (hv i).1)
  intro q c p p' hc hp hp'
  obtain ⟨σ,hσ⟩ := hT q
  have ex (i : Fin (T q).count) : ∃ l : ((T q).term i).GroupClass,
      l.InChartAt (a.prod b) (r+s) t := by
    obtain ⟨⟨j,k⟩,rfl⟩ := σ.surjective i
    exact pairedClass _ _ _ (hσ j k) act (p j) (p' k) (hp j) (hp' k)
  choose l hl using ex
  have eq : φ = ∑ i, SchwartzBruhat.tensor (y i) (z i) := by
    ext x
    simp only [Submodule.coe_sum, Finset.sum_apply]
    exact hφ' x
  rw [hfg q c l hc hl, groupOnChart _ _ hl (flipChart _ hφ), hval, eq, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [groupOnChart _ _ hp (flipChart a (hu i).2), groupOnChart _ _ hp' (flipChart b (hv i).2)]
  have he : scalarDilation ((t ^ 2)⁻¹) (SchwartzBruhat.tensor (y i) (z i)) =
      SchwartzBruhat.tensor (scalarDilation ((t ^ 2)⁻¹) (y i))
        (scalarDilation ((t ^ 2)⁻¹) (z i)) := rfl
  rw [he, Distribution.tensor_apply_tensor, pow_add, mul_mul_mul_comm]

end Langlands.Endoscopy.Generic
