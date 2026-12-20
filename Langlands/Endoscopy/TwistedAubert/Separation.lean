import Langlands.Representation.Category.SubquotientTransfer
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.Representation.Hecke.FiniteRankAction
import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Separating one constituent from the remaining terms of a trace identity -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open WeylBranchPieces MeasureTheory HarmonicAnalysis
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {ρ : Representation ℂ G W}

private def orbit (π : Representation ℂ G V) (v : V) : MonoidAlgebra ℂ G →ₗ[ℂ] V :=
  π.asAlgebraHom.toLinearMap.flip v

private theorem orbit_mul (π : Representation ℂ G V) (v : V) (g : G) (a : MonoidAlgebra ℂ G) :
    orbit π v (MonoidAlgebra.of ℂ G g * a) = π g (orbit π v a) := by
  change π.asAlgebraHom _ v = π g (π.asAlgebraHom a v)
  rw [map_mul,Representation.asAlgebraHom_of,Module.End.mul_apply]

private theorem orbit_onto (hπ : π.IsIrreducible) {v : V} (hv : v ≠ 0) :
    Function.Surjective (orbit π v) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← span_range_orbit_eq_top hπ hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  refine ⟨MonoidAlgebra.of ℂ G g,?_⟩
  change π.asAlgebraHom _ v = _
  rw [Representation.asAlgebraHom_of]

private theorem factor_orbit (hπ : π.IsIrreducible) {v : V} (hv : v ≠ 0) (w : W)
    (h : ∀ a, orbit ρ w a = 0 → orbit π v a = 0) : IsSubquotient ρ π := by
  let R : Subrepresentation ρ :=
    { toSubmodule := (orbit ρ w).range
      apply_mem_toSubmodule := by
        rintro g _ ⟨a,rfl⟩
        exact ⟨_,orbit_mul ρ w g a⟩ }
  obtain ⟨s,hs⟩ := (orbit ρ w).rangeRestrict.exists_rightInverse_of_surjective
    (orbit ρ w).range_rangeRestrict
  let F := (orbit π v).comp s
  have val (a : MonoidAlgebra ℂ G) (z : R.toSubmodule) (hz : orbit ρ w a = z) : F z = orbit π v a := by
    have he : orbit ρ w (s z) = z := congrArg Subtype.val (LinearMap.congr_fun hs z)
    have h' := h (s z - a) (by rw [map_sub, he, hz, sub_self])
    rw [map_sub,sub_eq_zero] at h'
    exact h'
  refine ⟨R, ⟨F, fun g => LinearMap.ext fun z => ?_⟩, ?_⟩
  · obtain ⟨a,ha⟩ := z.property
    change F (R.toRepresentation g z) = π g (F z)
    rw [val a z ha, ← orbit_mul]
    apply val
    rw [orbit_mul,ha]
    rfl
  · intro y
    obtain ⟨a,rfl⟩ := orbit_onto hπ hv y
    exact ⟨⟨_,a,rfl⟩,val a _ rfl⟩

private theorem separate_one (hπ : π.IsIrreducible) (h : ¬ IsSubquotient ρ π) (w : W) (v : V) :
    ∃ a : MonoidAlgebra ℂ G, ρ.asAlgebraHom a w = 0 ∧ π.asAlgebraHom a v = v := by
  by_cases hv : v = 0
  · exact ⟨0,by simp,by simp [hv]⟩
  obtain ⟨a,ha,hb⟩ : ∃ a, orbit ρ w a = 0 ∧ orbit π v a ≠ 0 := by
    by_contra! he
    exact h (factor_orbit hπ hv w he)
  obtain ⟨b,hb'⟩ := orbit_onto hπ hb v
  refine ⟨b*a,?_,?_⟩
  · change ρ.asAlgebraHom a w = 0 at ha
    rw [map_mul,Module.End.mul_apply,ha,map_zero]
  · rw [map_mul,Module.End.mul_apply]
    exact hb'

private theorem separate_finset (hπ : π.IsIrreducible) (h : ¬ IsSubquotient ρ π) (w : W)
    (S : Finset V) : ∃ a : MonoidAlgebra ℂ G, ρ.asAlgebraHom a w = 0 ∧
      ∀ v ∈ S, π.asAlgebraHom a v = v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert v S _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := separate_one hπ h w (v - π.asAlgebraHom a v)
    refine ⟨a + b * (1 - a),by simp [map_mul,Module.End.mul_apply,ha,hb],?_⟩
    intro y hy
    simp only [map_add,map_mul,map_sub,map_one,LinearMap.add_apply,Module.End.mul_apply,
      LinearMap.sub_apply,Module.End.one_apply]
    rcases Finset.mem_insert.mp hy with rfl | hS
    · rw [← map_sub,hf,add_sub_cancel]
    · simp [he y hS]

private theorem pi_apply {n : ℕ} (a : MonoidAlgebra ℂ G) (x : Fin n → W) (i : Fin n) :
    (Clifford.piRepresentation fun _ : Fin n => ρ).asAlgebraHom a x i = ρ.asAlgebraHom a (x i) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single g c =>
    simp only [Representation.asAlgebraHom_single,LinearMap.smul_apply]
    rfl

/-- One element of the group algebra fixes a prescribed finite-dimensional
space and kills another, provided the irreducible to preserve does not
occur as a subquotient of the other representation. -/
theorem separate_spaces (hπ : π.IsIrreducible) (h : ¬ IsSubquotient ρ π)
    (S : Submodule ℂ V) (T : Submodule ℂ W) [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] :
    ∃ a : MonoidAlgebra ℂ G, (∀ v ∈ S, π.asAlgebraHom a v = v) ∧
      (∀ w ∈ T, ρ.asAlgebraHom a w = 0) := by
  classical
  let s := Module.finBasis ℂ S
  let t := Module.finBasis ℂ T
  let w := fun i => (t i : W)
  have hn : ¬ IsSubquotient (Clifford.piRepresentation fun _ : Fin (Module.finrank ℂ T) => ρ) π :=
    fun hh => h hh.of_piRepresentation
  obtain ⟨a,ha,he⟩ := separate_finset hπ hn w (Finset.univ.image fun i => (s i : V))
  refine ⟨a,?_,?_⟩
  · have hfix : (π.asAlgebraHom a).comp S.subtype = S.subtype :=
      s.ext fun i => he (s i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact fun v hv => LinearMap.congr_fun hfix ⟨v,hv⟩
  · have hzero : (ρ.asAlgebraHom a).comp T.subtype = 0 := by
      apply t.ext
      intro i
      change ρ.asAlgebraHom a (w i) = 0
      rw [← pi_apply,ha]
      rfl
    exact fun x hx => LinearMap.congr_fun hzero ⟨x,hx⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- The left action of the group algebra on a test function. -/
def translateTest (f : SchwartzBruhat G) (a : MonoidAlgebra ℂ G) : SchwartzBruhat G :=
  Finsupp.linearCombination ℂ (fun g => Hecke.TestFunction.leftTranslate g f) a.coeff

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem translateTest_apply (f : SchwartzBruhat G) (a : MonoidAlgebra ℂ G) (hs : IsSmooth π)
    (x : V) : Hecke.integratedAction μ π hs (translateTest f a) x =
      π.asAlgebraHom a (Hecke.integratedAction μ π hs f x) := by
  unfold translateTest
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.coeff_add, map_add, map_add, LinearMap.add_apply, ha,hb, map_add,
      LinearMap.add_apply]
  | single g c =>
    rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, map_smul,
      LinearMap.smul_apply, Hecke.integratedAction_leftTranslate,
      Representation.asAlgebraHom_single, LinearMap.smul_apply]

open BaseChange

theorem translateTest_trace (f : SchwartzBruhat G) (a : MonoidAlgebra ℂ G) (hπ : IsAdmissible π)
    (A : Module.End ℂ V) :
    (∀ v ∈ (Hecke.integratedAction μ π hπ.1 f).range, π.asAlgebraHom a v = v) →
    twistedDistribution μ π hπ A (translateTest f a) = twistedDistribution μ π hπ A f := by
  intro h
  rw [twistedDistribution_apply,twistedDistribution_apply]
  apply congrArg _
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change Hecke.integratedAction μ π hπ.1 (translateTest f a) (A v) =
    Hecke.integratedAction μ π hπ.1 f (A v)
  rw [translateTest_apply]
  exact h _ ⟨A v,rfl⟩

theorem translateTest_trace_zero (f : SchwartzBruhat G) (a : MonoidAlgebra ℂ G) (hπ : IsAdmissible π)
    (A : Module.End ℂ V) :
    (∀ v ∈ (Hecke.integratedAction μ π hπ.1 f).range, π.asAlgebraHom a v = 0) →
    twistedDistribution μ π hπ A (translateTest f a) = 0 := by
  intro h
  rw [twistedDistribution_apply, ← map_zero (FiniteRankEnd.trace (V := V))]
  apply congrArg _
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change Hecke.integratedAction μ π hπ.1 (translateTest f a) (A v) = 0
  rw [translateTest_apply]
  exact h _ ⟨A v,rfl⟩

/-- Preserve all twisted trace values on the irreducible and kill those on
two representations from which it is absent. The second translation still
annihilates the entire integrated action on the first discarded term. -/
theorem isolate_trace {U : Type*} [AddCommGroup U] [Module ℂ U] {σ : Representation ℂ G U}
    (hπ : π.IsIrreducible) (ha : IsAdmissible π) (hb : IsAdmissible ρ) (hc : IsAdmissible σ)
    (hρ : ¬ IsSubquotient ρ π) (hσ : ¬ IsSubquotient σ π) (f : SchwartzBruhat G) :
    ∃ g : SchwartzBruhat G,
      (∀ A, twistedDistribution μ π ha A g = twistedDistribution μ π ha A f) ∧
      (∀ B, twistedDistribution μ ρ hb B g = 0) ∧ (∀ C, twistedDistribution μ σ hc C g = 0) := by
  have := Hecke.integratedAction_finiteDimensional_range μ π ha f
  have := Hecke.integratedAction_finiteDimensional_range μ ρ hb f
  obtain ⟨a,haπ,haρ⟩ := separate_spaces hπ hρ (Hecke.integratedAction μ π ha.1 f).range
    (Hecke.integratedAction μ ρ hb.1 f).range
  let k := translateTest f a
  have := Hecke.integratedAction_finiteDimensional_range μ π ha k
  have := Hecke.integratedAction_finiteDimensional_range μ σ hc k
  obtain ⟨b,hbπ,hbσ⟩ := separate_spaces hπ hσ (Hecke.integratedAction μ π ha.1 k).range
    (Hecke.integratedAction μ σ hc.1 k).range
  refine ⟨translateTest k b, fun A => (translateTest_trace μ k b ha A hbπ).trans
    (translateTest_trace μ f a ha A haπ), fun B => translateTest_trace_zero μ k b hb B ?_,
    fun C => translateTest_trace_zero μ k b hc C hbσ⟩
  rintro _ ⟨y,rfl⟩
  unfold k
  rw [translateTest_apply,haρ _ ⟨y,rfl⟩,map_zero]

end Langlands.Endoscopy.TwistedAubert
