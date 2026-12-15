import Langlands.Covering.KazhdanPatterson.KPPowerDomain
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleClopenNeighborhood
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm

/-! # Patching orbital tests on a domain of roots -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation ConjugationDomain
open _root_.Polynomial Module

section Closure

variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [LocallyCompactSpace F] [PerfectField F] {R : Type*} [NormedRing R] [NormedAlgebra F R]
  [FiniteDimensional F R] [IsSemisimpleRing R] [Nontrivial R]

/-- Shrink the commuting nilpotent part by conjugating in the semisimple
centralizer. No choice of Jordan basis is required. -/
theorem kpSemisimpleInClosure (x : R) :
    ∃ s ∈ closure (range fun u : Rˣ => conjugationHomeomorph u x),
      (_root_.Algebra.lmul F R s).IsSemisimple := by
  obtain ⟨_, _, s, hs, hn, _, _, _, _, _, he, _⟩ :=
    semisimplePolynomialSelector F R finrank_pos x
  have hc : Commute x s := by
    rw [← he]
    apply _root_.Algebra.commute_of_mem_adjoin_singleton_of_commute (R := F) _ (Commute.refl x)
    rw [_root_.Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨_, rfl⟩
  let C := Subalgebra.centralizer F ({s} : Set R)
  have : IsSemisimpleRing C := isSemisimpleRing_centralizer_of_isSemisimple hs
  let N : C := ⟨x - s, (Subalgebra.mem_centralizer_iff F).mpr (by
    rintro a (rfl : a = s)
    exact (hc.symm.sub_right (Commute.refl _)).eq)⟩
  have hn' : IsNilpotent N := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, Subtype.ext (by rw [Subalgebra.coe_pow]; exact hk)⟩
  obtain ⟨K, hK, hconj⟩ := exists_isCompact_conj_of_integral F C
  refine ⟨s, mem_closure_iff.mpr ?_, hs⟩
  intro V hV hsV
  have hopen := hV.preimage (show Continuous (fun p : F × C => s + p.1 • p.2.val) from
    continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨W, T, hW, -, hW0, hT, hWT⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : F))) hK hopen (by
      rintro ⟨a, k⟩ ⟨ha, _⟩
      change a = 0 at ha
      change s + a • k.val ∈ V
      simpa [ha] using hsV)
  obtain ⟨t, ht, ht0⟩ := (show ∀ᶠ t : F in 𝓝[≠] 0, t ∈ W ∧ t ≠ 0 from
    (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hW0 rfl))) self_mem_nhdsWithin)).exists
  obtain ⟨m, hm⟩ := hn'.smul t⁻¹
  obtain ⟨u, hu⟩ := hconj (t⁻¹ • N) (X ^ m) (monic_X_pow _) (by
    intro i
    rw [coeff_X_pow]
    split <;> simp) (by rwa [map_pow, aeval_X])
  let v := Units.map C.val.toMonoidHom u
  let a := BaseChange.unitConjugationAlgEquiv (F := F) v
  have ha : a s = s := by
    have hv : s * v.val = v.val * s := (Subalgebra.mem_centralizer_iff F).mp u.val.property s rfl
    change v.val * s * (↑v⁻¹ : R) = s
    rw [← hv, mul_assoc, Units.mul_inv, mul_one]
  let k := conjugationHomeomorph u (t⁻¹ • N)
  have heq : s + t • k.val = a x := by
    change s + t • a (t⁻¹ • (x - s)) = a x
    rw [map_smul, smul_inv_smul₀ ht0, map_sub, ha, add_comm, sub_add_cancel]
  have hv : s + t • k.val ∈ V := hWT (a := (t,k)) ⟨ht, hT hu⟩
  exact ⟨_, hv, v, heq.symm⟩

end Closure

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- An orbit condition on a test is invariant in its point and depends on the
test only through its values on that orbit. -/
structure KPOrbitCondition (P : R → SchwartzBruhat R → Prop) : Prop where
  stable : ∀ (u : Rˣ) (x : R) (f : SchwartzBruhat R), P x f → P (conjugationHomeomorph u x) f
  congr : ∀ (x : R) (f g : SchwartzBruhat R), P x f →
    (∀ u : Rˣ, f (conjugationHomeomorph u x) = g (conjugationHomeomorph u x)) → P x g

variable {P : R → SchwartzBruhat R → Prop} {n : ℕ} {ω : Set R}

private theorem stable_reverse {p : R → Prop}
    (h : ∀ (u : Rˣ) (x : R), p x → p (conjugationHomeomorph u x))
    (u : Rˣ) (x : R) (hx : p (conjugationHomeomorph u x)) : p x := by
  simpa only [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] using
    h u⁻¹ _ hx

private theorem patch_finite (h : KPOrbitCondition P) {ι : Type*} (V : ι → Set R)
    (hv : ∀ i, IsClopen (V i))
    (hs : ∀ i (u : Rˣ) (x : R), x ∈ V i → conjugationHomeomorph u x ∈ V i)
    (f : ι → SchwartzBruhat R) (hf : ∀ i, ∀ x ∈ V i, P x (f i)) (I : Finset ι) :
    ∃ g : SchwartzBruhat R, ∀ i ∈ I, ∀ x ∈ V i, P x g := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i I _ ih =>
    obtain ⟨g, hg⟩ := ih
    let b := SchwartzBruhat.cutoff (hv i) (f i) + SchwartzBruhat.cutoff (hv i).compl g
    refine ⟨b, fun j hj x hx => ?_⟩
    by_cases hxi : x ∈ V i
    · apply h.congr _ _ _ (hf i x hxi)
      intro u
      simp [-conjugationHomeomorph_apply, b, hs i u x hxi]
    · have hji : j ∈ I := (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction)
      apply h.congr _ _ _ (hg j hji x hx)
      intro u
      have hno : conjugationHomeomorph u x ∉ V i := fun hu =>
        hxi (stable_reverse (p := (· ∈ V i)) (hs i) u x hu)
      simp [-conjugationHomeomorph_apply, b, hno]

/-- Patch tests which work in neighborhoods of the semisimple elements of the
root domain. The resulting test is supported in that domain. -/
theorem KPOrbitCondition.patch (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F R] [FiniteDimensional F R]
    [IsModuleTopology F R] [IsSemisimpleRing R] [Nontrivial R]
    (h : KPOrbitCondition P) (D : KPPowerDomain n ω)
    (hloc : ∀ s ∈ D.domain, (_root_.Algebra.lmul F R s).IsSemisimple →
      ∃ f, ∀ᶠ x in 𝓝 s, P x f) :
    ∃ f : SchwartzBruhat R, Function.support (f : R → ℂ) ⊆ D.domain ∧ ∀ x ∈ D.domain, P x f := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing R := BaseChange.finiteAlgebraNormedRing F R
  let : NormedAlgebra F R := BaseChange.finiteAlgebraNormedAlgebra F R
  have hw (x : D.reps) : ∃ V : Set R, IsClopen V ∧ x.val ∈ V ∧
      (∀ u : Rˣ, ∀ y ∈ V, conjugationHomeomorph u y ∈ V) ∧ ∃ f, ∀ y ∈ V, P y f := by
    obtain ⟨s, hs, hss⟩ := kpSemisimpleInClosure F x.val
    have hsD : s ∈ D.domain := closure_minimal (by
      rintro _ ⟨u, rfl⟩
      exact D.stable u x.val (D.subset x.property)) D.clopen.1 hs
    obtain ⟨f, hf⟩ := hloc s hsD hss
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hf
    obtain ⟨V, hV, hsV, hstable, hconj⟩ := exists_clopen_neighborhood_conjugate_into_slice s hss hε
    obtain ⟨_, hy, u, rfl⟩ := mem_closure_iff.mp hs V hV.2 hsV
    refine ⟨V, hV, stable_reverse (p := (· ∈ V)) hstable u _ hy, hstable, f, fun y hy => ?_⟩
    obtain ⟨v, z, hz, he⟩ := hconj y hy
    apply stable_reverse (p := fun b => P b f) (fun w b => h.stable w b f) v y
    apply hb
    rw [he, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hz
  choose V hv hx hs f hf using hw
  obtain ⟨I, hI⟩ := D.compact.elim_finite_subcover V (fun i => (hv i).2)
    (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
  obtain ⟨g, hg⟩ := patch_finite h V hv hs f hf I
  refine ⟨SchwartzBruhat.cutoff D.clopen g, fun _ => SchwartzBruhat.mem_of_cutoff_ne_zero _ _,
    fun x hx' => ?_⟩
  obtain ⟨u, hu⟩ := D.covers x hx'
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hu)
  have hp := hg i hi x (stable_reverse (p := (· ∈ V i)) (hs i) u x hxi)
  apply h.congr _ _ _ hp
  intro v
  exact (indicator_of_mem (D.stable v x hx') _).symm

end Langlands.KazhdanPatterson
