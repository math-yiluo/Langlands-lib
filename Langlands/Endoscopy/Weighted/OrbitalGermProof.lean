import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # Lifting local distributions and commuting ordinary germs with transfer -/

open Filter Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v

/-- On an open filter basis, a closed zero set can be tested on a dense locus. -/
theorem denseDetection : DenseDetectionStatement.{u,v} := by
  intro A _ L hopen hcont V hV f hf
  obtain ⟨W, hW, hWo, hsub⟩ := hopen _ hf
  have hz : W ∩ V ⊆ {i | A.eval i f = 0} := fun _ hi => hsub hi.1 hi.2
  exact mem_of_superset hW ((hV.open_subset_closure_inter hWo).trans
    (closure_minimal hz (isClosed_eq (hcont f) continuous_const)))

/-- Transpose the projection obtained from a section of the local quotient. -/
theorem exists_germ (A : Tests.{u,v}) (L : Filter A.Index) : ∃ g, IsGerm A L g := by
  let K := vanishing A L
  obtain ⟨s, hs⟩ := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
  refine ⟨(s.comp K.mkQ).dualMap, ?_, ?_⟩
  · rintro _ ⟨δ, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    have hzero : K.mkQ f = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hf
    rw [LinearMap.dualMap_apply, LinearMap.comp_apply, hzero, map_zero, map_zero]
  · intro f
    have hdiff : s (K.mkQ f) - f ∈ K :=
      (Submodule.Quotient.eq K).mp (LinearMap.congr_fun hs (K.mkQ f))
    change ∀ᶠ i in L, A.eval i (s (K.mkQ f) - f) = 0 at hdiff
    exact hdiff.mono fun i hi => sub_eq_zero.mp ((map_sub (A.eval i) _ _).symm.trans hi)

variable {A B : Tests.{u,v}} {L : Filter A.Index} {L' : Filter B.Index}

/-- The image of every sufficiently rich regular span is the entire local dual. -/
theorem IsGerm.map_regularSpan [FiniteDimensional ℂ (LocalTests A L)]
    {g : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A L g) {V : Set A.Index}
    (hV : Detects A L V) {U : Set A.Index} (hU : U ∈ L) :
    (regularSpan A (U ∩ V)).map g = geometricAt A L := by
  let W := (regularSpan A (U ∩ V)).map g
  have hle : W ≤ geometricAt A L := LinearMap.map_le_range.trans hg.1
  have hker : W.dualCoannihilator ≤ vanishing A L := by
    intro f hf
    apply hV f
    filter_upwards [hU, hg.2 f] with i hi heval hmem
    rw [← heval]
    exact (Submodule.mem_dualCoannihilator f).mp hf _
      ⟨A.eval i, Submodule.subset_span ⟨i, ⟨hi, hmem⟩, rfl⟩, rfl⟩
  have : FiniteDimensional ℂ (geometricAt A L) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A L)).mpr inferInstance
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hle
  exact le_antisymm hle ((Submodule.dualAnnihilator_anti hker).trans
    (Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)).le)

/-- Regular lifts exist on every detecting locus, for every germ representative. -/
theorem regularLift : RegularLiftStatement.{u,v} := by
  intro A L _
  refine ⟨exists_germ A L, ?_⟩
  intro g hg V hV U hU τ hτ
  rw [← hg.map_regularSpan hV hU] at hτ
  exact hτ

variable {m : Matching A B} {T : A.Q →ₗ[ℂ] B.Q}

/-- In quotient coordinates the transposed evaluation is the finite matching row. -/
theorem dualMap_eval (hT : m.IsTransfer T) (j : m.regular) :
    T.dualMap (B.eval j.val) = ∑ i ∈ (m.coeff j).support, m.coeff j i • A.eval i := by
  apply LinearMap.ext
  intro f
  obtain ⟨x, rfl⟩ := A.kernel.mkQ_surjective f
  change B.eval j.val (T (A.classOf x)) = _
  rw [hT x j, Matching.row, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

/-- A linear condition on nearby source evaluations holds on the transposes of
nearby matching evaluations. This includes rows with empty support. -/
theorem RowsNear.eventually_mem (h : RowsNear m L L') (hT : m.IsTransfer T)
    (P : Submodule ℂ (Dist A)) (hP : ∀ᶠ i in L, A.eval i ∈ P) :
    ∀ᶠ j in L', j ∈ m.regular → T.dualMap (B.eval j) ∈ P := by
  filter_upwards [h _ hP] with j hj hreg
  rw [dualMap_eval hT ⟨j, hreg⟩]
  exact P.sum_mem fun i hi => P.smul_mem _ (hj hreg hi)

/-- Test transfer descends to the local quotients. -/
theorem RowsNear.transfer_vanishing (h : RowsNear m L L') (hT : m.IsTransfer T)
    (hd : Detects B L' m.regular) {f : A.Q} (hf : f ∈ vanishing A L) :
    T f ∈ vanishing B L' :=
  hd (T f) (h.eventually_mem hT (LinearMap.ker (Module.Dual.eval ℂ A.Q f)) hf)

/-- Testwise commutation follows from the two germ identities and row support. -/
theorem RowsNear.eventually_commute_apply (h : RowsNear m L L') (hT : m.IsTransfer T)
    {g : Dist A →ₗ[ℂ] Dist A} {g' : Dist B →ₗ[ℂ] Dist B}
    (hg : IsGerm A L g) (hg' : IsGerm B L' g') (f : A.Q) :
    ∀ᶠ j in L', j ∈ m.regular → g (T.dualMap (B.eval j)) f = T.dualMap (g' (B.eval j)) f := by
  let e := Module.Dual.eval ℂ A.Q f
  filter_upwards [h.eventually_mem hT ((e.comp g).eqLocus e) (hg.2 f), hg'.2 (T f)]
    with j hj hj' hreg
  exact (LinearMap.mem_eqLocus.mp (hj hreg)).trans hj'.symm

/-- For local distributions, testwise eventual agreement on a locus becomes
simultaneous agreement by using lifts of a finite basis of the local tests. -/
theorem eventually_eq_of_geometricAt [FiniteDimensional ℂ (LocalTests A L)]
    {ι : Type*} {l : Filter ι} {V : Set ι} {d d' : ι → Dist A}
    (hd : ∀ j, d j ∈ geometricAt A L) (hd' : ∀ j, d' j ∈ geometricAt A L)
    (heq : ∀ f : A.Q, ∀ᶠ j in l, j ∈ V → d j f = d' j f) :
    ∀ᶠ j in l, j ∈ V → d j = d' j := by
  let K := vanishing A L
  let b := Module.finBasis ℂ (LocalTests A L)
  choose f hf using fun i => K.mkQ_surjective (b i)
  have hall : ∀ᶠ j in l, ∀ i, j ∈ V → d j (f i) = d' j (f i) :=
    eventually_all.mpr fun i => heq (f i)
  filter_upwards [hall] with j hj hV
  suffices (⟨d j, hd j⟩ : K.dualAnnihilator) = ⟨d' j, hd' j⟩ from congrArg Subtype.val this
  apply K.dualQuotEquivDualAnnihilator.symm.injective
  apply b.ext
  intro i
  rw [← hf i, Submodule.mkQ_apply, Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  exact hj i hV

/-- Transpose transfer preserves the local dual and intertwines the two germs
on one regular span near the matching support. -/
theorem transferGerm : TransferGermStatement.{u,v} := by
  intro A B m T hT L L' _ hnear hdet
  have hlocal : (geometricAt B L').map T.dualMap ≤ geometricAt A L := by
    rintro _ ⟨δ, hδ, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualAnnihilator δ).mp hδ _ (hnear.transfer_vanishing hT hdet hf)
  refine ⟨hlocal, ?_⟩
  intro g g' hg hg'
  let S := g.comp T.dualMap
  let R := T.dualMap.comp g'
  have heq : ∀ᶠ j in L', j ∈ m.regular → S (B.eval j) = R (B.eval j) :=
    eventually_eq_of_geometricAt (L := L) (fun j => hg.1 ⟨T.dualMap (B.eval j), rfl⟩)
      (fun j => hlocal ⟨g' (B.eval j), hg'.1 ⟨B.eval j, rfl⟩, rfl⟩)
      (hnear.eventually_commute_apply hT hg hg')
  refine ⟨{j | j ∈ m.regular → S (B.eval j) = R (B.eval j)}, heq, ?_⟩
  intro δ hδ
  refine LinearMap.eqOn_span (f := S) (g := R) ?_ hδ
  rintro _ ⟨j, ⟨hj, hreg⟩, rfl⟩
  exact hj hreg

/-- Detection, arbitrary regular lifting and compatibility with transfer. -/
theorem orbitalGerm : OrbitalGermStatement.{u,v} :=
  ⟨denseDetection, regularLift, transferGerm⟩

end Langlands.Endoscopy.Weighted.OrbitalGerm
