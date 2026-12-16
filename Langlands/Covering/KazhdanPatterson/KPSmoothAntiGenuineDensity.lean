import Langlands.Covering.KazhdanPatterson.KPSmoothCoverTestAlgebra
import Langlands.Covering.KazhdanPatterson.KPGenuineOrbitSeparation
import Langlands.Covering.KazhdanPatterson.KPAntiGenuineTestDensity
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothTensor

/-! Smooth testing for anti-genuine distributions on adelic covers. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.kpTraceAntiGenuine
open _root_.AlgebraicGeometry _root_.Topology Global Covering.CentralCover Set
open KPGenuineOrbitFamily
open scoped Classical CategoryTheory.MonObj CompactlySupported

variable {F : Type*} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {H : Type*} [Group H] [TopologicalSpace H]
  {p : E →* H} {A : Type*} [CommGroup A] [Finite A] {κ : A →* E}
  {ε : FaithfulCoefficientCharacter A}

/-- Real continuous functions on a quotient whose pullbacks are smooth on the cover. -/
def smoothMultipliers (π : E →* AdelicGroupPoints F G) (p : E →* H) : Subalgebra ℝ C(H, ℝ) where
  carrier := {g | (fun x => (g (p x) : ℂ)) ∈ smoothCoverAlgebra π}
  zero_mem' := by
    change (fun _ : E => ((0 : ℝ) : ℂ)) ∈ smoothCoverAlgebra π
    simp only [Complex.ofReal_zero]
    exact (smoothCoverAlgebra π).zero_mem
  one_mem' := by
    change (fun _ : E => ((1 : ℝ) : ℂ)) ∈ smoothCoverAlgebra π
    simp only [Complex.ofReal_one]
    exact (smoothCoverAlgebra π).one_mem
  algebraMap_mem' z := by
    change (fun x => ((algebraMap ℝ C(H, ℝ) z (p x)) : ℂ)) ∈ smoothCoverAlgebra π
    simp only [Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    exact (smoothCoverAlgebra π).algebraMap_mem (z : ℂ)
  add_mem' {f g} hf hg := by
    change (fun x => ((f (p x) + g (p x) : ℝ) : ℂ)) ∈ smoothCoverAlgebra π
    simp only [Complex.ofReal_add]
    exact (smoothCoverAlgebra π).add_mem hf hg
  mul_mem' {f g} hf hg := by
    change (fun x => ((f (p x) * g (p x) : ℝ) : ℂ)) ∈ smoothCoverAlgebra π
    simp only [Complex.ofReal_mul]
    exact (smoothCoverAlgebra π).mul_mem hf hg

variable (hπ : IsFiniteCentralCovering π) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
include hπ hsmooth

/-- A sum over a fibre separates any two distinct points of the quotient. -/
theorem smoothMultipliers_separates (hp : IsQuotientMap p)
    (hκ : ∀ x y, p x = p y → ∃ a, x = κ a * y) (hk : ∀ a, p (κ a) = 1) :
    (smoothMultipliers π p).SeparatesPoints := by
  let := Fintype.ofFinite A
  intro u v huv
  obtain ⟨x, rfl⟩ := hp.surjective u
  obtain ⟨y, rfl⟩ := hp.surjective v
  have hn : x ∉ range (fun a => κ a * y) := by
    rintro ⟨a, rfl⟩
    exact huv (by simp only [map_mul, hk, one_mul])
  obtain ⟨b, hb, -, hpos, hbx, hbz⟩ := exists_smoothCoverAlgebra_avoid hπ hsmooth x
    (finite_range _) hn
  let w (z : E) := ∑ a, b (κ a * z)
  have hw : (fun z => (w z : ℂ)) ∈ smoothCoverAlgebra π := by
    have ht (a : A) : (fun z => (b (κ a * z) : ℂ)) ∈ smoothCoverAlgebra π :=
      (mem_smoothCoverAlgebra.mp hb).leftTranslate (κ a)
    have he : (fun z => (w z : ℂ)) = ∑ a, (fun z => (b (κ a * z) : ℂ)) := by
      ext1 z
      simp only [w, Complex.ofReal_sum, Finset.sum_apply]
    rw [he]
    exact (smoothCoverAlgebra π).sum_mem fun a _ => ht a
  have hwc : Continuous w := Complex.continuous_re.comp (mem_smoothCoverAlgebra.mp hw).1
  let g := w ∘ Function.surjInv hp.surjective
  have hg : g ∘ p = w := by
    funext z
    obtain ⟨a, ha⟩ := hκ _ z (Function.surjInv_eq hp.surjective (p z))
    change w _ = w z
    rw [ha]
    simpa only [w, Equiv.coe_mulRight, map_mul, mul_assoc] using
      Equiv.sum_comp (Equiv.mulRight a) (fun t => b (κ t * z))
  let f : C(H, ℝ) := ⟨g, hp.continuous_iff.mpr (hg.symm ▸ hwc : Continuous (g ∘ p))⟩
  have hf (z : E) : f (p z) = w z := congrFun hg z
  refine ⟨_, ⟨f, ?_, rfl⟩, ?_⟩
  · change (fun z => (f (p z) : ℂ)) ∈ smoothCoverAlgebra π
    simp_rw [hf]
    exact hw
  · change f (p x) ≠ f (p y)
    have hx : 0 < w x := Finset.sum_pos' (fun _ _ => hpos _)
      ⟨1, Finset.mem_univ _, by simpa using (hpos x).lt_of_ne hbx.symm⟩
    have hy : w y = 0 := Finset.sum_eq_zero fun a _ => hbz _ ⟨a, rfl⟩
    rw [hf, hf, hy]
    exact hx.ne'

/-- The character average of a test meeting just one point of the fibre is nonzero there. -/
theorem exists_smooth_nonzero (hi : Function.Injective κ) (ε : FaithfulCoefficientCharacter A)
    (x : E) : ∃ f : C_c(E, ℂ), (kpTraceAntiGenuine κ ε f ∧ IsCoverTestFunction π f) ∧ f x ≠ 0 := by
  let := Fintype.ofFinite A
  let s := (fun a => κ a * x) '' {a : A | a ≠ 1}
  have hn : x ∉ s := by
    rintro ⟨a, ha, he⟩
    exact ha (hi (mul_right_cancel (he.trans (by rw [map_one, one_mul] : x = κ 1 * x))))
  obtain ⟨b, hb, hc, -, hbx, hbz⟩ := exists_smoothCoverAlgebra_avoid hπ hsmooth x
    ((toFinite _).image _) hn
  let f : C_c(E, ℂ) := ⟨⟨_, (mem_smoothCoverAlgebra.mp hb).1⟩, hc.comp_left Complex.ofReal_zero⟩
  refine ⟨average κ ε f, ⟨antiGenuine_average κ ε f,
    kpTrace_test_of_smooth ?_ (average κ ε f).hasCompactSupport⟩, ?_⟩
  · have he : ⇑(average κ ε f) = ∑ a, (ε.val a : ℂ) • (fun z => f (κ a * z)) := by
      ext1 z
      simp only [average_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he, ← mem_smoothCoverAlgebra]
    refine (smoothCoverAlgebra π).sum_mem fun a _ => (smoothCoverAlgebra π).smul_mem ?_ _
    exact (mem_smoothCoverAlgebra.mp hb).leftTranslate (κ a)
  · rw [average_apply, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · simpa [f] using hbx
    · intro a _ ha
      have he : b (κ a * x) = 0 := hbz _ ⟨a, ha, rfl⟩
      simp [f, he]

/-- Smooth anti-genuine tests suffice for a subspace closed under dominated pointwise limits. -/
theorem mem_of_smooth (hp : IsQuotientMap p) (hi : Function.Injective κ)
    (hκ : ∀ x y, p x = p y → ∃ a, x = κ a * y) (hk : ∀ a, p (κ a) = 1)
    (N : Submodule ℂ C_c(E, ℂ)) (hlim : ClosedUnderDominatedLimits N)
    (hm : ∀ f : C_c(E, ℂ), kpTraceAntiGenuine κ ε f → IsCoverTestFunction π f → f ∈ N)
    {h : C_c(E, ℂ)} (hh : kpTraceAntiGenuine κ ε h) : h ∈ N := by
  let T := {f : C_c(E, ℂ) | kpTraceAntiGenuine κ ε f ∧ IsCoverTestFunction π f}
  refine hh.mem_of_multipliers hp hκ (T := T) (fun _ hf => hf.1)
    (exists_smooth_nonzero hπ hsmooth hi ε) N hlim
    (smoothMultipliers_separates hπ hsmooth hp hκ hk) ?_
  intro f hf g hg
  let m := g.comp (⟨p, hp.continuous⟩ : C(E, H)) • f
  refine hm m ?_ (kpTrace_test_of_smooth ?_ m.hasCompactSupport)
  · intro a x
    change g (p (κ a * x)) • f (κ a * x) = _ * (g (p x) • f x)
    rw [map_mul, hk, one_mul, hf.1, mul_smul_comm]
  · change IsSmoothFunction π (fun x => g (p x) • f x)
    simp only [Complex.real_smul]
    exact (smoothCoverAlgebra π).mul_mem hg (mem_smoothCoverAlgebra.mpr hf.2.1)

end Langlands.KazhdanPatterson.kpTraceAntiGenuine
