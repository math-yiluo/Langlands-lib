import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Langlands.Representation.Smooth.CompactCompletionAction
import Langlands.Representation.Jacquet.BlockCompressionProof
import Langlands.Representation.CompactCoefficient.SemisimplicityProof
import Langlands.Representation.OrbitSpan
import Langlands.LinearAlgebra.FiniteRankTrace

/-!
# Finite-rank blocks for compact subgroup averages
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice

variable {X R : Type*} [Ring R]

/-- An ordered family of idempotents. Earlier neighbours commute with one another and
with the current idempotent. Their images account for overlaps with earlier terms. -/
structure Splitting (X R : Type*) [Ring R] where
  e : X → R
  idempotent (x : X) : e x * e x = e x
  before : X → X → Prop
  wf : WellFounded before
  total {x y : X} : x ≠ y → before x y ∨ before y x
  earlier : X → List X
  lt {x z : X} : z ∈ earlier x → before z x
  comm {x z : X} : z ∈ earlier x → Commute (e x) (e z)
  pair {x z w : X} : z ∈ earlier x → w ∈ earlier x → Commute (e z) (e w)
  overlap {x y : X} : before y x → ∃ z ∈ earlier x,
    e x * e z * e y = e x * e y ∧ e y * e z * e x = e y * e x

namespace Splitting
variable (S : Splitting X R)

def remove (l : List X) : R := (l.map fun z => 1 - S.e z).prod

def block (x : X) : R := S.e x * S.remove (S.earlier x)

theorem remove_comm (l : List X) {u : R} (h : ∀ z ∈ l, Commute u (S.e z)) :
    Commute u (S.remove l) := by
  apply Commute.list_prod_right
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  exact (Commute.one_right _).sub_right (h z hz)

private theorem remove_kills {x z : X} (l : List X) (hl : l ⊆ S.earlier x) (hz : z ∈ l) :
    S.e z * S.remove l = 0 := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    have he : S.remove (a :: l) = (1 - S.e a) * S.remove l := by simp [remove]
    rw [he, ← mul_assoc]
    have h := (Commute.one_right (S.e z)).sub_right (S.pair (hl hz) (hl List.mem_cons_self))
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [mul_sub, mul_one, S.idempotent, sub_self, zero_mul]
    · rw [h.eq, mul_assoc, ih (fun _ hw => hl (List.mem_cons_of_mem _ hw)) hz, mul_zero]

theorem block_eq (x : X) : S.block x = S.remove (S.earlier x) * S.e x :=
  (S.remove_comm _ fun _ h => S.comm h).eq

theorem block_right (x : X) : S.block x * S.e x = S.block x := by
  rw [S.block_eq, mul_assoc, S.idempotent]

theorem block_left (x : X) : S.e x * S.block x = S.block x := by
  rw [block, ← mul_assoc, S.idempotent]

theorem kill_left {x z : X} (hz : z ∈ S.earlier x) : S.e z * S.block x = 0 := by
  rw [S.block_eq, ← mul_assoc, S.remove_kills _ (List.Subset.refl (S.earlier x)) hz, zero_mul]

theorem kill_right {x z : X} (hz : z ∈ S.earlier x) : S.block x * S.e z = 0 := by
  rw [block, mul_assoc, ← (S.remove_comm _ fun _ h => S.pair hz h).eq,
    S.remove_kills _ (List.Subset.refl (S.earlier x)) hz, mul_zero]

private theorem remove_absorbs {A : R} (l : List X) (h : ∀ z ∈ l, A * S.e z = 0) :
    A * S.remove l = A := by
  induction l with
  | nil => simp [remove]
  | cons a l ih =>
    have he : S.remove (a :: l) = (1 - S.e a) * S.remove l := by simp [remove]
    rw [he, ← mul_assoc, mul_sub, mul_one, h a List.mem_cons_self, sub_zero,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem block_idempotent (x : X) : S.block x * S.block x = S.block x := by
  conv_lhs => rhs; rw [block]
  rw [← mul_assoc, S.block_right, S.remove_absorbs _ (fun _ hz => S.kill_right hz)]

theorem right_cut {x z : X} (hz : z ∈ S.earlier x) {u : R}
    (hu : S.e x * S.e z * u = S.e x * u) : S.block x * u = 0 := by
  calc
    _ = S.block x * (S.e x * u) := by rw [← mul_assoc, S.block_right]
    _ = 0 := by rw [← hu, ← mul_assoc, ← mul_assoc, S.block_right, S.kill_right hz, zero_mul]

theorem left_cut {x z : X} (hz : z ∈ S.earlier x) {u : R}
    (hu : u * S.e z * S.e x = u * S.e x) : u * S.block x = 0 := by
  calc
    _ = u * S.e x * S.block x := by rw [mul_assoc, S.block_left]
    _ = 0 := by rw [← hu, mul_assoc, S.block_left, mul_assoc, S.kill_left hz, mul_zero]

theorem orthogonal {x y : X} (hne : x ≠ y) : S.block x * S.block y = 0 := by
  rcases S.total hne with h | h
  · obtain ⟨z, hz, _, he⟩ := S.overlap h
    rw [S.block_eq x, mul_assoc, S.left_cut hz he, mul_zero]
  · obtain ⟨z, hz, he, _⟩ := S.overlap h
    conv_lhs => rhs; rw [block]
    rw [← mul_assoc, S.right_cut hz he, zero_mul]

theorem ext_zero {A : R} (h : ∀ x, A * S.block x = 0) (x : X) : A * S.e x = 0 := by
  induction x using S.wf.induction with
  | h x ih =>
    have hx := h x
    rw [S.block_eq, ← mul_assoc, S.remove_absorbs _ (fun z hz => ih z (S.lt hz))] at hx
    exact hx

/-- A finite sum of blocks is the identity on the image of an operator with
vanishing components outside the finite set. -/
theorem sum_blocks {u : R} {s : Finset X} (hu : ∀ x ∉ s, S.block x * u = 0)
    (hgen : ∀ a : R, (∀ x, S.e x * a = 0) → a = 0) :
    ∑ x ∈ s, S.block x * u = u := by
  have h : ∀ x, S.block x * (u - ∑ y ∈ s, S.block y * u) = 0 := by
    intro x
    rw [mul_sub, Finset.mul_sum]
    by_cases hx : x ∈ s
    · rw [Finset.sum_eq_single_of_mem x hx, ← mul_assoc, S.block_idempotent, sub_self]
      intro y _ hne
      rw [← mul_assoc, S.orthogonal hne.symm, zero_mul]
    · rw [hu x hx, Finset.sum_eq_zero, sub_zero]
      intro y hy
      rw [← mul_assoc, S.orthogonal (show x ≠ y from fun e => hx (e ▸ hy)), zero_mul]
  let A := u - ∑ y ∈ s, S.block y * u
  have he : ∀ x, S.e x * A = 0 := by
    intro x
    induction x using S.wf.induction with
    | h x ih =>
      have hr (l : List X) (hl : l ⊆ S.earlier x) : S.remove l * A = A := by
        induction l with
        | nil => simp [remove]
        | cons z l il =>
          have hz : S.remove (z :: l) = (1 - S.e z) * S.remove l := by simp [remove]
          rw [hz, mul_assoc, il (fun _ hw => hl (List.mem_cons_of_mem z hw)), sub_mul, one_mul,
            ih z (S.lt (hl List.mem_cons_self)), sub_zero]
      have hx : S.block x * A = 0 := h x
      rw [block, mul_assoc, hr _ (List.Subset.refl _)] at hx
      exact hx
  exact (sub_eq_zero.mp (hgen A (by
    intro x
    -- An operator with zero image in every vertex space vanishes if the
    -- vertex idempotents separate vectors.
    exact he x))).symm

end Splitting
end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange

variable {X G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]

/-- Trace of one diagonal block. -/
def blockTrace (P : finiteRankEnd V) (T : Module.End ℂ V) : ℂ :=
  FiniteRankEnd.trace ⟨P.val * T, P.property.comp_right T⟩

theorem blockTrace_eq (P : finiteRankEnd V) (T : Module.End ℂ V) :
    blockTrace P T = LinearMap.trace ℂ P.val.range
      (P.val.rangeRestrict.comp (T.comp P.val.range.subtype)) := by
  exact FiniteRankEnd.trace_eq_of_factorization _ (P.val.rangeRestrict.comp T)
    P.val.range.subtype rfl

theorem blockTrace_zero (P : finiteRankEnd V) (T : Module.End ℂ V)
    (h : P.val * T * P.val = 0) : blockTrace P T = 0 := by
  rw [blockTrace_eq]
  refine (congrArg (LinearMap.trace ℂ P.val.range) ?_).trans (map_zero _)
  ext ⟨_, v, rfl⟩
  exact DFunLike.congr_fun h v

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem blockTrace_integrated (P : finiteRankEnd V) (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V) (f : SchwartzBruhat G) :
    blockTrace P (Hecke.integratedAction μ ρ hρ.1 f ∘ₗ A) =
      ∫ g, f g * blockTrace P (ρ g ∘ₗ A) ∂μ := by
  let b := Module.finBasis ℂ P.val.range
  let c (i : Fin (Module.finrank ℂ P.val.range)) : Module.Dual ℂ V :=
    (b.coord i).comp P.val.rangeRestrict
  have he (T : Module.End ℂ V) : blockTrace P (T ∘ₗ A) = ∑ i, c i (T (A (b i))) := by
    rw [blockTrace_eq, LinearMap.trace_eq_matrix_trace ℂ b]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
    rfl
  simp_rw [he, Hecke.integratedAction_dual, Finset.mul_sum]
  rw [integral_finsetSum]
  intro i _
  exact (f.continuous.mul ((Hecke.orbitMap_locallyConstant ρ (hρ.1 (A (b i)))).comp
    (c i)).continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

theorem Splitting.trace_formula (S : Splitting X (Module.End ℂ V))
    (hr : ∀ x, S.e x ∈ finiteRankEnd V)
    (hsep : ∀ a : Module.End ℂ V, (∀ x, S.e x * a = 0) → a = 0)
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (A : Module.End ℂ V) (f : SchwartzBruhat G) (s : Finset X)
    (hu : ∀ x ∉ s, S.block x * (Hecke.integratedAction μ ρ hρ.1 f ∘ₗ A) = 0) :
    twistedDistribution μ ρ hρ A f = ∑ x ∈ s, ∫ g, f g *
      blockTrace ⟨S.block x, (hr x).comp_right (S.remove (S.earlier x))⟩ (ρ g ∘ₗ A) ∂μ := by
  simp_rw [← blockTrace_integrated _ μ ρ hρ]
  unfold blockTrace
  rw [twistedDistribution_apply, ← map_sum]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact (S.sum_blocks hu hsep).symm

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open HarishChandraSchwartz

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- The projection onto vectors fixed by a compact open subgroup. -/
def avg (U : CompactOpenSubgroup G) : Module.End ℂ V := Compact.averageMap ρ hρ.1 U.1 U.2

theorem avg_finite (U : CompactOpenSubgroup G) : avg ρ hρ U ∈ finiteRankEnd V := by
  have := hρ.2 U.1
  apply (mem_finiteRankEnd_iff _).mpr
  apply Submodule.finiteDimensional_of_le (S₂ := fixedVectors ρ U.1.toSubgroup)
  rintro _ ⟨v, rfl⟩
  exact Compact.averageMap_mem_fixedVectors ρ hρ.1 U.1 U.2 v

theorem avg_right (U : CompactOpenSubgroup G) {g : G} (hg : g ∈ U.1) :
    avg ρ hρ U * ρ g = avg ρ hρ U := by
  ext v
  exact CompactCoefficientSemisimplicity.averageMap_apply_rho ρ hρ.1 U.1 U.2 ⟨g, hg⟩ v

theorem avg_left (U : CompactOpenSubgroup G) {g : G} (hg : g ∈ U.1) :
    ρ g * avg ρ hρ U = avg ρ hρ U := by
  ext v
  exact Compact.averageMap_mem_fixedVectors ρ hρ.1 U.1 U.2 v ⟨g, hg⟩

theorem avg_idem (U : CompactOpenSubgroup G) : avg ρ hρ U * avg ρ hρ U = avg ρ hρ U := by
  ext v
  exact Compact.averageMap_id ρ hρ.1 U.1 U.2 _
    (Compact.averageMap_mem_fixedVectors ρ hρ.1 U.1 U.2 v)

theorem avg_conj (U : CompactOpenSubgroup G) (g : G) :
    avg ρ hρ (U.conj g) * ρ g = ρ g * avg ρ hρ U := by
  ext v
  simpa only [Module.End.mul_apply, avg, CompactOpenSubgroup.conj_mul, inv_mul_cancel,
    CompactOpenSubgroup.conj_one] using
    CompactCompletion.averageMap_translate ρ hρ.1 g (U.conj g) v

theorem avg_comm (U W : CompactOpenSubgroup G) (hn : ∀ g ∈ U.1, W.conj g = W) :
    Commute (avg ρ hρ U) (avg ρ hρ W) := by
  have h (g : G) (hg : g ∈ U.1) : avg ρ hρ W * ρ g = ρ g * avg ρ hρ W := by
    simpa only [hn g hg] using avg_conj ρ hρ W g
  have he : avg ρ hρ U * (avg ρ hρ W * avg ρ hρ U) = avg ρ hρ W * avg ρ hρ U := by
    ext v
    apply Compact.averageMap_id ρ hρ.1 U.1 U.2
    intro g
    have H : ρ g.val * (avg ρ hρ W * avg ρ hρ U) = avg ρ hρ W * avg ρ hρ U := by
      rw [← mul_assoc, ← h _ g.property, mul_assoc, avg_left ρ hρ U g.property]
    exact DFunLike.congr_fun H v
  change avg ρ hρ U * avg ρ hρ W = _
  rw [← he, ← mul_assoc]
  symm
  ext v
  apply Jacquet.map_averageMap_of_forall_eq ρ hρ.1 U.1 U.2 (avg ρ hρ U * avg ρ hρ W) v
  intro g
  have H : avg ρ hρ U * avg ρ hρ W * ρ g.val = avg ρ hρ U * avg ρ hρ W := by
    rw [mul_assoc, h _ g.property, ← mul_assoc, avg_right ρ hρ U g.property]
  exact DFunLike.congr_fun H v

theorem avg_between (U Z W : CompactOpenSubgroup G)
    (hf : ∀ z ∈ Z.1, ∃ u ∈ U.1, ∃ w ∈ W.1, z = u * w) :
    avg ρ hρ U * avg ρ hρ Z * avg ρ hρ W = avg ρ hρ U * avg ρ hρ W := by
  ext v
  change avg ρ hρ U (avg ρ hρ Z (avg ρ hρ W v)) = _
  apply Jacquet.map_averageMap_of_forall_eq ρ hρ.1 Z.1 Z.2
  intro z
  obtain ⟨u, hu, w, hw, he⟩ := hf _ z.property
  have H : avg ρ hρ U * ρ z.val * avg ρ hρ W = avg ρ hρ U * avg ρ hρ W := by
    rw [he, map_mul, ← mul_assoc, avg_right ρ hρ U hu, mul_assoc, avg_left ρ hρ W hw]
  exact DFunLike.congr_fun H v

theorem avg_separates (hi : ρ.IsIrreducible) (U : CompactOpenSubgroup G)
    (hu : avg ρ hρ U ≠ 0) {v : V} (hv : ∀ g, avg ρ hρ (U.conj g) v = 0) : v = 0 := by
  by_contra hn
  apply hu
  apply LinearMap.ker_eq_top.mp
  rw [← top_le_iff, ← span_range_orbit_eq_top hi hn, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  change avg ρ hρ U (ρ g v) = 0
  unfold avg
  rw [CompactCompletion.averageMap_translate, show Compact.averageMap ρ hρ.1
    (U.conj g⁻¹).1 (U.conj g⁻¹).2 v = 0 from hv _, map_zero]

end Langlands.Shimura.ClozelPadicPlace.Lattice
