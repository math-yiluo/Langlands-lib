import Langlands.Endoscopy.Weighted.OrbitalSupport
import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.Endoscopy.SimultaneousTransfer.SourcePatching
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.Stabilization.Ordinary.Local.ShalikaCoordinates

/-! # Gluing locally orbital data and the local maps of Arthur's Proposition 3.1 -/

noncomputable section
open Filter Topology Set
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v s w j

namespace Langlands.Stabilization.Geometric

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}

/-- Cutting a presented class by the inverse image of a clopen set of classes. -/
theorem exists_orbitalCut (P : OrbitalSpace A p) {W : Set Y} (hW : IsClopen W) (x : A.Q) :
    ∃ z : A.Q, ∀ i, (p i ∈ W → A.eval i z = A.eval i x) ∧ (p i ∉ W → A.eval i z = 0) := by
  obtain ⟨f, rfl⟩ := P.onto x
  have hV : IsClopen (P.π ⁻¹' W) := hW.preimage P.cont
  let g := Whittaker.BruhatCompatibleSupport.clopenCutoff hV f
  refine ⟨P.test g, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 := P.fiber i (g - f) (fun y hy => by
      change g y - f y = 0
      rw [Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_mem hV f
        (show y ∈ P.π ⁻¹' W by rw [mem_preimage, hy]; exact h), sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at h0
  · exact P.fiber i g (fun y hy =>
      Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_notMem hV f
        (show y ∉ P.π ⁻¹' W by rw [mem_preimage, hy]; exact h))

/-- The linear cutoff of the orbital quotient by a clopen set of classes. -/
def orbitalCut (P : OrbitalSpace A p) {W : Set Y} (hW : IsClopen W) : A.Q →ₗ[ℂ] A.Q where
  toFun x := (exists_orbitalCut P hW x).choose
  map_add' x y := (orbitalQuotient A).2 _ _ fun i => by
    rw [map_add]
    by_cases h : p i ∈ W
    · rw [((exists_orbitalCut P hW (x + y)).choose_spec i).1 h,
        ((exists_orbitalCut P hW x).choose_spec i).1 h,
        ((exists_orbitalCut P hW y).choose_spec i).1 h, map_add]
    · rw [((exists_orbitalCut P hW (x + y)).choose_spec i).2 h,
        ((exists_orbitalCut P hW x).choose_spec i).2 h,
        ((exists_orbitalCut P hW y).choose_spec i).2 h, add_zero]
  map_smul' a x := (orbitalQuotient A).2 _ _ fun i => by
    rw [RingHom.id_apply, map_smul]
    by_cases h : p i ∈ W
    · rw [((exists_orbitalCut P hW (a • x)).choose_spec i).1 h,
        ((exists_orbitalCut P hW x).choose_spec i).1 h, map_smul]
    · rw [((exists_orbitalCut P hW (a • x)).choose_spec i).2 h,
        ((exists_orbitalCut P hW x).choose_spec i).2 h, smul_zero]

theorem eval_orbitalCut (P : OrbitalSpace A p) {W : Set Y} (hW : IsClopen W) (x : A.Q)
    (i : A.Index) [Decidable (p i ∈ W)] :
    A.eval i (orbitalCut P hW x) = if p i ∈ W then A.eval i x else 0 := by
  split_ifs with h
  · exact ((exists_orbitalCut P hW x).choose_spec i).1 h
  · exact ((exists_orbitalCut P hW x).choose_spec i).2 h

/-- Regular data with compact support in the class space that agree near every
class with the evaluations of some class are the evaluations of a unique class. -/
theorem glue [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (P : OrbitalSpace A p) (φ : A.Index → ℂ)
    (support : ∃ K : Set Y, IsCompact K ∧ ∀ i, φ i ≠ 0 → p i ∈ K)
    (near : ∀ c : Y, ∃ e : A.Q, ∀ᶠ i in classFilter p c, A.eval i e = φ i) :
    ∃! e : A.Q, ∀ i, A.eval i e = φ i := by
  obtain ⟨e, he⟩ := glueEvaluations p A.eval (fun {_} h x => orbitalCut P h x)
    (fun h x i _ => eval_orbitalCut P h x i) φ support (fun c => by
      obtain ⟨e, he⟩ := near c
      rw [classFilter, Filter.eventually_comap] at he
      obtain ⟨t, ht, hto, hct⟩ := eventually_nhds_iff.mp he
      exact ⟨t, hct, hto, e, fun i hi => ht _ hi i rfl⟩)
  exact ⟨e, he, fun e' he' => (orbitalQuotient A).2 _ _ fun i => (he' i).trans (he i).symm⟩

/-- The value of a germ representative at a regular index, as an element of the local dual. -/
def germAt {L : Filter A.Index} {g : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A L g) (i : A.Index) :
    geometricAt A L :=
  ⟨g (A.eval i), hg.1 ⟨A.eval i, rfl⟩⟩

/-- Local duals only see the germ of the regular evaluations. -/
theorem geometricAt_apply_eq {L : Filter A.Index} (τ : geometricAt A L) {e e' : A.Q}
    (h : ∀ᶠ i in L, A.eval i e = A.eval i e') : τ.1 e = τ.1 e' := by
  have hm : e - e' ∈ vanishing A L := h.mono fun i hi => by rw [map_sub, hi, sub_self]
  have := (Submodule.mem_dualAnnihilator _).mp τ.2 _ hm
  rwa [map_sub, sub_eq_zero] at this

/-- Every linear form on a finite-dimensional local dual is evaluation at a class,
and that class has the corresponding germ near the class. -/
theorem exists_localRepresentative {L : Filter A.Index} [FiniteDimensional ℂ (LocalTests A L)]
    {g : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A L g) (δ : geometricAt A L →ₗ[ℂ] ℂ) :
    ∃ e : A.Q, (∀ τ : geometricAt A L, τ.1 e = δ τ) ∧
      ∀ᶠ i in L, A.eval i e = δ (germAt hg i) := by
  let W := vanishing A L
  let Ψ : Module.Dual ℂ (Module.Dual ℂ (A.Q ⧸ W)) :=
    δ ∘ₗ (Submodule.dualQuotEquivDualAnnihilator W).toLinearMap
  obtain ⟨e, he⟩ := Submodule.mkQ_surjective W ((Module.evalEquiv ℂ (A.Q ⧸ W)).symm Ψ)
  have hval : ∀ τ : geometricAt A L, τ.1 e = δ τ := by
    intro τ
    obtain ⟨φ, rfl⟩ := (Submodule.dualQuotEquivDualAnnihilator W).surjective τ
    change φ (W.mkQ e) = _
    rw [he, Module.apply_evalEquiv_symm_apply]
    rfl
  refine ⟨e, hval, ?_⟩
  filter_upwards [hg.2 e] with i hi
  rw [← hi]
  exact hval (germAt hg i)

/-- The construction in Arthur, *A stable trace formula III*, proof of Proposition 3.1
and Corollary 3.2. Here `Φ f` is the regular difference and `κ f` the regular values of
the almost compact correction. -/
theorem epsilon_construction [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (P : OrbitalSpace A p) (hfin : ∀ c, FiniteDimensional ℂ (LocalTests A (classFilter p c)))
    (g : Y → Dist A →ₗ[ℂ] Dist A) (hg : ∀ c, IsGerm A (classFilter p c) (g c))
    {H : Type w} [AddCommGroup H] [Module ℂ H] (Φ κ : H →ₗ[ℂ] (A.Index → ℂ))
    (δ : ∀ c, H → geometricAt A (classFilter p c) →ₗ[ℂ] ℂ)
    (expansion : ∀ f c, ∀ᶠ i in classFilter p c, Φ f i = δ c f (germAt (hg c) i))
    (compact : ∀ f c, ∃ e : A.Q, ∀ᶠ i in classFilter p c, A.eval i e = κ f i)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ i, Φ f i + κ f i ≠ 0 → p i ∈ K) :
    (∃! cε : H →ₗ[ℂ] A.Q, ∀ f i, A.eval i (cε f) = Φ f i + κ f i) ∧
    ∀ f c (e : A.Q), (∀ᶠ i in classFilter p c, A.eval i e = Φ f i) →
      ∀ τ : geometricAt A (classFilter p c), τ.1 e = δ c f τ := by
  have local_rep : ∀ f c, ∃ e : A.Q, (∀ τ : geometricAt A (classFilter p c), τ.1 e = δ c f τ) ∧
      ∀ᶠ i in classFilter p c, A.eval i e = Φ f i := by
    intro f c
    have := hfin c
    obtain ⟨e, hτ, he⟩ := exists_localRepresentative (hg c) (δ c f)
    exact ⟨e, hτ, (he.and (expansion f c)).mono fun i hi => hi.1.trans hi.2.symm⟩
  have hglue : ∀ f, ∃! e : A.Q, ∀ i, A.eval i e = Φ f i + κ f i := by
    intro f
    refine glue P _ (bounded f) fun c => ?_
    obtain ⟨e₁, -, h₁⟩ := local_rep f c
    obtain ⟨e₂, h₂⟩ := compact f c
    exact ⟨e₁ + e₂, (h₁.and h₂).mono fun i hi => by rw [map_add, hi.1, hi.2]⟩
  refine ⟨?_, ?_⟩
  · let cε : H →ₗ[ℂ] A.Q :=
      { toFun := fun f => (hglue f).exists.choose
        map_add' := fun f f' => (orbitalQuotient A).2 _ _ fun i => by
          rw [(hglue (f + f')).exists.choose_spec i, map_add (A.eval i),
            (hglue f).exists.choose_spec i, (hglue f').exists.choose_spec i,
            map_add Φ, map_add κ, Pi.add_apply, Pi.add_apply]
          ring
        map_smul' := fun a f => (orbitalQuotient A).2 _ _ fun i => by
          rw [(hglue (a • f)).exists.choose_spec i, RingHom.id_apply, map_smul (A.eval i),
            (hglue f).exists.choose_spec i, map_smul Φ, map_smul κ]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring }
    refine ⟨cε, fun f i => (hglue f).exists.choose_spec i, fun cε' h => ?_⟩
    ext f
    exact (orbitalQuotient A).2 _ _ fun i => (h f i).trans
      ((hglue f).exists.choose_spec i).symm
  · intro f c e he τ
    obtain ⟨e', hτ, he'⟩ := local_rep f c
    rw [geometricAt_apply_eq τ ((he.and he').mono fun i hi => hi.1.trans hi.2.symm), hτ]

/-- The Shalika expansion of a linear form on the local dual in a finite basis. -/
theorem apply_germAt_eq_sum {L : Filter A.Index} {J : Type j} [Fintype J]
    (b : Module.Basis J ℂ (geometricAt A L)) {g : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A L g)
    (δ : geometricAt A L →ₗ[ℂ] ℂ) (i : A.Index) :
    δ (germAt hg i) = ∑ k, Ordinary.Local.shalikaCoord b hg i k * δ (b k) := by
  conv_lhs => rw [← b.sum_repr (germAt hg i)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

end Langlands.Stabilization.Geometric
