import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceFamily

/-! # Construction of the test families by pulling back closed spans -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
namespace SliceFamily

private theorem dense_pullback {E B : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (L : E →ₗ[ℂ] B)
    (W : Set E) (M : Submodule ℂ E) (hW : W ⊆ M)
    (hM : ∀ x ∈ M, L x ∈ ((Submodule.span ℂ W).map L).topologicalClosure) :
    letI := SeminormedAddCommGroup.induced M B (L.comp M.subtype)
    Dense (Submodule.span ℂ (M.subtype ⁻¹' (W \ {0})) : Set M) := by
  let := SeminormedAddCommGroup.induced M B (L.comp M.subtype)
  have hs : W \ {0} ⊆ Set.range M.subtype := fun x hx => ⟨⟨x, hW hx.1⟩, rfl⟩
  have hm : (Submodule.span ℂ (M.subtype ⁻¹' (W \ {0}))).map M.subtype =
      Submodule.span ℂ W := by
    rw [Submodule.map_span, Set.image_preimage_eq_of_subset hs, Submodule.span_sdiff_singleton_zero]
  intro x
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨_, ⟨y, hy, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hM x.val x.property) ε hε
  rw [← hm] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz, hdist⟩

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {σ : Symmetries F X.G} {V₀ : Finset (FinitePlace F)}

private structure Index (X : HeckeStage F) (σ : Symmetries F X.G) (V₀ : Finset (FinitePlace F)) where
  S : Finset (FinitePlace F)
  h : X.V ⊆ S
  large : V₀ ⊆ S
  v : ∀ p : FinitePlace F, X.D.localTests σ (.inr p)
  d : X.D.Bound

private instance : Nonempty (Index X σ V₀) :=
  ⟨⟨X.V ∪ V₀, Finset.subset_union_left, Finset.subset_union_right, 0,
    ⟨⊥, inferInstance, X.D.Kf, le_rfl⟩⟩⟩

private def Index.pieces (j : Index X σ V₀) :=
  separatedAt X.D σ j.d (finiteWeight X σ j.S j.v)

private def Index.bounded (j : Index X σ V₀) : Submodule ℂ (X.D.symmetric σ) where
  carrier := {f | f.val ∈ X.Level j.S ∧ X.D.HasBound j.d f.val}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => Submodule.zero_mem _,
    fun _ => Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, fl, fr, fi, fj⟩ ⟨hg, gl, gr, gi, gj⟩
    refine ⟨Submodule.add_mem _ hf hg, fun x => j.d.coeff.add_mem (fl x) (gl x),
      fun x => j.d.coeff.add_mem (fr x) (gr x), ?_, ?_⟩
    · exact fun k hk x => congrArg₂ (· + ·) (fi k hk x) (gi k hk x)
    · exact fun k hk x => congrArg₂ (· + ·) (fj k hk x) (gj k hk x)
  smul_mem' := by
    rintro a f ⟨hf, fl, fr, fi, fj⟩
    exact ⟨Submodule.smul_mem _ a hf, fun x => j.d.coeff.smul_mem a (fl x),
      fun x => j.d.coeff.smul_mem a (fr x), fun k hk x => congrArg (a • ·) (fi k hk x),
      fun k hk x => congrArg (a • ·) (fj k hk x)⟩

variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
local notation "B" => Lp ℂ 1 (Measure.haar : Measure (AdelicGroupPoints F X.G))

private theorem toL1 (D : HeckeDiscrete X) (s : Symmetries F X.G) :
    ∃ L : X.D.symmetric s →ₗ[ℂ] B, ∀ f, ‖L f‖ = (∫ x, ‖f.val x‖ ∂Measure.haar) := by
  have hi (f : X.D.symmetric s) : MemLp f.val 1 Measure.haar :=
    memLp_one_iff_integrable.mpr (D.test ⟨_, f.property.1⟩)
  refine ⟨{ toFun := fun f => (hi f).toLp f.val
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }, ?_⟩
  intro f
  change ‖(hi f).toLp f.val‖ = _
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm (hi f).aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm (hi f).aestronglyMeasurable]

private theorem finiteSeparated (D : HeckeDiscrete X) (p : FinitePlace F) : X.D.Separated (.inr p) := by
  have e (z : X.D.X) : z.val = 1 := Subgroup.mem_bot.mp ((show X.D.X ≤ ⊥ by rw [D.central]) z.property)
  constructor
  · intro z w; simp [splice, awayPart, e z, e w]
  · intro x y; rw [D.ordinary]; rfl

end SliceFamily

open SliceFamily in
theorem sliceFamily : SliceFamilyStatement := by
  intro h0 h1 h2 hp hi hb hlevel hfin hprod hl hr F _ _ X _ _ D σ hk hc V₀
  have hs := hlevel h0 h1 h2 hp hi hb D σ hk
  obtain ⟨L, hL⟩ := toL1 D σ
  let M := fun j : Index X σ V₀ => j.bounded ⊓
    (((Submodule.span ℂ j.pieces).map L).topologicalClosure.comap L)
  let add := fun j : Index X σ V₀ =>
    SeminormedAddCommGroup.induced (M j) _ (L.comp (M j).subtype)
  let normed := fun j : Index X σ V₀ =>
    NormedSpace.induced ℂ (M j) _ (L.comp (M j).subtype)
  refine ⟨{ J := Index X σ V₀
            V := fun j => M j
            add := add
            normed := normed
            S := Index.S
            admissible := Index.h
            large := Index.large
            d := Index.d
            v := Index.v
            test := fun j => (M j).subtype
            level := fun j => ((X.D.symmetric σ).subtype.comp (M j).subtype).codRestrict
              (X.Level j.S) (fun b => b.property.1.1)
            W := fun j => (M j).subtype ⁻¹' (j.pieces \ {0})
            same := fun _ _ => rfl
            bound := fun _ b => b.property.1.2
            norm := fun _ b => (hL b.val).symm
            separated := fun _ _ h => ⟨h.2, h.1⟩
            dense := ?_
            span := ?_ }⟩
  · intro j
    refine dense_pullback L j.pieces (M j) ?_ (fun _ hx => hx.2)
    intro x hx
    refine ⟨⟨(hs j.S j.v).1 j.d x hx, hx.1⟩, ?_⟩
    exact Submodule.le_topologicalClosure _ ⟨x, Submodule.subset_span hx, rfl⟩
  · apply top_unique
    intro f _
    have hz (z : X.D.X) : ofInfinite F X.G (infinite F X.G z.val) ∈ X.D.X := by
      have e : z.val = 1 := Subgroup.mem_bot.mp ((show X.D.X ≤ ⊥ by rw [D.central]) z.property)
      rw [e, map_one, map_one]; exact X.D.X.one_mem
    obtain ⟨T, hT⟩ := hr hp hfin hprod hl X.D σ X.U.K X.levels hc hz (finiteSeparated D) f
    let S := T ∪ (X.V ∪ V₀)
    refine Submodule.span_mono ?_ (hT S Finset.subset_union_left)
    rintro x ⟨u, v, e⟩
    obtain ⟨hx, d, hd, ha⟩ := (hs S v).2 x ⟨u, e⟩
    let j : Index X σ V₀ := ⟨S, Finset.subset_union_left.trans Finset.subset_union_right,
      Finset.subset_union_right.trans Finset.subset_union_right, v, d⟩
    refine ⟨j, ⟨x, ⟨hx, hd⟩, ?_⟩, rfl⟩
    change L x ∈ ((Submodule.span ℂ j.pieces).map L).topologicalClosure
    refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
    obtain ⟨y, hy, err⟩ := ha ε hε
    refine ⟨L y, ⟨y, hy, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← map_sub, hL]
    exact err

end Langlands.Endoscopy.GlobalPacket.Exhaustion
