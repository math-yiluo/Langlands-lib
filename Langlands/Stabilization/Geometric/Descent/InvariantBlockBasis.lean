import Langlands.Stabilization.Geometric.DistributionBasis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Assembling invariant bases from semisimple blocks -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

theorem GeometricTests.supportedOver_span {L : Set (T.space →ₗ[ℂ] ℂ)}
    {s : ζ.SS S} (h : ∀ a ∈ L, T.SupportedOver a s)
    {b : T.space →ₗ[ℂ] ℂ} (hb : b ∈ Submodule.span ℂ L) : T.SupportedOver b s := by
  induction hb using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨∅, Set.finite_empty, by simp, fun _ _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨U, hU, hs, hu⟩ := ha
    obtain ⟨V, hV, ht, hv⟩ := hb
    refine ⟨U ∪ V, hU.union hV, fun c hc => hc.elim (hs c) (ht c), fun f hf => ?_⟩
    rw [Set.sUnion_union, Set.disjoint_union_right] at hf
    rw [LinearMap.add_apply, hu f hf.1, hv f hf.2, add_zero]
  | smul z b _ hb =>
    obtain ⟨V, hV, ht, hv⟩ := hb
    exact ⟨V, hV, ht, fun f hf => by rw [LinearMap.smul_apply, hv f hf, smul_zero]⟩

namespace DistributionBasis

variable (D : DistributionBasis ζ S T)

def partForm (p : ζ.Part S) (i : D.gamma p) : T.space →ₗ[ℂ] ℂ :=
  D.invariant ⟨p,i⟩

def blockLabels (p : ζ.Part S) (c : ζ.SS S) : Set (D.gamma p) :=
  {i | D.semisimple ⟨p,i⟩ = c}

/-- The original distribution subspace of an individual semisimple class. -/
def blockSpace (p : ζ.Part S) (c : ζ.SS S) : Submodule ℂ (T.space →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ (D.partForm p '' D.blockLabels p c)

theorem independent_partForm (p : ζ.Part S) : LinearIndependent ℂ (D.partForm p) :=
  (D.A p).linearIndependent.map' (D.U p).subtype (Submodule.ker_subtype _)

theorem span_partForm (p : ζ.Part S) : Submodule.span ℂ (Set.range (D.partForm p)) = D.U p := by
  change Submodule.span ℂ (Set.range ((D.U p).subtype ∘ D.A p)) = _
  rw [Set.range_comp, ← Submodule.map_span, (D.A p).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem block_supported {p : ζ.Part S} {c : ζ.SS S} {b : T.space →ₗ[ℂ] ℂ}
    (hb : b ∈ D.blockSpace p c) : T.SupportedOver b c := by
  refine GeometricTests.supportedOver_span ?_ hb
  rintro _ ⟨i, hi, rfl⟩
  rw [← show D.semisimple ⟨p,i⟩ = c from hi]
  exact D.supported ⟨p,i⟩

theorem disjoint_blocks (p : ζ.Part S) (c : ζ.SS S) (L : Set (ζ.SS S)) (hc : c ∉ L) :
    Disjoint (D.blockSpace p c) (⨆ t ∈ L, D.blockSpace p t) := by
  have hd : Disjoint (D.blockLabels p c) {i : D.gamma p | D.semisimple ⟨p,i⟩ ∈ L} := by
    refine Set.disjoint_left.mpr fun i hi ht => hc ?_
    rw [← show D.semisimple ⟨p,i⟩ = c from hi]
    exact ht
  apply ((D.independent_partForm p).disjoint_span_image hd).mono_right
  refine iSup₂_le fun t ht => Submodule.span_mono (Set.image_mono ?_)
  intro i hi
  change D.semisimple ⟨p,i⟩ ∈ L
  rwa [show D.semisimple ⟨p,i⟩ = t from hi]

theorem iSup_blocks (p : ζ.Part S) : (⨆ c, D.blockSpace p c) = D.U p := by
  rw [← D.span_partForm p]
  refine le_antisymm (iSup_le fun c => Submodule.span_mono (Set.image_subset_range _ _)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (le_iSup (D.blockSpace p) (D.semisimple ⟨p,i⟩))
    (Submodule.subset_span ⟨i, rfl, rfl⟩)

/-- A choice of vectors for one semisimple class. The ordinary orbital
vectors of this block retain their original normalization. -/
structure Block (p : ζ.Part S) (c : ζ.SS S) where
  index : Type u
  form : index → T.space →ₗ[ℂ] ℂ
  independent : LinearIndependent ℂ form
  span : Submodule.span ℂ (Set.range form) = D.blockSpace p c
  orbital : ∀ a, (D.orbital a).1 = p → D.semisimple (D.orbital a) = c →
    D.invariant (D.orbital a) ∈ Set.range form

def originalBlock (p : ζ.Part S) (c : ζ.SS S) : D.Block p c where
  index := ↥(D.blockLabels p c)
  form := fun i => D.partForm p i.val
  independent := (D.independent_partForm p).comp _ Subtype.val_injective
  span := by rw [blockSpace, Set.image_eq_range]
  orbital a hp hc := by
    subst p
    exact ⟨⟨(D.orbital a).2, hc⟩, rfl⟩

namespace Block

variable {D} {p : ζ.Part S} {c : ζ.SS S} (B : D.Block p c)

theorem mem (i : B.index) : B.form i ∈ D.blockSpace p c := by
  rw [← B.span]
  exact Submodule.subset_span (Set.mem_range_self _)

theorem liesOver (i : B.index) : c ∈ p.val := by
  by_contra hn
  have he : D.blockLabels p c = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro j hj
    exact hn ((show D.semisimple ⟨p,j⟩ = c from hj) ▸ D.liesOver ⟨p,j⟩)
  have hi := B.mem i
  rw [blockSpace, he, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hi
  exact B.independent.ne_zero i hi

variable (L : ∀ p c, D.Block p c)

abbrev Index (p : ζ.Part S) := Σ c, (L p c).index

def vector (p : ζ.Part S) (i : Index L p) : T.space →ₗ[ℂ] ℂ := (L p i.1).form i.2

theorem independent_vector (p : ζ.Part S) : LinearIndependent ℂ (vector L p) := by
  refine linearIndependent_iUnion_finite (f := fun c => (L p c).form)
    (fun c => (L p c).independent) ?_
  intro c t _ hc
  simp only [Block.span]
  exact D.disjoint_blocks p c t hc

theorem span_vector (p : ζ.Part S) :
    Submodule.span ℂ (Set.range (vector L p)) = D.U p := by
  unfold vector
  rw [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion]
  simp only [Block.span, iSup_blocks]

def basis (p : ζ.Part S) : Module.Basis (Index L p) ℂ (D.U p) :=
  (Module.Basis.span (independent_vector L p)).map (LinearEquiv.ofEq _ _ (span_vector L p))

theorem basis_val (p : ζ.Part S) (i : Index L p) :
    (basis L p i).val = (L p i.1).form i.2 := by
  rw [basis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]
  rfl

def label (a : ζ.OrbitalClass S) : Σ p, Index L p :=
  ⟨(D.orbital a).1, D.semisimple (D.orbital a), ((L _ _).orbital a rfl rfl).choose⟩

theorem label_form (a : ζ.OrbitalClass S) :
    (basis L (label L a).1 (label L a).2).val = D.invariant (D.orbital a) := by
  rw [basis_val]
  exact ((L _ _).orbital a rfl rfl).choose_spec

private theorem invariant_inj {a b : D.Γ} (hp : a.1 = b.1)
    (he : D.invariant a = D.invariant b) : a = b := by
  rcases a with ⟨p,i⟩
  rcases b with ⟨q,j⟩
  change p = q at hp
  subst q
  exact congrArg (Sigma.mk p) ((D.independent_partForm p).injective he)

theorem label_injective : Function.Injective (label L) := by
  intro a b h
  apply D.orbital.injective
  have hp := congrArg Sigma.fst h
  apply invariant_inj hp
  rw [← label_form L a, ← label_form L b, h]

/-- Assemble all ordinary blocks in the original parts, leaving the
endoscopic family and the test space fixed. -/
def assemble : DistributionBasis ζ S T where
  stablyNull := D.stablyNull
  U := D.U
  gamma := Index L
  delta := D.delta
  A := basis L
  B := D.B
  semisimple i := i.2.1
  liesOver i := (L _ _).liesOver i.2.2
  supported i := by
    rw [basis_val]
    exact D.block_supported ((L _ _).mem i.2.2)
  orbital := ⟨label L, label_injective L⟩
  orbitalPart := D.orbitalPart
  orbitalSupport a f hf := by
    change (basis L (label L a).1 (label L a).2).val f = 0
    rw [label_form]
    exact D.orbitalSupport a f hf

theorem assemble_orbital (a : ζ.OrbitalClass S) :
    (assemble L).invariant ((assemble L).orbital a) = D.invariant (D.orbital a) :=
  label_form L a

theorem assemble_range (p : ζ.Part S) (c : ζ.SS S) :
    (assemble L).partForm p '' (assemble L).blockLabels p c = Set.range (L p c).form := by
  ext f
  constructor
  · rintro ⟨⟨c',i⟩, he, rfl⟩
    change c' = c at he
    subst c'
    exact ⟨i, (basis_val L p ⟨c,i⟩).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨c,i⟩, rfl, basis_val L p ⟨c,i⟩⟩

end Block
end DistributionBasis
end Langlands.Stabilization.Geometric
