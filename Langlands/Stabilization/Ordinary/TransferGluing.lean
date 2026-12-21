import Langlands.Stabilization.Ordinary.ProjectedTransfer

/-! # Evaluated ordinary transfer over a family of levels -/

noncomputable section

open Langlands.Endoscopy.Global Langlands.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Geometric
open scoped Classical

namespace Langlands.Stabilization.Ordinary.ProjectedTransfer

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  {T : TransferSetup R ζ} {D : TransferData T}
  {I X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- An injective realization of the source preserves both kernel conditions. -/
theorem Compatible.embed {V : Finset (Place F)} {s : Set (Row D V)}
    {U : Type*} [AddCommGroup U] [Module ℂ U] {r : T.source.At V →ₗ[ℂ] U}
    {v : T.target.At V →ₗ[ℂ] Y} (C : Compatible s r v)
    (a : U →ₗ[ℂ] X) (ha : Function.Injective a) : Compatible s (a.comp r) v where
  source f hf := C.source f (ha (hf.trans (map_zero a).symm))
  target := C.target

/-- Each level realizes the source in the same vector space and evaluates
the target in the same codomain. The regular rows may vary with the level. -/
structure Family (D : TransferData T) (I X Y : Type*)
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] where
  places : I → Finset (Place F)
  outside : ∀ i, D.exceptional ⊆ places i
  realize : ∀ i, T.source.At (places i) →ₗ[ℂ] X
  evaluate : ∀ i, T.target.At (places i) →ₗ[ℂ] Y
  rows : ∀ i, Set (Row D (places i))
  compatible : ∀ i, Compatible (rows i) (realize i) (evaluate i)

namespace Family

variable (P : Family D I X Y)

/-- Extending by units preserves the two given linear maps. -/
structure Enlarges (i j : I) : Prop where
  subset : P.places i ⊆ P.places j
  source : ∀ f, P.realize j (transition T.source.unit (blocks_mono subset) f) = P.realize i f
  target : ∀ g, P.evaluate j (transition T.target.unit (blocks_mono subset) g) = P.evaluate i g

/-- Two levels can be compared in a third. -/
def Directed : Prop := ∀ i j, ∃ k, P.Enlarges i k ∧ P.Enlarges j k

/-- Every source vector has a finite representative. -/
def Covers : Prop := ∀ x : X, ∃ i, ∃ f, P.realize i f = x

variable (H : D.Hypotheses) (dir : P.Directed) (cov : P.Covers)

theorem pull_enlarge {i j : I} (h : P.Enlarges i j) (f : T.source.At (P.places i)) :
    (P.compatible j).pull H (transition T.source.unit (blocks_mono h.subset) f) =
      (P.compatible i).pull H f := by
  obtain ⟨g, hg⟩ := D.existsAt H (P.outside i) f
  exact ((P.compatible j).pull_match H (D.enlarge H (P.outside i) h.subset hg)).trans
    ((h.target g).trans ((P.compatible i).pull_match H hg).symm)

include dir in
theorem agree {i j : I} {f : T.source.At (P.places i)} {g : T.source.At (P.places j)}
    (e : P.realize i f = P.realize j g) :
    (P.compatible i).pull H f = (P.compatible j).pull H g := by
  obtain ⟨k, hi, hj⟩ := dir i j
  rw [← P.pull_enlarge H hi, ← P.pull_enlarge H hj]
  exact (P.compatible k).pull_eq H (P.outside k) _ _
    ((hi.source f).trans (e.trans (hj.source g).symm))

private def value (x : X) : Y :=
  (P.compatible (cov x).choose).pull H (cov x).choose_spec.choose

include dir in
private theorem value_realize (i : I) (f : T.source.At (P.places i)) :
    P.value H cov (P.realize i f) = (P.compatible i).pull H f :=
  P.agree H dir (cov (P.realize i f)).choose_spec.choose_spec

/-- The linear evaluation on the covered space, obtained from the finite matches. -/
def glue (H : D.Hypotheses) (dir : P.Directed) (cov : P.Covers) : X →ₗ[ℂ] Y where
  toFun := P.value H cov
  map_add' x y := by
    obtain ⟨i, f, rfl⟩ := cov x
    obtain ⟨j, g, rfl⟩ := cov y
    obtain ⟨k, hi, hj⟩ := dir i j
    rw [← hi.source f, ← hj.source g, ← map_add, P.value_realize H dir,
      P.value_realize H dir, P.value_realize H dir, map_add]
  map_smul' a x := by
    obtain ⟨i, f, rfl⟩ := cov x
    rw [← map_smul, P.value_realize H dir, P.value_realize H dir, map_smul]
    rfl

theorem glue_realize (i : I) (f : T.source.At (P.places i)) :
    P.glue H dir cov (P.realize i f) = (P.compatible i).pull H f :=
  P.value_realize H dir cov i f

theorem glue_match {i : I} {f : T.source.At (P.places i)} {g : T.target.At (P.places i)}
    (h : IsTransferAt D (P.places i) f g) :
    P.glue H dir cov (P.realize i f) = P.evaluate i g :=
  (P.glue_realize H dir cov i f).trans ((P.compatible i).pull_match H h)

theorem glue_unique (w : X →ₗ[ℂ] Y)
    (hw : ∀ i f g, IsTransferAt D (P.places i) f g → w (P.realize i f) = P.evaluate i g) :
    w = P.glue H dir cov := by
  apply LinearMap.ext
  intro x
  obtain ⟨i, f, rfl⟩ := cov x
  obtain ⟨g, hg⟩ := D.existsAt H (P.outside i) f
  exact (hw i f g hg).trans (P.glue_match H dir cov hg).symm

end Family
end Langlands.Stabilization.Ordinary.ProjectedTransfer
