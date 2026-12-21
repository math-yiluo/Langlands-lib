import Langlands.Endoscopy.Global.AdelicTransfer

/-! # Finite transfer evaluated on restrictions of tests -/

noncomputable section

open Langlands.Endoscopy.Global Langlands.Global Langlands.FiniteTensor
open Langlands.Stabilization.Geometric
open scoped Classical

namespace Langlands.Stabilization.Ordinary.ProjectedTransfer

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))

/-- Strongly regular product rows, including the joint infinite block. -/
abbrev Row := ∀ i : ↥(blocks V), (D.matrix.family.atPlace i).regular

def sourceRow (j : Row D V) : T.source.At V →ₗ[ℂ] ℂ :=
  productFunctional (fun i : ↥(blocks V) => (D.matrix.family.atPlace i).row (j i))

def targetRow (j : Row D V) : T.target.At V →ₗ[ℂ] ℂ :=
  D.stable.family.orbitalAt (blocks V) (fun i => (j i).val)

variable {D V} {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {s : Set (Row D V)} {r : T.source.At V →ₗ[ℂ] X} {v : T.target.At V →ₗ[ℂ] Y}

/-- Only the rows in `s` need to depend on the source restriction. Their
simultaneous vanishing must suffice to kill the target evaluation. -/
structure Compatible (s : Set (Row D V)) (r : T.source.At V →ₗ[ℂ] X)
    (v : T.target.At V →ₗ[ℂ] Y) : Prop where
  source : ∀ f, r f = 0 → ∀ j ∈ s, sourceRow D V j f = 0
  target : ∀ g, (∀ j ∈ s, targetRow D V j g = 0) → v g = 0

namespace Compatible

variable (C : Compatible s r v)

include C in
theorem eq_of_match {f f' : T.source.At V} {g g' : T.target.At V}
    (e : r f = r f') (h : IsTransferAt D V f g) (h' : IsTransferAt D V f' g') :
    v g = v g' := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply C.target
  intro j hj
  have a : targetRow D V j g = sourceRow D V j f := h.2 j
  have b : targetRow D V j g' = sourceRow D V j f' := h'.2 j
  rw [map_sub, a, b, ← map_sub]
  exact C.source _ (by rw [map_sub, e, sub_self]) j hj

private def through {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (q : A →ₗ[ℂ] B) (hq : q.range = ⊤) (w : A →ₗ[ℂ] Y)
    (_ : ∀ a b, q a = q b → w a = w b) : B →ₗ[ℂ] Y :=
  w.comp (q.exists_rightInverse_of_surjective hq).choose

private theorem through_apply {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (q : A →ₗ[ℂ] B) (hq : q.range = ⊤)
    (w : A →ₗ[ℂ] Y) (hw : ∀ a b, q a = q b → w a = w b) (a : A) :
    through q hq w hw (q a) = w a :=
  hw _ _ (DFunLike.congr_fun (q.exists_rightInverse_of_surjective hq).choose_spec (q a))

include C in
theorem eq_of_class (g g' : T.target.At V)
    (e : D.stable.family.classAt (blocks V) g = D.stable.family.classAt (blocks V) g') :
    v g = v g' := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply C.target
  intro j _
  rw [map_sub, sub_eq_zero]
  exact (D.stable.family.classAt_eq_iff (blocks V) g g').mp e (fun i => (j i).val)

/-- Evaluate the stable quotient, independently of the representative. -/
def stable (C : Compatible s r v) : D.stable.family.AtQ (blocks V) →ₗ[ℂ] Y :=
  through _ (LinearMap.range_eq_top.mpr (D.stable.family.classAt_surjective (blocks V))) v
    C.eq_of_class

theorem stable_apply (g : T.target.At V) :
    C.stable (D.stable.family.classAt (blocks V) g) = v g :=
  through_apply _ _ _ _ _

variable (H : D.Hypotheses)

/-- Pull back along the finite transfer on orbital quotients. -/
def pull (C : Compatible s r v) (H : D.Hypotheses) : T.source.At V →ₗ[ℂ] Y :=
  C.stable.comp ((D.transferAt H V).comp (D.ordinary.family.classAt (blocks V)))

theorem pull_match {f : T.source.At V} {g : T.target.At V} (h : IsTransferAt D V f g) :
    C.pull H f = v g := by
  change C.stable (D.transferAt H V (D.ordinary.family.classAt (blocks V) f)) = _
  rw [← (D.graphAt H h.1 f g).mp h, C.stable_apply]

variable (hV : D.exceptional ⊆ V)

include hV in
theorem pull_eq (f f' : T.source.At V) (e : r f = r f') :
    C.pull H f = C.pull H f' := by
  obtain ⟨g, hg⟩ := D.existsAt H hV f
  obtain ⟨g', hg'⟩ := D.existsAt H hV f'
  rw [C.pull_match H hg, C.pull_match H hg']
  exact C.eq_of_match e hg hg'

/-- The transferred evaluation on exactly the image of the restriction. -/
def onRange (C : Compatible s r v) (H : D.Hypotheses) (hV : D.exceptional ⊆ V) :
    r.range →ₗ[ℂ] Y :=
  through r.rangeRestrict r.range_rangeRestrict (C.pull H)
    (fun f f' e => C.pull_eq H hV f f' (congrArg Subtype.val e))

theorem onRange_match {f : T.source.At V} {g : T.target.At V} (h : IsTransferAt D V f g) :
    C.onRange H hV (r.rangeRestrict f) = v g :=
  (through_apply _ _ _ _ _).trans (C.pull_match H h)

theorem unique (w : r.range →ₗ[ℂ] Y)
    (hw : ∀ f g, IsTransferAt D V f g → w (r.rangeRestrict f) = v g) :
    w = C.onRange H hV := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := LinearMap.range_eq_top.mp r.range_rangeRestrict x
  obtain ⟨g, hg⟩ := D.existsAt H hV f
  exact (hw f g hg).trans (C.onRange_match H hV hg).symm

end Compatible
end Langlands.Stabilization.Ordinary.ProjectedTransfer
