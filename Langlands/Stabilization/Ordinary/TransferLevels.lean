import Langlands.Stabilization.Ordinary.TransferGluing
import Langlands.TraceFormula.Ordinary.ProjectedTests

/-! # Ordinary transfer on centrally projected norm-one tests -/

noncomputable section
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary
open Langlands.RestrictedTensor

namespace Langlands.Stabilization.Ordinary.ProjectedTransfer

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  {T : TransferSetup R ζ} {D : TransferData T}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} {I Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- Finite realizations before extension by the outside unit. The source
map at one level need not be surjective onto that level's test space. -/
structure Levels (D : TransferData T) (A : CentralDatum F G) (I Y : Type*)
    [AddCommGroup Y] [Module ℂ Y] where
  level : I → A.Level
  outside : ∀ i, D.exceptional ⊆ (level i).V
  realize : ∀ i, T.source.At (level i).V →ₗ[ℂ] (level i).space
  evaluate : ∀ i, T.target.At (level i).V →ₗ[ℂ] Y
  rows : ∀ i, Set (Row D (level i).V)
  compatible : ∀ i, Compatible (rows i) (realize i) (evaluate i)

namespace Levels

variable (P : Levels D A I Y)

/-- Use extension into the range of central projection as the common realization. -/
def family : Family D I A.project.range Y where
  places i := (P.level i).V
  outside := P.outside
  realize i := (P.level i).adelic.comp (P.realize i)
  evaluate := P.evaluate
  rows := P.rows
  compatible i := (P.compatible i).embed _ (P.level i).adelic_injective

theorem enlarges_of_lift {i j : I} (h : (P.level i).V ⊆ (P.level j).V)
    (hs : ∀ f, (P.level j).lift (P.realize j (transition T.source.unit (blocks_mono h) f)) =
      (P.level i).lift (P.realize i f))
    (ht : ∀ g, P.evaluate j (transition T.target.unit (blocks_mono h) g) = P.evaluate i g) :
    P.family.Enlarges i j where
  subset := h
  source f := by
    apply Subtype.ext
    exact ((P.level j).project_lift _).symm.trans
      ((congrArg A.project (hs f)).trans ((P.level i).project_lift _))
  target := ht

/-- Coverage by the realized subspaces, tested on norm-one functions. -/
def Covers : Prop :=
  ∀ f : A.D.normOne, ∃ i, ∃ g : (P.level i).space,
    g ∈ (P.realize i).range ∧ A.project f = ((P.level i).adelic g).val

theorem covers_iff : P.Covers ↔ P.family.Covers := by
  constructor
  · rintro h ⟨_, f, rfl⟩
    obtain ⟨i, _, ⟨g, rfl⟩, he⟩ := h f
    exact ⟨i, g, Subtype.ext he.symm⟩
  · intro h f
    obtain ⟨i, g, he⟩ := h (A.project.rangeRestrict f)
    exact ⟨i, P.realize i g, ⟨g, rfl⟩, congrArg Subtype.val he.symm⟩

variable (H : D.Hypotheses) (dir : P.family.Directed) (cov : P.Covers)

/-- Transfer followed by evaluation, as a map on the projected tests. -/
def projected (H : D.Hypotheses) (dir : P.family.Directed) (cov : P.Covers) :
    A.project.range →ₗ[ℂ] Y :=
  P.family.glue H dir (P.covers_iff.mp cov)

theorem projected_match {i : I} {f : T.source.At (P.level i).V} {g : T.target.At (P.level i).V}
    (h : IsTransferAt D (P.level i).V f g) :
    P.projected H dir cov ((P.level i).adelic (P.realize i f)) = P.evaluate i g :=
  P.family.glue_match H dir (P.covers_iff.mp cov) (i := i) h

/-- Evaluate on the original norm-one Hecke space by central projection. -/
def normOne (H : D.Hypotheses) (dir : P.family.Directed) (cov : P.Covers) :
    A.D.normOne →ₗ[ℂ] Y :=
  (P.projected H dir cov).comp A.project.rangeRestrict

theorem normOne_match {i : I} {f : T.source.At (P.level i).V} {g : T.target.At (P.level i).V}
    (h : IsTransferAt D (P.level i).V f g) {x : A.D.normOne}
    (hx : A.project x = ((P.level i).adelic (P.realize i f)).val) :
    P.normOne H dir cov x = P.evaluate i g :=
  (congrArg (P.projected H dir cov) (show A.project.rangeRestrict x =
    (P.level i).adelic (P.realize i f) from Subtype.ext hx)).trans
    (P.projected_match H dir cov h)

theorem normOne_ker : LinearMap.ker A.project ≤ LinearMap.ker (P.normOne H dir cov) := by
  intro x hx
  have he : A.project.rangeRestrict x = 0 := Subtype.ext (LinearMap.mem_ker.mp hx)
  change P.projected H dir cov (A.project.rangeRestrict x) = 0
  rw [he, map_zero]

/-- A linear form killing the projection kernel can be compared using
only the distinguished lifts of source tensors and their matches. -/
theorem normOne_eq_iff (w : A.D.normOne →ₗ[ℂ] Y) :
    w = P.normOne H dir cov ↔
      LinearMap.ker A.project ≤ LinearMap.ker w ∧
      ∀ i f g, IsTransferAt D (P.level i).V f g →
        w ((P.level i).lift (P.realize i f)) = P.evaluate i g := by
  constructor
  · rintro rfl
    exact ⟨P.normOne_ker H dir cov, fun i _ _ h =>
      P.normOne_match H dir cov h ((P.level i).project_lift _)⟩
  · rintro ⟨hk, hw⟩
    apply LinearMap.ext
    intro x
    obtain ⟨i, _, ⟨f, rfl⟩, hx⟩ := cov x
    obtain ⟨g, hg⟩ := D.existsAt H (P.outside i) f
    have e : w x = w ((P.level i).lift (P.realize i f)) := by
      rw [← sub_eq_zero, ← map_sub]
      apply LinearMap.mem_ker.mp
      apply hk
      rw [LinearMap.mem_ker, map_sub, (P.level i).project_lift, hx, sub_self]
    exact e.trans ((hw i f g hg).trans (P.normOne_match H dir cov hg hx).symm)

end Levels
end Langlands.Stabilization.Ordinary.ProjectedTransfer
