import Langlands.Stabilization.Global.SimpleSections
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # Linear lifts with prescribed support -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands Langlands.Global Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Global
universe i w b

private theorem liftOnRange {X Y V : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V] (p : X →ₗ[ℂ] V) (q : Y →ₗ[ℂ] V)
    (h : LinearMap.range p ≤ LinearMap.range q) :
    ∃ l : X →ₗ[ℂ] Y, ∀ x, q (l x) = p x ∧ (l x = 0 ↔ p x = 0) := by
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  let t := p.codRestrict (LinearMap.range q) (fun x => h ⟨x, rfl⟩)
  refine ⟨s.comp t, fun x => ?_⟩
  have he : q (s (t x)) = p x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (t x))
  refine ⟨he, fun hz => he.symm.trans ((congrArg q hz).trans (map_zero q)), fun hz => ?_⟩
  have ht : t x = 0 := Subtype.ext hz
  exact (congrArg s ht).trans (map_zero s)

namespace FamilySystem

private theorem linearSection {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {D : HeckeData F G} (A : FamilySystem.{w,i,0} D L a) (e : A.E)
    (ht : A.HasTransfers) (hf : A.FiniteImages) (hl : A.Lifts e) : A.LinearSection e := by
  classical
  obtain ⟨f, h⟩ := liftOnRange (A.imageAt e) (A.transfer e) hl
  choose r hr using fun d => liftOnRange (A.transfer d) (A.imageAt d) (ht d)
  let v : ∀ d, A.Test e →ₗ[ℂ] A.Test d := fun d =>
    if d = e then (LinearMap.proj d).comp (LinearMap.single ℂ A.Test e) else (r d).comp f
  have top (g : A.Test e) : v e g = g := by simp [v]
  have off (g : A.Test e) (d : A.E) (hd : d ≠ e) : v d g = r d (f g) := by
    simp [v, hd]
  have matchAll (g : A.Test e) : A.Matches (f g) (LinearMap.pi v g) := by
    intro d
    change A.transfer d (f g) = A.imageAt d (v d g)
    by_cases hd : d = e
    · subst d
      rw [top, (h g).1]
    · rw [off g d hd, (hr d (f g)).1]
  have mem (g : A.Test e) : LinearMap.pi v g ∈ A.compatible := by
    refine ⟨((hf (f g)).insert e).subset ?_, f g, matchAll g⟩
    intro d hd
    by_cases he : d = e
    · exact Or.inl he
    · refine Or.inr (fun hz => hd ?_)
      exact (off g d he).trans ((hr d (f g)).2.mpr hz)
  refine ⟨f, (LinearMap.pi v).codRestrict A.compatible mem, fun g =>
    ⟨matchAll g, top g, (h g).2, ?_⟩⟩
  intro d hd
  change v d g = 0 ↔ _
  rw [off g d hd, (hr d (f g)).2]

end FamilySystem

private theorem geometry (hc : SimpleClassicalStatement.{0,b}) (hs : SimpleSplitStatement.{0,b})
    (ho : SimpleOrbitStatement.{0,0}) (hr : SimpleRationalStatement.{0,0,b})
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] (Z : LocalFamily.{0,b} k) (e : Z.Ell)
    (h : SimpleClassical.AtCompletion Z e) : Z.SimpleGeometry e := by
  obtain ⟨split, unitary, even⟩ := hc ho hr Z e (CharZeroLocalField.padicField k)
  rcases h with ⟨c, n, i, h⟩ | ⟨m, δ, i, h, ht⟩ | ⟨E, _, _, c, n, i, h⟩ | ⟨N, i, h⟩
  · exact split c n i h
  · exact even m δ i h ht
  · obtain ⟨φ, hφ, h'⟩ := unitary E c n
    exact h' i (h φ hφ)
  · exact (hs hr (F := k) N).2.2 Z e i h

theorem simpleSections : SimpleSectionsStatement := by
  intro hg H hi hc hs ho hr F _ _ K _ _ _ A N Z E W _ _ L a B P C' J ha ht red cent e D joint loc
  obtain ⟨f, hf, _⟩ := hi Z.D red cent D.M.joint Z.D.Kf le_rfl
  have hn : f.val 1 ≠ 0 := hf ▸ one_ne_zero
  have finite : ∀ p, D.FiniteModel p := by
    intro p
    let : ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p
    let : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
      FiniteCompletion.isNonarchimedeanLocalField p
    let : CharZero (FiniteCompletion F p) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F p)).injective
    obtain ⟨V, R, T, d, h, m⟩ := loc p
    exact ⟨V, R, T, d, geometry hc hs ho hr V d h, m⟩
  obtain ⟨hl, surj, _, emb⟩ := hg H J ha ht e D ⟨f, hn⟩ joint finite
  obtain ⟨transfers, images, _⟩ := H.family H.levels H.projection B J.datum J.ell J.σ ha ht
  exact ⟨hl, surj, FamilySystem.linearSection J.system e.val transfers images hl, emb⟩

end Langlands.Stabilization.Global
