import Langlands.Stabilization.Global.HeckeAuxiliary

/-! # Proof of the change of auxiliary data in the global discrete comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe w u
variable {F : Type} [Field F] [NumberField F]

namespace HeckeRows

variable {X X' Y Y' : HeckeStage F} {M : HeckeMatching X Y} {M' : HeckeMatching X' Y'}
  {p : X.D.space →ₗ[ℂ] X'.D.space} {T : HeckeTwist Y Y'}

/-- A common row multiplier carries a match to a match. -/
theorem matches_pull (R : HeckeRows M M' p T) {f : X.D.space} {g : Y.D.space}
    (h : M.Matches f g) : M'.Matches (p f) (T.pull g) := by
  have h' : M.orbital f = Y.stable g := h
  show M'.orbital (p f) = Y'.stable (T.pull g)
  funext r
  rw [R.source, R.target, h']

/-- A nontrivial multiplier changes a nonzero orbital value. -/
theorem orbital_ne (R : HeckeRows M M' p T) (f : X.D.space) (r : Y'.Regular)
    (h0 : M.orbital f (R.row r) ≠ 0) (h1 : R.weight r ≠ 1) :
    M'.orbital (p f) r ≠ M.orbital f (R.row r) := by
  rw [R.source]
  intro h
  apply h1
  have e : ((R.weight r : ℂ) - 1) * M.orbital f (R.row r) = 0 := by
    rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.mp e with e | e
  · exact Units.val_eq_one.mp (sub_eq_zero.mp e)
  · exact absurd e h0

end HeckeRows

namespace HeckeDiagram

variable {ι κ τ : Type u} {A : Diagram.{w,u} F ι} {B : Diagram.{w,u} F κ}
  {J : Diagram.{w,u} F τ}

/-- Every test on a site is matched on each proper descendant: on an active
datum at a level containing the test by the transfer at that level, and by
zero on an inactive datum. -/
theorem exists_matches (hl : HeckeLevelsStatement) (D : HeckeDiagram A) (hD : D.Inputs)
    (i : ι) (c : ProperClass (A.site i).S) (f : (D.X i).D.space) :
    ∃ g, (D.M i c).Matches f g := by
  obtain ⟨-, -, -, b, hb⟩ := f.property
  obtain ⟨-, hS, -⟩ := hl (D.X i).D (D.X i).U.K (D.X i).levels
  obtain ⟨S, hVS, hT⟩ := hS b (D.X i).V
  let f' : (D.X i).Level S := ⟨f.val, (hT S le_rfl).2 f.val f.property hb⟩
  have e : includeLevel f' = f := rfl
  by_cases ha : c ∈ D.active i S
  · obtain ⟨b', hb'⟩ := ((hD.admissible i).level S hVS c ha).transfer b
    obtain ⟨g, -, hg⟩ := hb' f' hb
    exact ⟨includeLevel g, e ▸ hg⟩
  · refine ⟨0, ?_⟩
    have h := (hD.admissible i).inactive S hVS f' c ha
    show (D.M i c).orbital f = (D.X (A.next i c)).stable 0
    rw [map_zero, ← e]
    exact h

/-- A recursive change of auxiliary data transports the invariant form, the
proper sum and the residual form. -/
theorem transport (hl : HeckeLevelsStatement) (hp : HeckeProperStatement.{w,u})
    (hc : HeckeComponentStatement.{w}) (ht : HeckeTwistStatement.{w,w})
    (D : HeckeDiagram A) (E : HeckeDiagram B) (hD : D.Inputs) (hE : E.Inputs)
    {t : ℝ} (h0 : 0 ≤ t) {i : ι} {j : κ} {T : HeckeTwist (D.X i) (E.X j)}
    (h : Change D E t i j T) : Transport D E t i j T := by
  induction h with
  | @step i j T spectral classes coeff low rows children ih =>
    have hinv : ((E.C j).invariant t).comp T.pull = (D.C i).invariant t :=
      (ht hc hc spectral).invariant
    have hprop : ∀ f, B.proper j t ((E.C j).extend (T.pull f)) =
        A.proper i t ((D.C i).extend f) := by
      intro f
      have hfun : ∀ c, ((B.site j).S.iota (classes c).val : ℂ) *
            B.transferred j (classes c) t ((E.C j).extend (T.pull f)) =
          ((A.site i).S.iota c.val : ℂ) * A.transferred i c t ((D.C i).extend f) := by
        intro c
        obtain ⟨g, hg⟩ := exists_matches hl D hD i c f
        rw [coeff c, (hp D hD i t h0).transfer c f g hg,
          (hp E hE j t h0).transfer (classes c) (T.pull f) ((low c).pull g)
            ((rows c).matches_pull hg)]
        congr 1
        exact LinearMap.congr_fun (ih c).residual g
      have hB : HasSum (fun c : ProperClass (A.site i).S =>
          ((A.site i).S.iota c.val : ℂ) * A.transferred i c t ((D.C i).extend f))
          (B.proper j t ((E.C j).extend (T.pull f))) := by
        convert (classes.hasSum_iff).mpr (B.proper_hasSum j t ((E.C j).extend (T.pull f)))
          using 1
        funext c
        exact (hfun c).symm
      exact hB.unique (A.proper_hasSum i t ((D.C i).extend f))
    have hres : (E.residual j t).comp T.pull = D.residual i t := by
      refine LinearMap.ext fun f => ?_
      change B.residual j t ((E.C j).extend (T.pull f)) = A.residual i t ((D.C i).extend f)
      rw [A.residual_eq, B.residual_eq, LinearMap.sub_apply, LinearMap.sub_apply, hprop f]
      congr 1
      exact LinearMap.congr_fun hinv f
    exact ⟨hinv, hprop, hres⟩

/-- Over a common quasisplit refinement, the residual values of the two
transfers of one test coincide. -/
theorem residual_eq_of_refinement (hl : HeckeLevelsStatement) (hp : HeckeProperStatement.{w,u})
    (hc : HeckeComponentStatement.{w}) (ht : HeckeTwistStatement.{w,w})
    (D : HeckeDiagram A) (E : HeckeDiagram B) (hD : D.Inputs) (hE : E.Inputs)
    (L : HeckeDiagram J) (hL : L.Inputs) {X : HeckeStage F} {i : ι} {j : κ}
    {M : HeckeMatching X (D.X i)} {N : HeckeMatching X (E.X j)}
    (R : Refinement D E L M N) {t : ℝ} (h0 : 0 ≤ t) {f : X.D.space}
    {g : (D.X i).D.space} {h : (E.X j).D.space} (hg : M.Matches f g) (hh : N.Matches f h) :
    D.residual i t g = E.residual j t h := by
  have h1 := LinearMap.congr_fun (transport hl hp hc ht D L hD hL h0 (R.changeLeft t h0)).residual g
  have h2 := LinearMap.congr_fun (transport hl hp hc ht E L hE hL h0 (R.changeRight t h0)).residual h
  have m1 : R.common.orbital f = (L.X R.k).stable (R.left.pull g) := R.first.matches_pull hg
  have m2 : R.common.orbital f = (L.X R.k).stable (R.right.pull h) := R.second.matches_pull hh
  have hs : L.residual R.k t (R.left.pull g) = L.residual R.k t (R.right.pull h) :=
    hL.stable R.k R.quasi t h0 _ _ (m1.symm.trans m2)
  exact h1.symm.trans (hs.trans h2)

end HeckeDiagram

open HeckeDiagram

/-- `HeckeAuxiliaryStatement`: auxiliary transfer changes by the row scalar,
and the recursively stable value on a matching test is independent of the
chosen auxiliary datum. -/
theorem heckeAuxiliary : HeckeAuxiliaryStatement.{w,u} := by
  intro hl hp hc ht F _ _
  refine ⟨fun R => ⟨fun f g h => R.matches_pull h, fun f r h0 h1 => R.orbital_ne f r h0 h1⟩, ?_⟩
  intro ι κ A B D E hD hE
  refine ⟨fun t h0 i j T h => transport hl hp hc ht D E hD hE h0 h, ?_⟩
  intro τ J L hL X i j M N _ _ R t h0 f g h hg hh
  exact residual_eq_of_refinement hl hp hc ht D E hD hE L hL R h0 hg hh

end Langlands.Stabilization.Global
