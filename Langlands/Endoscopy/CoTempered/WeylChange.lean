import Langlands.Endoscopy.CoTempered.UpperContinuation
import Langlands.Endoscopy.CoTempered.ReorderIntegral

/-! # Rational compact operators after a Weyl change of parabolic -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open GenericIntertwining Aubert.General Plancherel Plancherel.UnramifiedOperatorFamily Mixed

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  (A B : Series.{g,r,0} (Parameters b k) K)

/-- The target twists are the Weyl translates of the source twists up to a
single identification of the inducing spaces. The pullback uses the same `K`. -/
structure WeylChange where
  w : Lift A.D B.D
  closed : IsClosed (w.pullback.P : Set G)
  projection : Continuous w.pullback.split.projection
  iwasawa : ∀ g : G, ∃ p : w.pullback.P, ∃ k : K, g = (p : G) * (k : G)
  identify : ∀ p, (w.act (A.twisted p).representation).Equiv (B.twisted p).representation
  fixed : ∀ p (v : A.A), identify p v = identify 0 v

namespace WeylChange
variable {A B} (D : A.WeylChange B)

/-- Change only the parabolic and keep the source inducing representation. -/
def back : Series.{g,r,0} (Parameters b k) K where
  D := D.w.pullback.toParabolic
  closed := D.closed
  projection := D.projection
  compact := A.compact
  iwasawa := D.iwasawa
  A := A.A
  rank := A.rank
  ν := A.ν
  continuous := A.continuous
  χ := A.χ

/-- Left translation followed by the fixed inducing identification. -/
def move (p : Parameters b k) : (D.back.induced p).act.IntertwiningMap (B.induced p).act :=
  (B.D.map (D.identify p)).comp
    (D.w.transports_pullback.conjugator.left (A.twisted p).representation).toIntertwiningMap

/-- The compact map for translation at the origin of the mixed parameter space. -/
def atOrigin : D.back.Space →ₗ[ℂ] B.Space :=
  (B.picture 0).toLinearEquiv.toLinearMap ∘ₗ (D.move 0).toLinearMap ∘ₗ
    (D.back.picture 0).toLinearEquiv.symm.toLinearMap

private theorem extension (p : Parameters b k) (f : D.back.Space)
    (u : D.w.pullback.P) (t : K) :
    ((D.back.picture p).toLinearEquiv.symm f).1.1 ((u : G) * (t : G)) =
      inductionScalar D.w.pullback.split D.w.pullback.closed A.ν (A.χ p) u •
        A.A.representation (D.w.pullback.split.projection u) (f.1.1 t) := by
  rw [inductionScalar, mul_smul]
  exact unramifiedNormalizedInductionCompactEquiv_symm_mul D.w.pullback.split K
    D.w.pullback.closed D.closed A.compact D.iwasawa A.ν A.continuous D.projection
    (A.χ p) A.A f u t

/-- The character ratio for a decomposition of the inverse representative. -/
def weight (u : D.w.pullback.P) : unramifiedRegularFunctions A.ν :=
  let m := D.w.pullback.split.projection u
  ((A.χ 0).val m : ℂ)⁻¹ • unramifiedEvaluationRegular A.ν m

private theorem weight_mul (p : Parameters b k) (u : D.w.pullback.P) :
    (D.weight u).val (A.χ p) *
      inductionScalar D.w.pullback.split D.w.pullback.closed A.ν (A.χ 0) u =
      inductionScalar D.w.pullback.split D.w.pullback.closed A.ν (A.χ p) u := by
  let m := D.w.pullback.split.projection u
  have h : ((A.χ 0).val m : ℂ) ≠ 0 := Units.ne_zero _
  change (((A.χ 0).val m : ℂ)⁻¹ * ((A.χ p).val m : ℂ)) * _ = _
  unfold inductionScalar
  dsimp only [m] at *
  field_simp

theorem move_picture (u : D.w.pullback.P) (t : K) (h : D.w.rep⁻¹ = (u : G) * (t : G))
    (p : Parameters b k) (f : (D.back.induced p).Sec) :
    B.picture p (D.move p f) = (D.weight u).val (A.χ p) • D.atOrigin (D.back.picture p f) := by
  let v := D.back.picture p f
  have hx (x : K) (q : Parameters b k) :
      (B.picture q (D.move q ((D.back.picture q).toLinearEquiv.symm v))).1.1 x =
        D.identify 0 (inductionScalar D.w.pullback.split D.w.pullback.closed A.ν (A.χ q) u •
          A.A.representation (D.w.pullback.split.projection u) (v.1.1 (t * x))) := by
    change D.identify q (((D.back.picture q).toLinearEquiv.symm v).1.1
      (D.w.rep⁻¹ * (x : G))) = _
    rw [D.fixed, h, mul_assoc]
    exact congrArg (D.identify 0) (D.extension q v u (t * x))
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hp := hx x p
  have h₀ := hx x 0
  have hf : (D.back.picture p).toLinearEquiv.symm v = f :=
    (D.back.picture p).toLinearEquiv.symm_apply_apply _
  rw [hf] at hp
  change (B.picture p (D.move p f)).1.1 x = (D.weight u).val (A.χ p) •
    (B.picture 0 (D.move 0 ((D.back.picture 0).toLinearEquiv.symm v))).1.1 x
  rw [hp, h₀, ← map_smul (D.identify 0), smul_smul, D.weight_mul]

variable {T : ∀ p, (A.induced p).act.IntertwiningMap (D.back.induced p).act}

/-- Transport the compact numerator and keep the same denominator. -/
def rationalAt (u : D.w.pullback.P) (t : K) (h : D.w.rep⁻¹ = (u : G) * (t : G))
    (R : A.RationalArrow D.back T) :
    A.RationalArrow B (fun p => (D.move p).comp (T p)) where
  Ω := R.Ω
  operators z := (D.weight u).val z.val • (D.atOrigin ∘ₗ R.operators z)
  cont := {
    denominator := R.cont.denominator
    denominator_nonzero := R.cont.denominator_nonzero
    numerator z := (D.weight u).val z • (D.atOrigin ∘ₗ R.cont.numerator z)
    polynomial := (R.cont.polynomial.postcomp D.atOrigin).regular_smul (D.weight u)
    clears := by
      intro z
      rw [R.cont.clears, LinearMap.comp_smul, smul_comm] }
  entire := R.entire
  agrees := by
    intro p hp f
    change B.picture p (D.move p (T p f)) = (R.cont.denominator.val (A.χ p))⁻¹ •
      ((D.weight u).val (A.χ p) • D.atOrigin (R.cont.numerator (A.χ p) (A.picture p f)))
    rw [D.move_picture u t h, R.agrees p hp]
    change (D.weight u).val (A.χ p) • D.atOrigin ((R.cont.denominator.val (A.χ p))⁻¹ •
      R.cont.numerator (A.χ p) (A.picture p f)) = _
    rw [map_smul, smul_comm]

def rational (R : A.RationalArrow D.back T) :
    A.RationalArrow B (fun p => (D.move p).comp (T p)) :=
  let h := D.iwasawa D.w.rep⁻¹
  D.rationalAt h.choose h.choose_spec.choose h.choose_spec.choose_spec R

theorem den (R : A.RationalArrow D.back T) : (D.rational R).den = R.den := rfl

/-- The Weyl arrow from a same-Levi continuation, on the original sections. -/
def arrow (C : A.Initial D.back) (p : Parameters b k) :
    (A.induced p).act.IntertwiningMap (B.induced p).act :=
  (D.move p).comp (C.arrow p)

theorem standard (C : A.Initial D.back) (p : Parameters b k) (h : A.χ p ∈ C.Ω)
    (J : StandardIntegral D.w (A.twisted p)) (c : ℂ)
    (ht : ∀ f, D.back.picture p (c • J.sameLevi f) = C.operators ⟨A.χ p,h⟩ (A.picture p f))
    (f : (A.induced p).Sec) :
    D.arrow C p f = c • B.D.map (D.identify p) (J.weyl f) := by
  have eq := C.arrow_eq p h (c • J.sameLevi) ht
  change D.move p (C.arrow p f) = c • D.move p (J.sameLevi f)
  rw [eq, ← map_smul]
  rfl

section Integrals
variable {Ω : Set (unramifiedCharacters A.ν)}
  (J : ∀ z : Ω, StandardIntegral D.w
    (A.A.twist z.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker A.ν z.val)))

/-- The original compact standard intertwining family before Weyl translation. -/
def compact (z : Ω) : A.Space →ₗ[ℂ] D.back.Space :=
  compactIntertwiningOperator A.D.split A.D.closed (J z).source K A.closed A.compact
    A.iwasawa A.ν A.continuous A.projection D.w.pullback.split D.w.pullback.closed
    (J z).target D.closed D.iwasawa D.projection z.val A.A (J z).op

theorem compact_apply (p : Parameters b k) (h : A.χ p ∈ Ω) (f : (A.induced p).Sec) :
    D.compact J ⟨A.χ p,h⟩ (A.picture p f) =
      D.back.picture p ((J ⟨A.χ p,h⟩).sameLevi f) := by
  exact congrArg (fun v : (A.induced p).Sec => D.back.picture p ((J ⟨A.χ p,h⟩).sameLevi v))
    ((A.picture p).toLinearEquiv.symm_apply_apply f)

variable (hA : A.EntireTwists) (R : RationalOperatorContinuationData Ω (D.compact J))
  (x : Parameters b k) (hx : ∀ᶠ p in _root_.nhds x, A.χ p ∈ Ω)

/-- Obtain the local intertwining law from the integral operators themselves. -/
def initial : A.Initial D.back :=
  let z : Ω := ⟨A.χ x,hx.self_of_nhds⟩
  Initial.ofInduced (J z).source (J z).target hA hA R x
    (hx.mono fun p hp => ⟨hp, (J ⟨A.χ p,hp⟩).sameLevi, fun f =>
      (D.compact_apply J p hp f).symm⟩)

/-- Normalize the standard family in compact coordinates, then apply the lift. -/
def normalized (a d : unramifiedRegularFunctions A.ν)
    (hd : ∀ z : Ω, d.val z.val ≠ 0) (p : Parameters b k) :
    (A.induced p).act.IntertwiningMap (B.induced p).act :=
  D.arrow ((D.initial J hA R x hx).regularRatio a d hd) p

theorem normalized_apply (a d : unramifiedRegularFunctions A.ν)
    (hd : ∀ z : Ω, d.val z.val ≠ 0) (p : Parameters b k) (h : A.χ p ∈ Ω)
    (f : (A.induced p).Sec) :
    D.normalized J hA R x hx a d hd p f =
      (a.val (A.χ p) / d.val (A.χ p)) •
        B.D.map (D.identify p) ((J ⟨A.χ p,h⟩).weyl f) := by
  apply D.standard _ p h (J ⟨A.χ p,h⟩)
  intro v
  let c := a.val (A.χ p) / d.val (A.χ p)
  exact (map_smul (D.back.picture p).toLinearEquiv c ((J ⟨A.χ p,h⟩).sameLevi v)).trans
    (congrArg (fun y : D.back.Space => c • y) (D.compact_apply J p h v).symm)

end Integrals

end WeylChange
end Langlands.Endoscopy.CoTempered.MainDiagram.Series
