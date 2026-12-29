import Langlands.Endoscopy.Weighted.ContinuousLogChange

/-! # Continuous classes under placement in a common Weyl action -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology BrauerComparison TorusCupBoundary

variable {W F Ω : Type} [Group W] [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]
  [MulDistribMulAction W Ωˣ] {π : W →* Gal(Ω/F)}
  (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m)
  {U V A B R S : Type*} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {X : TorusComplex W U V} {L : TorusComplex W A B}
  {Y : TorusComplex W R S} {p : L.Map Y} {x : (W → U) × V} {z : (W → R) × S}
  (hx : X.IsCycle x) (hz : Y.IsCycle z)
  (E : TorusLogCup X p Ωˣ) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)

namespace LocalLogs
variable {U' V' A' B' R' S' : Type*} [CommGroup U'] [CommGroup V'] [CommGroup A']
  [CommGroup B'] [CommGroup R'] [CommGroup S'] {X' : TorusComplex W U' V'}
  {L' : TorusComplex W A' B'} {Y' : TorusComplex W R' S'} {p' : L'.Map Y'}
  {y : (W → U') × V'} {w : (W → R') × S'}
  (E' : TorusLogCup X' p' Ωˣ) (h₀' : Function.Surjective p'.f₀) (h₁' : Function.Surjective p'.f₁)
  (g : X.Map X') (f : Y'.Map Y) (D : TorusLogCup.Adjoint E E' g f)

/-- The point in the target and the parameter in the source agree
with the transported representatives up to the indicated translations. -/
structure Translations (g : X.Map X') (f : Y'.Map Y) (x : (W → U) × V) (z : (W → R) × S)
    (y : (W → U') × V') (w : (W → R') × S') where
  u : U'
  v : R
  geom : g.push x = y * X'.boundary u
  dual : z = f.push w * Y.boundary v

include D in
/-- Transport across two maps with both representatives specified only
up to total boundaries. -/
theorem transport (r : LocalLogs π X p x z) (r' : LocalLogs π X' p' y w)
    (hy : X'.IsCycle y) (hw : Y'.IsCycle w) (B₀ : Translations g f x z y w) :
    r.value hx hz E h₀ h₁ hd ha = r'.value hy hw E' h₀' h₁' hd ha := by
  obtain ⟨u,v,hg,hf⟩ := B₀
  have d : LocalLogs π X p x (f.push w) :=
    { r with second := r'.second.comp f.f₀ }
  have d' : LocalLogs π X' p' (g.push x) w :=
    { r' with first := r.first.comp g.f₀ }
  have h₁x := g.cycle hx
  rw [hg] at h₁x
  have h₁z := hz
  rw [hf] at h₁z
  have r₁ : LocalLogs π X' p' (y * X'.boundary u) w := hg ▸ d'
  have r₂ : LocalLogs π X p x (f.push w * Y.boundary v) := hf ▸ r
  exact (congr hd ha r hx hz E h₀ h₁ r₂ hx h₁z rfl hf).trans
    ((dual_boundary hd ha d hx (f.cycle hw) E h₀ h₁ v h₁z r₂).symm.trans
    ((adjoint hd ha hx E h₀ h₁ E' h₀' h₁' g f D hw d d').trans
    ((congr hd ha d' (g.cycle hx) hw E' h₀' h₁' r₁ h₁x hw hg rfl).trans
      (geometric_boundary hd ha r' hy hw E' h₀' h₁' u h₁x r₁))))

end LocalLogs

namespace ExtendsAlong
variable {H : Type} [Group H] [MulDistribMulAction H Ωˣ]
  {U' V' A' B' R' S' : Type*} [CommGroup U'] [CommGroup V'] [CommGroup A']
  [CommGroup B'] [CommGroup R'] [CommGroup S'] {X' : TorusComplex H U' V'}
  {L' : TorusComplex H A' B'} {Y' : TorusComplex H R' S'} {p' : L'.Map Y'}
  {y : (H → U') × V'} {w : (H → R') × S'}
  (E' : TorusLogCup X' p' Ωˣ) (h₀' : Function.Surjective p'.f₀) (h₁' : Function.Surjective p'.f₁)
  (hy : X'.IsCycle y) (hw : Y'.IsCycle w)
  {j i : W →* H} (hj : ∀ g (a : Ωˣ), j g • a = g • a)
  (d : ExtendsAlong π j X' p' y w)

include d in
omit [Algebra.IsIntegral F Ω] [MulDistribMulAction W Ωˣ] [MulDistribMulAction H Ωˣ] in
theorem restricted :
    LocalLogs π (restrict j X') (exponential j p') (WeylCup.pull j y) (WeylCup.pull j w) :=
  ⟨d.first,d.second,d.geo₀,d.geo₁,d.dual₀,d.log₀,d.log₁⟩

/-- Homogenization after extension gives the same class for the restricted
factor set and for the cup calculated using restricted torus complexes. -/
theorem restriction :
    d.cupClass hy hw E' h₀' h₁' hd ha hj =
      d.restricted.value (cycle j hy) (cycle j hw) (evaluation E' j hj) h₀' h₁' hd ha := by
  let t := TorusLogCup.lift h₀' h₁' w
  have hc : IsMulCocycle₂ (fun q : W × W => (E'.boundary t hw).cup y (j q.1,j q.2)) := by
    rw [← cup_pull E' j hj t hw y]
    exact TorusCupBoundary.cup_cycle _ (cycle j hy)
  exact LocalLogs.of_log hd ha d.restricted (cycle j hy) (cycle j hw) (evaluation E' j hj)
    h₀' h₁' (log j t) (d.logarithm h₀' h₁') (d.square hy hw h₀' h₁' E') hc
    (cup_pull E' j hj t hw y)

variable {K I : Type*} [Group K] {m : CoxeterMatrix I} {ρ : K →* H} {α : W →* MulAut K}
  (T : Twist ρ j i α) (hm : ∀ k (a : Ωˣ), ρ k • a = a)

/-- Placement of representatives into the common action followed by
comparison with the untwisted reference, all in continuous H². -/
theorem placement (cs : CoxeterSystem m K)
    (hp : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
      j g * ρ (cs.simple b) = ρ (cs.simple c) * j g)
    (test : ∀ b, ReflectionTest E' (ρ (cs.simple b)) y w)
    (tw : ExtendsLocally π T.w) (r : LocalLogs π X p x z)
    (g : X.Map (restrict i X')) (f : (restrict i Y').Map Y)
    (D : TorusLogCup.Adjoint E (evaluation E' i (unit_twist T hj hm)) g f)
    (u : U') (v : R) (hg : g.push x = WeylCup.pull i y * (restrict i X').boundary u)
    (hf : z = f.push (WeylCup.pull i w) * Y.boundary v) :
    r.value hx hz E h₀ h₁ hd ha = d.cupClass hy hw E' h₀' h₁' hd ha hj := by
  let hi := unit_twist T hj hm
  let di := d.twist T tw hy hw
  have he := continuous_descent hd ha T hy hw E' h₀' h₁' hj hm cs hp test d tw
  exact (LocalLogs.transport hd ha hx hz E h₀ h₁ (evaluation E' i hi) h₀' h₁'
    g f D r di.restricted (cycle i hy) (cycle i hw) ⟨u,v,hg,hf⟩).trans
      ((restriction hd ha E' h₀' h₁' hy hw hi di).symm.trans he.symm)

end ExtendsAlong
end Langlands.Endoscopy.Weighted.WeylCup
