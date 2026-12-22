import Langlands.Endoscopy.Weighted.TorusLogCup
import Langlands.Endoscopy.Weighted.WeylLocalCup

/-! # Comparison of the logarithmic pairings on a Weyl twist -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology

variable {H G M U V A B R S : Type*} [Group H] [Group G] [CommGroup M]
  [MulDistribMulAction H M] [MulDistribMulAction G M]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex H U V} {L : TorusComplex H A B} {Y : TorusComplex H R S}
  {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S}

/-- Restrict the actions, with no regularity test on the new cochains. -/
def restrict (j : G →* H) (X : TorusComplex H U V) : TorusComplex G U V where
  act₀ := X.act₀.comp j
  act₁ := X.act₁.comp j
  d := X.d
  equivariant g := X.equivariant (j g)
  regular _ := True

def pull (j : G →* H) (x : (H → U) × V) : (G → U) × V := (x.1 ∘ j, x.2)

theorem cycle (j : G →* H) (hx : X.IsCycle x) : (restrict j X).IsCycle (pull j x) := by
  refine ⟨trivial, fun g h => ?_, fun g => hx.2.2 (j g)⟩
  change x.1 (j (g * h)) = _
  rw [map_mul]
  exact hx.2.1 _ _

def exponential (j : G →* H) (p : L.Map Y) : (restrict j L).Map (restrict j Y) where
  f₀ := p.f₀
  f₁ := p.f₁
  eq₀ g := p.eq₀ (j g)
  eq₁ g := p.eq₁ (j g)
  comm := p.comm
  regular _ _ := trivial

def log (j : G →* H) (t : TorusLogarithm p z) :
    TorusLogarithm (exponential j p) (pull j z) where
  l g := t.l (j g)
  s := t.s
  exp_l g := t.exp_l (j g)
  exp_s := t.exp_s

def evaluation (E : TorusLogCup X p M) (j : G →* H) (hj : ∀ g (a : M), j g • a = g • a) :
    TorusLogCup (restrict j X) (exponential j p) M where
  left := E.left
  right := E.right
  eq_left g a u := (E.eq_left (j g) a u).trans (hj _ _)
  eq_right g a v := (E.eq_right (j g) a v).trans (hj _ _)
  adj := E.adj

theorem cup_pull (E : TorusLogCup X p M) (j : G →* H) (hj : ∀ g (a : M), j g • a = g • a)
    (t : TorusLogarithm p z) (hz : Y.IsCycle z) (x : (H → U) × V) :
    ((evaluation E j hj).boundary (log j t) (cycle j hz)).cup (pull j x) =
      fun gh => (E.boundary t hz).cup x (j gh.1, j gh.2) := by
  funext ⟨g,h⟩
  have hc : ((log j t).c (cycle j hz) g h : p.f₀.ker) = t.c hz (j g) (j h) := by
    apply Subtype.ext
    change t.l (j g) * L.act₀ (j g) (t.l (j h)) / t.l (j (g * h)) = _
    rw [map_mul]
    rfl
  change E.left (t.b hz (j g)) (X.act₀ (j g) (x.1 (j h))) *
      E.right ((log j t).c (cycle j hz) g h) (X.act₁ (j (g * h)) x.2) = _
  rw [hc, map_mul j]
  rfl

section Comparison
variable {Γ N : Type} [Group Γ] [CommGroup N] [MulDistribMulAction H N]
  [MulDistribMulAction Γ N] (E : TorusLogCup X p N) (h₀ : Function.Surjective p.f₀)
  (h₁ : Function.Surjective p.f₁) (ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ)
  {j i : Γ →* H} (hj : ∀ g (a : N), j g • a = g • a)
  (hi : ∀ g (a : N), i g • a = g • a)

/-- Evaluate the restricted pairing on the two restricted representatives. -/
def value (j : Γ →* H) (hj : ∀ g (a : N), j g • a = g • a)
    (x : (H → U) × V) (z : (H → R) × S) : ℂˣ :=
  ((evaluation E j hj).pairing h₀ h₁ ι).pair (pull j x) (pull j z)

include hi hj in
theorem value_eq (t : TorusLogarithm p z) (hx : X.IsCycle x) (hz : Y.IsCycle z)
    (h : IsMulCoboundary₂ ((fun gh : Γ × Γ => (E.boundary t hz).cup x (j gh.1, j gh.2)) /
      (fun gh : Γ × Γ => (E.boundary t hz).cup x (i gh.1, i gh.2)))) :
    value E h₀ h₁ ι j hj x z = value E h₀ h₁ ι i hi x z := by
  have he : ((evaluation E j hj).boundary (log j t) (cycle j hz)).value (cycle j hx) =
      ((evaluation E i hi).boundary (log i t) (cycle i hz)).value (cycle i hx) := by
    rw [← cup_pull E j hj t hz x, ← cup_pull E i hi t hz x] at h
    exact (H2π_eq_iff _ _).mpr (coboundariesOfIsMulCoboundary₂ h).property
  change (evaluation E j hj).pair h₀ h₁ ι (pull j x) (pull j z) =
    (evaluation E i hi).pair h₀ h₁ ι (pull i x) (pull i z)
  rw [(evaluation E j hj).pair_eq h₀ h₁ ι (log j t) (cycle j hx) (cycle j hz),
    (evaluation E i hi).pair_eq h₀ h₁ ι (log i t) (cycle i hx) (cycle i hz), he]

variable {K I : Type*} [Group K] {ρ : K →* H} {α : Γ →* MulAut K} {m : CoxeterMatrix I}
  (T : Twist ρ j i α) (hm : ∀ k (a : N), ρ k • a = a)

include hj T hm in
theorem twist_action (g : Γ) (a : N) : i g • a = g • a := by
  rw [T.eq, mul_smul, hm, hj]

theorem comparison (cs : CoxeterSystem m K)
    (hp : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
      j g * ρ (cs.simple b) = ρ (cs.simple c) * j g)
    (hx : X.IsCycle x) (hz : Y.IsCycle z)
    (hn : ∀ b, ∃ u, X.IsCycle (x * X.boundary u) ∧
      Nonempty (ReflectionNorm X (ρ (cs.simple b)) (x * X.boundary u))) :
    value E h₀ h₁ ι j hj x z = value E h₀ h₁ ι i (twist_action hj T hm) x z := by
  let t : TorusLogarithm p z := ⟨fun g => (h₀ (z.1 g)).choose, (h₁ z.2).choose,
    fun g => (h₀ (z.1 g)).choose_spec, (h₁ z.2).choose_spec⟩
  exact value_eq E h₀ h₁ ι hj _ t hx hz
    (norm_coboundary cs T hm hj hp (E.boundary t hz) hx hn)

end Comparison
end Langlands.Endoscopy.Weighted.WeylCup
