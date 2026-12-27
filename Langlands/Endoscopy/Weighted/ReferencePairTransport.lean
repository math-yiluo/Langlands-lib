import Langlands.Endoscopy.Weighted.ReferenceWordFrame

/-! # Comparing the reference pairings of two pinned diagrams -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology

variable {Γ Δ N : Type} [Group Γ] [Group Δ] [CommGroup N]
  [MulDistribMulAction Γ N] [MulDistribMulAction Δ N]

/-- The original logarithmic pairing and the two pairs of normalizer words
on the reference action. This carries no auxiliary root coordinates. -/
structure WordPair.{u,v,r,s,a,b,c,d,e,f} (Γ N : Type) [Group Γ] [CommGroup N] [MulDistribMulAction Γ N]
    (ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ) where
  U : Type u
  V : Type v
  R : Type r
  S : Type s
  A : Type a
  B : Type b
  [groupU : CommGroup U]
  [groupV : CommGroup V]
  [groupR : CommGroup R]
  [groupS : CommGroup S]
  [groupA : CommGroup A]
  [groupB : CommGroup B]
  X : TorusComplex Γ U V
  Y : TorusComplex Γ R S
  L : TorusComplex Γ A B
  p : L.Map Y
  h₀ : Function.Surjective p.f₀
  h₁ : Function.Surjective p.f₁
  E : TorusLogCup X p N
  x : (Γ → U) × V
  z : (Γ → R) × S
  hx : X.IsCycle x
  hz : Y.IsCycle z
  geom : WordFrame.{u,v,c,d} X x
  dual : WordFrame.{r,s,e,f} Y z

attribute [instance] WordPair.groupU WordPair.groupV WordPair.groupR WordPair.groupS
  WordPair.groupA WordPair.groupB

namespace WordPair
variable {ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ}
  {κ : H2 (Rep.ofMulDistribMulAction Δ N) →+ Additive ℂˣ}
  (P Q : WordPair Γ N ι)

def scalar : ℂˣ := (P.E.pairing P.h₀ P.h₁ ι).pair P.x P.z

/-- The group maps on the geometric and dual words run in opposite directions.
Their torus maps are adjoint on the period lattices. -/
structure Move where
  g : P.X.Map Q.X
  f : Q.Y.Map P.Y
  adj : TorusLogCup.Adjoint P.E Q.E g f
  geom : P.geom.Transport Q.geom g
  dual : Q.dual.Transport P.dual f

variable {P Q} (T : P.Move Q)

include T in
theorem Move.scalar_eq : P.scalar = Q.scalar := by
  have hx := Q.hx
  have hz := P.hz
  rw [T.geom.boundary] at hx
  rw [T.dual.boundary] at hz
  unfold scalar
  rw [T.dual.boundary, (P.E.pairing P.h₀ P.h₁ ι).change_right _ _ _ P.hx
    (T.f.cycle Q.hz) hz, T.adj.natural P.h₀ P.h₁ Q.h₀ Q.h₁ ι _ _ P.hx Q.hz,
    T.geom.boundary, (Q.E.pairing Q.h₀ Q.h₁ ι).change_left _ _ _ (T.g.cycle P.hx) Q.hz hx]

variable (P) (j : Δ →* Γ) (hj : ∀ g (a : N), j g • a = g • a)

/-- View both words, their logarithms and the pairing on a second group. -/
def reindex (κ : H2 (Rep.ofMulDistribMulAction Δ N) →+ Additive ℂˣ) : WordPair Δ N κ where
  U := P.U
  V := P.V
  R := P.R
  S := P.S
  A := P.A
  B := P.B
  X := restrict j P.X
  Y := restrict j P.Y
  L := restrict j P.L
  p := exponential j P.p
  h₀ := P.h₀
  h₁ := P.h₁
  E := evaluation P.E j hj
  x := pull j P.x
  z := pull j P.z
  hx := cycle j P.hx
  hz := cycle j P.hz
  geom := P.geom.restrictTo j
  dual := P.dual.restrictTo j

/-- Compatibility of the two class evaluations on all pulled two-cocycles. -/
def Preserves (ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ)
    (κ : H2 (Rep.ofMulDistribMulAction Δ N) →+ Additive ℂˣ) : Prop :=
  ∀ (c : Γ × Γ → N) (d : Δ × Δ → N) (hc : IsMulCocycle₂ c) (hd : IsMulCocycle₂ d),
    d = (fun w => c (j w.1,j w.2)) →
    ι (H2π _ (cocyclesOfIsMulCocycle₂ hc)) = κ (H2π _ (cocyclesOfIsMulCocycle₂ hd))

theorem preserves_id : Preserves (MonoidHom.id Γ) ι ι := by
  rintro c _ hc hd rfl
  rfl

theorem scalar_reindex (hi : Preserves j ι κ) : P.scalar = (P.reindex j hj κ).scalar := by
  let t := TorusLogCup.lift P.h₀ P.h₁ P.z
  change P.E.pair P.h₀ P.h₁ ι P.x P.z =
    (evaluation P.E j hj).pair P.h₀ P.h₁ κ (pull j P.x) (pull j P.z)
  rw [P.E.pair_eq P.h₀ P.h₁ ι t P.hx P.hz,
    (evaluation P.E j hj).pair_eq P.h₀ P.h₁ κ (log j t) (cycle j P.hx) (cycle j P.hz)]
  exact congrArg Additive.toMul (hi _ _ _ _ (cup_pull P.E j hj t P.hz P.x))

/-- Data for comparison even when the two actions use different groups. -/
structure Comparison (Q : WordPair Δ N κ) where
  map : Δ →* Γ
  coeff : ∀ g (a : N), map g • a = g • a
  invariant : Preserves map ι κ
  move : (P.reindex map coeff κ).Move Q

variable {P} {Q' : WordPair Δ N κ}

theorem Comparison.scalar_eq (C : P.Comparison Q') : P.scalar = Q'.scalar :=
  (P.scalar_reindex C.map C.coeff C.invariant).trans C.move.scalar_eq

end WordPair
end Langlands.Endoscopy.Weighted.WeylCup
