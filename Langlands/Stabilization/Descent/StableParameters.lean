import Langlands.Stabilization.Descent.StableCorrespondence
import Mathlib.Topology.LocallyConstant.Basic

/-! # Twisted stable parameters and change of coordinates in MW VII.1 -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableParameters

open Field

/-- Coordinates of the pinned torus, the twisted centre, the fixed Weyl group
and the restricted roots. The parameter of a torus point and an origin
is presented with both of the identifications of VII.1.1. -/
structure Coordinates (k : Type) [Field k] where
  T : Type
  [torus : CommGroup T]
  theta : MulAut T
  Z : Subgroup T
  E : Type
  [centralAction : MulAction Z E]
  Mu : Type
  present : T → E → Mu
  onto : ∀ m, ∃ t e, present t e = m
  fibres : ∀ t e t' e', present t e = present t' e' ↔
    ∃ (z : Z) (s : T), t' = t * z.val * (s / theta s) ∧ e' = z⁻¹ • e
  W : Type
  [weylGroup : Group W]
  [finite : Finite W]
  act : W →* Equiv.Perm Mu
  gal : absoluteGaloisGroup k →* MulAut W
  base : absoluteGaloisGroup k →* Equiv.Perm Mu
  compatible : ∀ σ w m, base σ (act w m) = act (gal σ w) (base σ m)
  Root : Type
  [finiteRoot : Finite Root]
  norm : Root → T →* (AlgebraicClosure k)ˣ
  typeThree : Root → Prop
  reflection : Root → W
  central : Mu → Subgroup W
  generated : ∀ t e, central (present t e) = Subgroup.closure
    (reflection '' {α | (¬ typeThree α ∧ norm α t = 1) ∨
      (typeThree α ∧ norm α t = -1)})
  conjugate : ∀ m w a, a ∈ central m → w * a * w⁻¹ ∈ central (act w m)

attribute [instance] Coordinates.torus Coordinates.centralAction Coordinates.weylGroup
  Coordinates.finite Coordinates.finiteRoot

variable {k l : Type} [Field k] [Field l] {C : Coordinates k} {D : Coordinates l}

/-- Pairs satisfying (1) of VII.1.1, before choosing a positive system. -/
structure Pair (C : Coordinates k) where
  mu : C.Mu
  omega : absoluteGaloisGroup k → C.W
  continuous : IsLocallyConstant omega
  cocycle : ∀ σ τ, omega (σ * τ) = omega σ * C.gal σ (omega τ)
  fixes : ∀ σ, C.act (omega σ) (C.base σ mu) = mu

/-- Weyl conjugacy followed by equivalence at the target torus parameter. -/
def Related (x y : Pair C) : Prop :=
  ∃ w : C.W, C.act w x.mu = y.mu ∧ ∀ σ, ∃ a ∈ C.central y.mu,
    y.omega σ = a * (w * x.omega σ * C.gal σ w⁻¹)

/-- The conjugacy classes of VII.1.1, using (3) and (4)(iii). -/
def Stab (C : Coordinates k) : Type := Quot (@Related k _ C)

def Pair.classOf (x : Pair C) : Stab C := Quot.mk _ x

/-- A restriction on Galois groups, a map of torus parameters and an
embedding of Weyl groups intertwined up to a cocycle. -/
structure Change (C : Coordinates k) (D : Coordinates l) where
  restrict : absoluteGaloisGroup l →* absoluteGaloisGroup k
  continuous : Continuous restrict
  torus : C.Mu → D.Mu
  weyl : C.W →* D.W
  injective : Function.Injective weyl
  shift : absoluteGaloisGroup l → D.W
  locallyConstant : IsLocallyConstant shift
  cocycle : ∀ σ τ, shift (σ * τ) = shift σ * D.gal σ (shift τ)
  weylAct : ∀ w m, D.act (weyl w) (torus m) = torus (C.act w m)
  galAct : ∀ σ m, D.act (shift σ) (D.base σ (torus m)) = torus (C.base (restrict σ) m)
  twist : ∀ σ w, weyl (C.gal (restrict σ) w) * shift σ = shift σ * D.gal σ (weyl w)
  central : ∀ m a, a ∈ C.central m → weyl a ∈ D.central (torus m)

namespace Change

variable (f : Change C D)

/-- Apply VII.1.4 or multiply by the endoscopic cocycle as in VII.1.7. -/
def onPair (x : Pair C) : Pair D where
  mu := f.torus x.mu
  omega σ := f.weyl (x.omega (f.restrict σ)) * f.shift σ
  continuous := ((x.continuous.comp_continuous f.continuous).comp f.weyl).mul f.locallyConstant
  cocycle σ τ := by
    rw [map_mul, x.cocycle, map_mul, f.cocycle, map_mul, ← mul_assoc, mul_assoc
      (f.weyl (x.omega _)) _ (f.shift σ), f.twist]
    simp only [mul_assoc]
  fixes σ := by
    rw [map_mul, Equiv.Perm.mul_apply, f.galAct, f.weylAct, x.fixes]

theorem respects {x y : Pair C} (h : Related x y) : Related (f.onPair x) (f.onPair y) := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨f.weyl w, (f.weylAct w x.mu).trans (congrArg f.torus hw), fun σ => ?_⟩
  obtain ⟨a, ha, he⟩ := h (f.restrict σ)
  refine ⟨f.weyl a, f.central y.mu a ha, ?_⟩
  dsimp only [onPair]
  rw [he, map_mul, map_mul, map_mul]
  simp only [mul_assoc]
  rw [f.twist, map_inv]

/-- The induced map on conjugacy classes. -/
def onStab : Stab C → Stab D := Quot.map f.onPair (fun _ _ h => f.respects h)

/-- The restriction of VII.1.4 has no endoscopic twist and retains the
entire fixed Weyl group. -/
def IsRestriction : Prop := Function.Surjective f.weyl ∧ ∀ σ, f.shift σ = 1

/-- The change over a fixed field in VII.1.7 uses the inverse isomorphism
on torus parameters. -/
def IsEndoscopic {B : Coordinates k} (g : Change C B) : Prop :=
  g.restrict = MonoidHom.id _ ∧ Function.Bijective g.torus

end Change

end Langlands.Stabilization.Descent.StableParameters
