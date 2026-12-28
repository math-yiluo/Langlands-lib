import Langlands.Endoscopy.Weighted.DiagramPairExponential

/-! # Transfer of the logarithmic action to the dual torus -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
open Nonstandard DiagramRootSymmetry DiagramAmbient Principal RootSigns Multiplicative
open scoped Classical
set_option maxHeartbeats 1400000

variable {I X Y F K : Type} [AddCommGroup X] [AddCommGroup Y] [CommGroup F] [CommGroup K]
  {Λ A B M N : Type*} [Group Λ] [CommGroup A] [CommGroup B] [CommGroup M] [CommGroup N]
  {Z : TorusComplex Λ A B} {Z' : TorusComplex Λ M N} {Q : RootDatum I X Y}
  {U : AbsoluteTorus Q Z F} {V : AbsoluteTorus Q Z' K}
  {e : Z.Map Z'} {w : F →* K}

namespace ScalarMap
variable (E : U.ScalarMap V e w)
include E

/-- Scalar compatibility on the whole coroot lattice. -/
theorem eval (y : Q.flip.rootSpan ℤ) (t : F) : e.f₀ (U.eval y t) = V.eval y (w t) := by
  change e.f₀ (((U.co t).toAdd y).toMul) = ((V.co (w t)).toAdd y).toMul
  refine Submodule.span_induction (R := ℤ) (s := Set.range Q.flip.root)
    (p := fun z hz => e.f₀ (((U.co t).toAdd ⟨z,hz⟩).toMul) =
      ((V.co (w t)).toAdd ⟨z,hz⟩).toMul) ?_ ?_ ?_ ?_ y.property
  · rintro _ ⟨k,rfl⟩
    exact E.coroot k t
  · change e.f₀ (((U.co t).toAdd 0).toMul) = ((V.co (w t)).toAdd 0).toMul
    simp
  · intro u v hu hv eu ev
    change e.f₀ (U.eval ((⟨u,hu⟩ : Q.flip.rootSpan ℤ) + ⟨v,hv⟩) t) = V.eval
      ((⟨u,hu⟩ : Q.flip.rootSpan ℤ) + ⟨v,hv⟩) (w t)
    rw [eval_add,eval_add,map_mul,show e.f₀ (U.eval ⟨u,hu⟩ t) = V.eval ⟨u,hu⟩ (w t) from eu,
      show e.f₀ (U.eval ⟨v,hv⟩ t) = V.eval ⟨v,hv⟩ (w t) from ev]
  · intro n u hu eu
    change e.f₀ (((U.co t).toAdd (n • (⟨u,hu⟩ : Q.flip.rootSpan ℤ))).toMul) =
      ((V.co (w t)).toAdd (n • (⟨u,hu⟩ : Q.flip.rootSpan ℤ))).toMul
    rw [map_zsmul (U.co t).toAdd,map_zsmul (V.co (w t)).toAdd,toMul_zsmul,toMul_zsmul,map_zpow,eu]

/-- Scalar compatibility on the whole character lattice of the adjoint torus. -/
theorem character (x : Q.rootSpan ℤ) (v : B) :
    V.ad (e.f₁ v) (ofAdd x) = w (U.ad v (ofAdd x)) := by
  refine Submodule.span_induction (R := ℤ) (s := Set.range Q.root)
    (p := fun z hz => V.ad (e.f₁ v) (ofAdd ⟨z,hz⟩) = w (U.ad v (ofAdd ⟨z,hz⟩)))
    ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨k,rfl⟩
    exact E.root k v
  · change V.ad (e.f₁ v) 1 = w (U.ad v 1)
    simp
  · intro u v' hu hv eu ev
    change V.ad (e.f₁ v) (ofAdd ((⟨u,hu⟩ : Q.rootSpan ℤ) + ⟨v',hv⟩)) =
      w (U.ad v (ofAdd ((⟨u,hu⟩ : Q.rootSpan ℤ) + ⟨v',hv⟩)))
    rw [ofAdd_add,map_mul,map_mul,map_mul,eu,ev]
  · intro n u hu eu
    change V.ad (e.f₁ v) (ofAdd (n • (⟨u,hu⟩ : Q.rootSpan ℤ))) =
      w (U.ad v (ofAdd (n • (⟨u,hu⟩ : Q.rootSpan ℤ))))
    rw [ofAdd_zsmul,map_zpow,map_zpow,map_zpow,eu]

/-- The action identity descends along a surjective scalar map and a
surjection in degree one. -/
theorem acts (hw : Function.Surjective w) (he : Function.Surjective e.f₁)
    {h : Λ} {f : X ≃ₗ[ℤ] X} {g : Y ≃ₗ[ℤ] Y} (ha : U.Acts h f g) : V.Acts h f g where
  co y z hy t := by
    obtain ⟨u,rfl⟩ := hw t
    rw [← E.eval,← e.eq₀,ha.co y z hy,E.eval]
  ad y z hy v := by
    obtain ⟨u,rfl⟩ := he v
    rw [← e.eq₁,E.character,ha.ad y z hy,E.character]

variable {J : Type*} {o : RootSigns Λ J} {δ : Λ →* MulAut F} {δ' : Λ →* MulAut K}
  {s : o.Coordinates δ Z} {s' : o.Coordinates δ' Z'} (a : Exponential s s' e w)
include a

theorem coroot_power (hw : Function.Surjective w) {j : J} {y : Q.flip.rootSpan ℤ} {n : ℤ}
    (hs : ∀ t, s.coroot j t = U.eval y (t ^ n)) (t : K) : s'.coroot j t = V.eval y (t ^ n) := by
  obtain ⟨u,rfl⟩ := hw t
  rw [← a.coroot,hs,E.eval,map_zpow]

theorem root_power (he : Function.Surjective e.f₁) {j : J} {x : Q.rootSpan ℤ} {n : ℤ}
    (hs : ∀ v, s.root j v = (U.ad v (ofAdd x)) ^ n) (v : N) :
    s'.root j v = (V.ad v (ofAdd x)) ^ n := by
  obtain ⟨u,rfl⟩ := he v
  rw [← a.root,hs,E.character,map_zpow]

end ScalarMap

variable {J : Type*} {o : RootSigns Λ J} {δ : Λ →* MulAut F} {δ' : Λ →* MulAut K}
  {s : o.Coordinates δ Z} {s' : o.Coordinates δ' Z'}

/-- The two lattice evaluations and their exponents at one signed index. -/
structure PowerCoordinates (U : AbsoluteTorus Q Z F) (s : o.Coordinates δ Z)
    (j : J) (y : Q.flip.rootSpan ℤ) (x : Q.rootSpan ℤ) (n m : ℤ) : Prop where
  coroot : ∀ t, s.coroot j t = U.eval y (t ^ n)
  root : ∀ v, s.root j v = (U.ad v (ofAdd x)) ^ m

theorem ScalarMap.powers (E : U.ScalarMap V e w) (a : Exponential s s' e w)
    (hw : Function.Surjective w) (he : Function.Surjective e.f₁)
    {j : J} {y : Q.flip.rootSpan ℤ} {x : Q.rootSpan ℤ} {n m : ℤ}
    (h : U.PowerCoordinates s j y x n m) : V.PowerCoordinates s' j y x n m :=
  ⟨E.coroot_power a hw h.coroot,E.root_power a he h.root⟩

end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
