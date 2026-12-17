import Langlands.Endoscopy.Weighted.TorusPairingCharacter
import Langlands.Endoscopy.LocalDuality.TorusDualityProof

/-! # Restriction of the transfer pairing to a descended torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal LocalDuality TwistedConjugacy StableOrbit

variable {Γ A W B U V U' V' : Type*} [Group Γ] [TopologicalSpace Γ]
  [CommGroup A] [MulDistribMulAction Γ A] [Group W] [TopologicalSpace W] [CommGroup B]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  {C : TorusComplex Γ U V} {D : TorusComplex W U' V'}

/-- Complex `[A → 1]` with discrete coefficients. -/
def torusClasses (Γ A : Type*) [Group Γ] [TopologicalSpace Γ] [CommGroup A]
    [MulDistribMulAction Γ A] : TorusComplex Γ A PUnit.{1} where
  act₀ := MulDistribMulAction.toMulAut Γ A
  act₁ := 1
  d := 1
  equivariant _ _ := Subsingleton.elim _ _
  regular := IsLocallyConstant

/-- Map of complexes induced by the descended torus embedding. -/
def KernelTorusMap.classMap (j : KernelTorusMap A C) : (torusClasses Γ A).Map C where
  f₀ := j.incl
  f₁ := 1
  eq₀ := j.equivariant
  eq₁ := by simp
  comm a := (j.killed a).symm
  regular := j.regular

namespace ClassPairing

variable {a : W →* MulAut B} {S : Subgroup B}
  (h : ∀ b, (∀ w, a w b = b) → b ∈ S) (β : S →* LocallyConstantH1 Γ A →* ℂˣ)
  {x : (Γ → A) × PUnit.{1}} {y : (W → PUnit.{1}) × B}

def cohomology (hx : (torusClasses Γ A).IsCycle x) : LocallyConstantH1 Γ A :=
  lcClass ⟨x.1, hx.2.1⟩ hx.1

def dualPoint (hy : (TorusComplex.points a).IsCycle y) : S :=
  ⟨y.2, h _ fun w => by
    have hw : 1 = y.2⁻¹ * a w y.2 := hy.2.2 w
    exact (inv_mul_eq_one.mp hw.symm).symm⟩

private def eval (x : (Γ → A) × PUnit.{1}) (y : (W → PUnit.{1}) × B) : ℂˣ := by
  classical
  exact if hx : (torusClasses Γ A).IsCycle x then
    if hy : (TorusComplex.points a).IsCycle y then β (dualPoint h hy) (cohomology hx) else 1 else 1

private theorem eval_eq (hx : (torusClasses Γ A).IsCycle x) (hy : (TorusComplex.points a).IsCycle y) :
    eval h β x y = β (dualPoint h hy) (cohomology hx) := by
  simp only [eval, dite_eq_left hx, dite_eq_left hy]

/-- Realize a pairing of fixed dual points and first cohomology on
representatives, including the descent laws for the two complexes. -/
def pairing : TorusComplex.Pairing (torusClasses Γ A) (TorusComplex.points a) where
  pair := eval h β
  mul_left x x' y hx hx' hxx hy := by
    rw [eval_eq h β hxx hy, eval_eq h β hx hy, eval_eq h β hx' hy]
    have he : cohomology hxx = cohomology hx * cohomology hx' := rfl
    rw [he, map_mul]
  mul_right x y y' hx hy hy' hyy := by
    rw [eval_eq h β hx hyy, eval_eq h β hx hy, eval_eq h β hx hy']
    have he : dualPoint h hyy = dualPoint h hy * dualPoint h hy' := rfl
    rw [he, map_mul, MonoidHom.mul_apply]
  change_left x y u hx hy hx' := by
    rw [eval_eq h β hx' hy, eval_eq h β hx hy]
    have he : cohomology hx = cohomology hx' := by
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨u, fun σ => ?_⟩
      change x.1 σ * (u⁻¹ * σ • u) = u⁻¹ * x.1 σ * σ • u
      ac_rfl
    rw [he]
  change_right x y u hx hy hy' := by
    rw [eval_eq h β hx hy', eval_eq h β hx hy]
    have he : dualPoint h hy' = dualPoint h hy := Subtype.ext (mul_one _)
    rw [he]

/-- Adjointness identifies the full restricted character with evaluation
at the projected endoscopic element. -/
theorem restrict (j : KernelTorusMap A C) (P : TorusComplex.Pairing C D) (q : V' →* B)
    (he : ∀ σ v, q (D.act₁ σ v) = a σ (q v)) (hd : ∀ u, q (D.d u) = 1)
    (hn : TorusComplex.Natural j.classMap (TorusComplex.projection D a q he hd) (pairing h β) P)
    {z : (W → U') × V'} (hz : D.IsCycle z) (s : S) (hs : s.val = q z.2) :
    j.character P hz = β s := by
  apply MonoidHom.ext
  rintro ⟨_, c, hc, rfl⟩
  let w : (Γ → A) × PUnit.{1} := (c.val, 1)
  have hw : (torusClasses Γ A).IsCycle w := ⟨hc, c.property, fun _ => Subsingleton.elim _ _⟩
  have hy := (TorusComplex.projection D a q he hd).cycle hz
  have hs' : dualPoint h hy = s := Subtype.ext hs.symm
  change j.character P hz (lcClass c hc) = β s (lcClass c hc)
  rw [j.character_class P hz c hc]
  exact (hn w _ hw hz).symm.trans ((eval_eq h β hw hy).trans (by rw [hs']; rfl))

end ClassPairing

open _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
universe u
variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

/-- The positive pairing in the compatibility (A.3.14) of Kottwitz–Shelstad. -/
def descendedTate (hT : IsTorus T.toGrp) :
    fixedDual (torusAction F K T) →* TorusH1 F K T →* ℂˣ :=
  (torusDuality F K T hT).1.2.2.2.exists.choose.toMonoidHom.comp (component (torusAction F K T))

theorem descendedTate_eq_iff (s : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ) :
    descendedTate F K T hT s y = v ↔ HasTorusValue F K T s y v :=
  (torusDuality F K T hT).1.2.2.2.exists.choose_spec s y v

theorem descendedTate_inv (s : fixedDual (torusAction F K T)) :
    (descendedTate F K T hT s⁻¹)⁻¹ = descendedTate F K T hT s := by
  rw [map_inv]
  apply MonoidHom.ext
  intro c
  exact inv_inv _

/-- Geometric dual points, before taking Galois invariants. -/
abbrev geometricDual (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Multiplicative (cocharacterLattice (baseChanged F K T)) →* ℂˣ

/-- Fix the underlying multiplication via the commutative group instance. -/
abbrev torusActions (W B : Type*) [Group W] [CommGroup B] := W →* MulAut B

/-- The torus pairing on the two complexes concentrated in a single degree. -/
def tateClassPairing (hT : IsTorus T.toGrp) (a : torusActions W (geometricDual F K T))
    (h : ∀ b, (∀ w, a w b = b) → b ∈ fixedDual (torusAction F K T)) :
    TorusComplex.Pairing (torusClasses (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
      (TorusComplex.points (Γ := W) (B' := geometricDual F K T) a) :=
  ClassPairing.pairing (Γ := K ≃ₐ[F] K) (A := affinePoints T.toGrp (CommAlgCat.of F K))
    (W := W) (B := geometricDual F K T) (a := a) (S := fixedDual (torusAction F K T))
    h (descendedTate F K T hT)

/-- Specialization to the geometric points of an algebraic torus over a
nonarchimedean local field and the canonical local invariant pairing. -/
theorem descendedTate_restrict {C₀ : TorusComplex (K ≃ₐ[F] K) U V}
    (j : KernelTorusMap (affinePoints T.toGrp (CommAlgCat.of F K)) C₀)
    (P : TorusComplex.Pairing C₀ D) (a : torusActions W (geometricDual F K T))
    (h : ∀ b, (∀ w, a w b = b) → b ∈ fixedDual (torusAction F K T))
    (q : V' →* geometricDual F K T) (he : ∀ σ v, q (D.act₁ σ v) = a σ (q v))
    (hd : ∀ u, q (D.d u) = 1)
    (hn : TorusComplex.Natural j.classMap (TorusComplex.projection (B' := geometricDual F K T) D a q he hd)
      (tateClassPairing F K T hT a h) P)
    {z : (W → U') × V'} (hz : D.IsCycle z) (s : fixedDual (torusAction F K T))
    (hs : s.val = q z.2) : j.character P hz = descendedTate F K T hT s := by
  unfold tateClassPairing at hn
  exact ClassPairing.restrict (Γ := K ≃ₐ[F] K) (A := affinePoints T.toGrp (CommAlgCat.of F K))
    (W := W) (B := geometricDual F K T) (a := a) (S := fixedDual (torusAction F K T))
    (C := C₀) (D := D) (z := z) h (descendedTate F K T hT)
    j P q he hd hn hz s hs

end Langlands.Endoscopy.Weighted
