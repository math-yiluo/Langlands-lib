import Langlands.AbelianScheme.Tate.FiniteMonodromy
import Langlands.AlgebraicGeometry.FiniteEtale.FixedPointSection

/-! # Torsion points fixed by the finite étale fundamental group come from sections -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.Tate

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)

/-- A field-valued point `s` of `S`, viewed as a morphism of the slice over `S` to the
terminal object. -/
def basePoint : Over.mk s ⟶ Over.mk (𝟙 S) := Over.homMk s (Category.comp_id s)

/-- The point `s` has exactly one lift to the terminal object of the slice. -/
lemma eq_basePoint (t : Over.mk s ⟶ Over.mk (𝟙 S)) : t = basePoint s := by
  apply Over.OverMorphism.ext
  exact (Category.comp_id _).symm.trans (Over.w t)

/-- Restriction of the `S`-points of a group scheme to the point `s`. -/
def pointRestriction (G : Grp (Over S)) : (Over.mk (𝟙 S) ⟶ G.X) →* (Over.mk s ⟶ G.X) where
  toFun x := basePoint s ≫ x
  map_one' := MonObj.comp_one _
  map_mul' x y := MonObj.comp_mul _ x y

@[simp]
lemma pointRestriction_apply (G : Grp (Over S)) (x : Over.mk (𝟙 S) ⟶ G.X) :
    pointRestriction s G x = basePoint s ≫ x := rfl

/-- Restriction to a point `s` that is an epimorphism of schemes is injective. -/
lemma pointRestriction_injective [Epi s] (G : Grp (Over S)) :
    Function.Injective (pointRestriction s G) := by
  intro x y h
  apply Over.OverMorphism.ext
  apply (cancel_epi s).mp
  exact congrArg CommaMorphism.left h

variable (hfin : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))

/-- Over a connected locally Noetherian base, with an algebraically closed geometric point `s`
that is an epimorphism of schemes and `n > 0` invertible on `S`, an `n`-torsion point at `s`
is fixed by the whole finite étale fundamental group at `s` exactly when it is the
restriction of an `S`-point. -/
theorem levelMonodromy_fixed_iff [ConnectedSpace S] [IsLocallyNoetherian S] [IsAlgClosed Ω]
    [Epi s] (y : Level A (Over.mk s) n) :
    (∀ g : FundamentalGroup s hfin, levelMonodromy s hfin htor A n hn hu g y = y) ↔
      ∃ x : Over.mk (𝟙 S) ⟶ A.toGrp.X,
        pointRestriction s A.toGrp x = (Additive.toMul y).val := by
  let k := (GroupScheme.Tate.kernelLevelEquiv A.toGrp (Over.mk s) n).symm y
  let incl := (GroupScheme.kernelι (GroupScheme.multiplication A.toGrp (n : ℤ))).hom.hom
  have hk : k.toMul ≫ incl = (Additive.toMul y).val := by
    have h2 := GroupScheme.kernelPointsEquiv_val
      (GroupScheme.multiplication A.toGrp (n : ℤ)) (Over.mk s) k.toMul
    have h3 : (GroupScheme.Tate.kernelLevelEquiv A.toGrp (Over.mk s) n) k = y :=
      AddEquiv.apply_symm_apply _ y
    exact h2.symm.trans (congrArg (fun z => (Additive.toMul z).val) h3)
  constructor
  · intro hy
    have hfix : ∀ g : FundamentalGroup s hfin,
        g • (show Fiber s (torsionCover htor A n hn hu) from k.toMul) = k.toMul := by
      intro g
      have h1 := kernelPoint_levelMonodromy s hfin htor A n hn hu g y
      rw [hy g] at h1
      exact h1.symm
    obtain ⟨σ, hσ1, hσ2⟩ := sectionOfFixedGeometricLift s hfin
      (torsionCover htor A n hn hu) k.toMul hfix
    refine ⟨Over.homMk (σ ≫ incl.left) ?_, ?_⟩
    · change (σ ≫ incl.left) ≫ A.toGrp.X.hom = 𝟙 _
      rw [Category.assoc, Over.w incl]
      exact hσ1
    · apply Over.OverMorphism.ext
      change s ≫ σ ≫ incl.left = (Additive.toMul y).val.left
      rw [← Category.assoc, hσ2]
      exact congrArg CommaMorphism.left hk
  · rintro ⟨x, hx⟩ g
    have hxn : x ^ n = 1 := by
      apply pointRestriction_injective s A.toGrp
      rw [map_pow, hx, map_one]
      exact (GroupScheme.Tate.mem_levelGroup A.toGrp (Over.mk s) n _).mp
        (Additive.toMul y).property
    let x' := (GroupScheme.kernelPointsEquiv (GroupScheme.multiplication A.toGrp (n : ℤ))
      (Over.mk (𝟙 S))).symm
        ⟨x, (GroupScheme.Tate.mem_levelGroup A.toGrp (Over.mk (𝟙 S)) n x).mpr hxn⟩
    have hx' : x' ≫ incl = x := by
      have := GroupScheme.kernelPointsEquiv_val
        (GroupScheme.multiplication A.toGrp (n : ℤ)) (Over.mk (𝟙 S)) x'
      rw [MulEquiv.apply_symm_apply] at this
      exact this.symm
    have hkx : k.toMul = basePoint s ≫ x' := by
      apply (cancel_mono incl).mp
      rw [hk, Category.assoc, hx', ← hx]
      rfl
    let f : cover (𝟙 S) ⟶ torsionCover htor A n hn hu := ObjectProperty.homMk x'
    let t : Fiber s (cover (𝟙 S)) := basePoint s
    have ht : g • t = t := eq_basePoint s _ |>.trans (eq_basePoint s t).symm
    have hgk : g • (show Fiber s (torsionCover htor A n hn hu) from k.toMul) = k.toMul := by
      have := smul_naturality s hfin f g t
      rw [ht] at this
      change g • (show Fiber s (torsionCover htor A n hn hu) from k.toMul) = _
      rw [hkx]
      exact this
    have h1 := kernelPoint_levelMonodromy s hfin htor A n hn hu g y
    apply (GroupScheme.Tate.kernelLevelEquiv A.toGrp (Over.mk s) n).symm.injective
    apply Additive.toMul.injective
    exact h1.trans hgk

end Langlands.AbelianScheme.Tate
