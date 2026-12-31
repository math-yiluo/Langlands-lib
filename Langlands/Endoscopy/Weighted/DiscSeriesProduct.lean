import Langlands.GroupScheme.AffinePointPiProducts
import Langlands.GroupScheme.Loop

/-! # Positive loops and loops over a finite product of coefficient algebras -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.PointTopology
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace Langlands.Endoscopy.Weighted.CyclicDisc

section Points
variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffine G.X.left]
  {A B : CommAlgCat.{u} R} {I : Type} (f : I → (A ⟶ B))

/-- Simultaneous restriction of points by a product decomposition of the algebra. -/
def points (hf : Function.Bijective (fun a : A => fun i => f i a)) :
    G.affinePoints A ≃* (I → G.affinePoints B) := by
  let e := AlgEquiv.ofBijective (AlgHom.pi (fun i => (f i).hom)) hf
  let m := MonoidHom.pi fun i => G.affinePointMap (f i)
  refine MulEquiv.ofBijective m ⟨?_,?_⟩
  · intro x y h
    apply G.affinePointEvaluation_injective A
    funext a
    apply hf.injective
    funext i
    change f i (G.affinePointEvaluation A x a) = f i (G.affinePointEvaluation A y a)
    rw [← G.affinePointEvaluation_map,← G.affinePointEvaluation_map]
    exact congrArg (fun z => G.affinePointEvaluation B z a) (congrFun h i)
  · intro x
    let y := AlgHom.pi fun i => (affineSchemePointEquiv R G.X B (x i)).toAlgHom
    refine ⟨(affineSchemePointEquiv R G.X A).symm
      (AlgPoint.ofAlgHom (e.symm.toAlgHom.comp y)),?_⟩
    funext i
    apply G.affinePointEvaluation_injective B
    funext a
    change G.affinePointEvaluation B (G.affinePointMap (f i) _) a = G.affinePointEvaluation B (x i) a
    rw [G.affinePointEvaluation_map,← G.affineSchemePointEquiv_evaluation,Equiv.apply_symm_apply]
    change e (e.symm (y a)) i = _
    rw [e.apply_symm_apply]
    exact G.affineSchemePointEquiv_evaluation B (x i) a

end Points

variable {K : CommRingCat.{u}} {A B : CommAlgCat.{u} K} {I : Type}
  (e : A ≃ₐ[K] (I → B))

/-- One coefficient projection. -/
def proj (i : I) : A ⟶ B := CommAlgCat.ofHom ((Pi.evalAlgHom K _ i).comp e.toAlgHom)

theorem disc_bijective :
    Function.Bijective (fun a : PowerSeries A => fun i => discMap (proj e i) a) := by
  have hc (a : PowerSeries A) (i : I) (n : ℕ) :
      PowerSeries.coeff n (discMap (proj e i) a) = e (PowerSeries.coeff n a) i :=
    PowerSeries.coeff_map (proj e i).hom.toRingHom n a
  constructor
  · intro a b h
    apply PowerSeries.ext
    intro n
    apply e.injective
    funext i
    rw [← hc,← hc]
    exact congrArg (PowerSeries.coeff n) (congrFun h i)
  · intro b
    refine ⟨PowerSeries.mk (fun n => e.symm fun i => PowerSeries.coeff n (b i)), ?_⟩
    funext i
    apply PowerSeries.ext
    intro n
    rw [hc,PowerSeries.coeff_mk,e.apply_symm_apply]

theorem punctured_bijective [Finite I] :
    Function.Bijective (fun a : LaurentSeries A => fun i => puncturedMap (proj e i) a) := by
  let := Fintype.ofFinite I
  constructor
  · intro a b h
    ext n
    apply e.injective
    funext i
    exact congrArg (fun x : LaurentSeries B => x.coeff n) (congrFun h i)
  · intro b
    let c (n : ℤ) := e.symm (fun i => (b i).coeff n)
    have hc : (Function.support c).IsPWO := by
      have hb : (⋃ i ∈ (Finset.univ : Finset I), (b i).support).IsPWO :=
        (Finset.isPWO_bUnion _).mpr fun i _ => (b i).isPWO_support
      apply hb.mono
      intro n hn
      by_contra h
      apply hn
      apply e.injective
      rw [map_zero]
      funext i
      change e (e.symm _) i = 0
      rw [e.apply_symm_apply]
      by_contra hi
      exact h (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_univ i,hi⟩⟩)
    refine ⟨⟨c,hc⟩,?_⟩
    funext i
    ext n
    exact congrFun (e.apply_symm_apply (fun j => (b j).coeff n)) i

variable (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine G.X.left]

/-- Positive loop points are computed separately on the branches. -/
def positiveEquiv : (positive G).obj A ≃* (I → (positive G).obj B) :=
  points G (fun i => (disc K).map (proj e i)) (disc_bijective e)

/-- Loop points are computed separately on the branches. -/
def loopEquiv [Finite I] : (loop G).obj A ≃* (I → (loop G).obj B) :=
  points G (fun i => (punctured K).map (proj e i)) (punctured_bijective e)

theorem positiveEquiv_apply (x : (positive G).obj A) (i : I) :
    positiveEquiv e G x i = (positive G).map (proj e i) x := rfl

theorem loopEquiv_apply [Finite I] (x : (loop G).obj A) (i : I) :
    loopEquiv e G x i = (loop G).map (proj e i) x := rfl

theorem loopEquiv_inclusion [Finite I] (x : (positive G).obj A) (i : I) :
    loopEquiv e G ((inclusion G).app A x) i = (inclusion G).app B (positiveEquiv e G x i) :=
  ConcreteCategory.congr_hom ((inclusion G).naturality (proj e i)).symm x

theorem integral_iff [Finite I] (x : (loop G).obj A) :
    x ∈ integral G A ↔ ∀ i, loopEquiv e G x i ∈ integral G B := by
  constructor
  · rintro ⟨a,rfl⟩ i
    exact ⟨_,(loopEquiv_inclusion e G a i).symm⟩
  · intro h
    choose a ha using h
    refine ⟨(positiveEquiv e G).symm a,?_⟩
    apply (loopEquiv e G).injective
    funext i
    change loopEquiv e G ((inclusion G).app A _) i = _
    rw [loopEquiv_inclusion,MulEquiv.apply_symm_apply]
    exact ha i

end Langlands.Endoscopy.Weighted.CyclicDisc
