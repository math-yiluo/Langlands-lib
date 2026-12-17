import Langlands.Ngo.KostantContraction
import Langlands.Ngo.RegularOrbitLine

/-! # Specialization to regular points from the orbit of the section -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped Polynomial CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.KostantDilation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "T" => Functor.obj (algSpec (CommRingCat.of k)) (op (CommAlgCat.of k K))
local notation "L" => Functor.obj (algSpec (CommRingCat.of k)) (op (CommAlgCat.of k K[X]))
local notation "t" => IsLocalRing.closedPoint K

variable (k) in
private def specialize (c : K) : T ⟶ L :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    ((Polynomial.aeval c : K[X] →ₐ[K] K).restrictScalars k)).op

variable (k K) in
private def projection : L ⟶ T :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    ((Algebra.ofId K K[X]).restrictScalars k)).op

variable (k) in
private theorem specialize_projection (c : K) : specialize k c ≫ projection k K = 𝟙 T := by
  unfold specialize projection
  rw [← Functor.map_comp, ← (algSpec (CommRingCat.of k)).map_id (op (CommAlgCat.of k K))]
  apply congrArg (algSpec (CommRingCat.of k)).map
  apply Quiver.Hom.unop_inj
  ext d
  change Polynomial.aeval c (Polynomial.C d) = d
  simp

private def line (x y : Additive (lieKernel G K)) : L ⟶ vectorScheme G :=
  vectorPoints G K[X] (constLie G x + (Polynomial.X : K[X]) • constLie G y)

private theorem specialize_line (x y : Additive (lieKernel G K)) (c : K) :
    specialize k c ≫ line x y = vectorPoints G K (x + c • y) := by
  have he : evalLie G c (constLie G x + (Polynomial.X : K[X]) • constLie G y) = x + c • y := by
    rw [map_add, eval_smul, Polynomial.eval_X, eval_const, eval_const]
  rw [← he]
  exact (vectorPoints_naturality G ((Polynomial.aeval c : K[X] →ₐ[K] K).restrictScalars k)
    (constLie G x + (Polynomial.X : K[X]) • constLie G y)).symm

variable [IsAlgClosed K]

private theorem cofinite_specialize {Y : Over (Spec (CommRingCat.of k))} (f : L ⟶ Y)
    (U : Set Y.left) (hU : IsOpen U) (a : K) (ha : (specialize k a ≫ f).left t ∈ U) :
    ∀ᶠ c : K in Filter.cofinite, (specialize k c ≫ f).left t ∈ U := by
  have he (c : K) : (specialize k c ≫ f).left =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫ f.left := by
    rw [← Polynomial.coe_aeval_eq_evalRingHom]
    rfl
  simp only [he] at ha ⊢
  exact polynomial_points_cofinite f.left U hU a ha

variable {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum} {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

private theorem cofinite_image (hs : Smooth (sectionOrbit b ε).left)
    (x y : Additive (lieKernel G K)) (a : K) (ha : InImage (p := p) b ε (x + a • y)) :
    ∀ᶠ c : K in Filter.cofinite, InImage (p := p) b ε (x + c • y) := by
  unfold InImage at ha ⊢
  rw [← specialize_line x y a] at ha
  have hr := cofinite_specialize (line x y) (Set.range (sectionOrbit b ε).left)
    (sectionOrbit b ε).left.isOpenMap.isOpen_range a ha
  exact hr.mono fun c h => by rwa [specialize_line] at h

/-- The line through any point in the lowering direction meets the open
image away from a finite set of parameters. -/
theorem cofinite_lowering (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left)
    (x : Additive (lieKernel G K)) :
    ∀ᶠ c : K in Filter.cofinite, InImage (p := p) b ε
      (x + c • lieKernelMapLinear G (Algebra.ofId k K) (principalMinus p)) := by
  let f := lieKernelMapLinear G (Algebra.ofId k K) (principalMinus p)
  have hf : InImage (p := p) b ε (f + (0 : K) • x) := by
    rw [zero_smul, add_zero]
    apply mem_slice_image hε
    unfold InKostantSlice f
    rw [sub_self]
    exact Submodule.zero_mem _
  obtain ⟨a, ha, ha₀⟩ := ((cofinite_image hs f x 0 hf).and (Filter.eventually_cofinite_ne 0)).exists
  apply cofinite_image hs x f a⁻¹
  have hi := smul_image h hc hb hχ hε hs ha a⁻¹ (inv_ne_zero ha₀)
  rwa [smul_add, inv_smul_smul₀ ha₀, add_comm] at hi

private theorem cofinite_act_open (b : SchemeAction G (vectorScheme G))
    (g : T ⟶ G.X) (x y : Additive (lieKernel G K))
    (U : Set (vectorScheme G ⊗ T).left) (hU : IsOpen U)
    (h0 : (lift (b.act g (vectorPoints G K x)) (𝟙 T)).left t ∈ U) :
    ∀ᶠ c : K in Filter.cofinite, (lift (b.act g (vectorPoints G K (x + c • y))) (𝟙 T)).left t ∈ U := by
  let F := lift (b.act (projection k K ≫ g) (line x y)) (projection k K)
  have he (c : K) : specialize k c ≫ F = lift (b.act g (vectorPoints G K (x + c • y))) (𝟙 T) := by
    unfold F
    rw [comp_lift, b.naturality, specialize_line, ← Category.assoc, specialize_projection,
      Category.id_comp]
  simp only [← he]
  apply cofinite_specialize F U hU 0
  rwa [he, zero_smul, add_zero]

/-- A regular point in the nonpositive principal degrees is in the image
of the orbit map of the section. -/
theorem nonpos_image (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left)
    {x : Additive (lieKernel G K)}
    (hx : x ∈ Submodule.span K (lieKernelMapLinear G (Algebra.ofId k K) ''
      (↑(⨆ n : ℕ, principalGrade p (-(n : ℤ))) : Set _)))
    (hr : (vectorPoints G K x).left t ∈ lieRegularSet p b) : InImage (p := p) b ε x := by
  apply mem_sectionOrbit_of_closure hb hχ hε hs (vectorPoints G K x) hr
  intro g
  apply mem_closure_iff.mpr
  intro U hU h0
  let f := lieKernelMapLinear G (Algebra.ofId k K) (principalMinus p)
  obtain ⟨a, ha, ha'⟩ := ((cofinite_act_open b g x f U hU h0).and
    (cofinite_lowering h hc hb hχ hε hs x)).exists
  refine ⟨_, ha, ?_⟩
  obtain ⟨g', hg'⟩ := exists_act_section_of_mem (hχ.adjoint_hom b hb) hε.1
    (vectorPoints G K (x + a • f)) ha'
  unfold f at hg' ⊢
  rw [characteristic_line h hc hχ hx a] at hg'
  have hm := act_mem_orbitOver b ((vectorPoints G K x ≫ χ) ≫ ε) (g * g')
  rw [b.act_mul, hg'] at hm
  exact hm

end Langlands.Ngo.KostantDilation
