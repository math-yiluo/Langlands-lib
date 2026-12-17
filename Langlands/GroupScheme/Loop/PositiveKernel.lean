import Langlands.GroupScheme.Loop.DeepLifting
import Langlands.GroupScheme.Loop.PositiveJets
import Langlands.GroupScheme.Loop.JetQuotient
import Langlands.GroupScheme.Loop.PositiveDifferential
import Langlands.GroupScheme.Loop.SmoothGroupDimension

/-! # The positive loop quotient for a change of model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.GroupScheme.Loop.Jets

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
  {Q : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom Q.X.hom]
  {n : ℕ} {f : G ⟶ H}

local notation "κ" => CommRingCat.of K

private def quotientProjection (p : QuotientMap (hom n f) Q) :
    positive (k := κ) H ⟶ Q.affinePointFunctor where
  app A := GrpCat.ofHom (((group n H).affinePointsTarget p.π A).comp (projectPoint n H A))
  naturality A B i := by
    ext y
    change (projectPoint n H B ((positive (k := κ) H).map i y)) ≫ p.π.hom.hom =
      Q.affinePointMap i (projectPoint n H A y ≫ p.π.hom.hom)
    rw [projectPoint_natural, affinePointMap_apply, affinePointMap_apply, Category.assoc]

omit [IsAffineHom Q.X.hom] in
private theorem lift_kernel (hn : 0 < n) (p : QuotientMap (hom n f) Q)
    (hd : ∀ (A : CommAlgCat.{u} K) (y : (positive (k := κ) H).obj A),
      DiscCongruent H n A y → ∃ x : (positive (k := κ) G).obj A,
        G.affinePointsTarget f ((disc κ).obj A) x = y)
    (A : CommAlgCat.{u} K) (y : (positive (k := κ) H).obj A)
    (hy : (quotientProjection p).app A y = 1) :
    ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), Function.Injective i.hom ∧
      ∃ x : (positive (k := κ) G).obj B,
        G.affinePointsTarget f ((disc κ).obj B) x = (positive (k := κ) H).map i y := by
  obtain ⟨B, i, hi, x, hx⟩ := p.lift A (projectPoint n H A y) hy
  obtain ⟨z, hz⟩ := projectPoint_surjective n G B hn x
  let m : (positive (k := κ) G).obj B →* (positive (k := κ) H).obj B :=
    G.affinePointsTarget f ((disc κ).obj B)
  let w := (positive (k := κ) H).map i y
  have he : projectPoint n H B (w / m z) = 1 := by
    rw [map_div, div_eq_one]
    change projectPoint n H B ((positive (k := κ) H).map i y) =
      projectPoint n H B (G.affinePointsTarget f ((disc κ).obj B) z)
    rw [projectPoint_natural, projectPoint_target n B f, hz]
    exact hx.symm
  obtain ⟨t, ht⟩ := hd B _ (congruent n H B _ he)
  refine ⟨B, i, hi.injective, t * z, ?_⟩
  change m (t * z) = w
  change m t = w / m z at ht
  rw [map_mul, ht, div_mul_cancel]

private def positiveQuotient (hn : 0 < n) (p : QuotientMap (hom n f) Q)
    (hd : ∀ (A : CommAlgCat.{u} K) (y : (positive (k := κ) H).obj A),
      DiscCongruent H n A y → ∃ x : (positive (k := κ) G).obj A,
        G.affinePointsTarget f ((disc κ).obj A) x = y) : PositiveQuotient f Q where
  q := quotientProjection p
  kill A x := by
    change projectPoint n H A (G.affinePointsTarget f ((disc κ).obj A) x) ≫ p.π.hom.hom = 1
    rw [projectPoint_target]
    exact p.kill A _
  lift := lift_kernel hn p hd
  cover A hA z := by
    have := p.smooth
    have := p.surj
    obtain ⟨B, i, hi, hB, y, hy⟩ := lift_ff p.π A z
    obtain ⟨w, hw⟩ := projectPoint_surjective n H B hn y
    refine ⟨B, hB hA, i, hi, w, ?_⟩
    change projectPoint n H B w ≫ p.π.hom.hom = Q.affinePointMap i z
    rw [hw, hy]

private theorem tangent_lift (hn : 0 < n) (p : QuotientMap (hom n f) Q) (y : lieKernel Q K) :
    let D := CommAlgCat.of κ (DualNumber K)
    ∃ x : (positive (k := κ) H).obj D, (quotientProjection p).app D x = y.val := by
  obtain ⟨z, hz⟩ := Lie.targetMap_surjective_of_smooth p.π K p.smooth y
  let D := CommAlgCat.of κ (DualNumber K)
  obtain ⟨x, hx⟩ := projectPoint_surjective n H D hn z.val
  refine ⟨x, ?_⟩
  change projectPoint n H D x ≫ p.π.hom.hom = y.val
  rw [hx]
  exact congrArg Subtype.val hz

/-- Over any coefficient field the Lie rank of the smooth jet quotient
is the colength of the integral Lie map. -/
theorem exists_positiveQuotient_rank [IsCommMonObj H.X] (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f)) :
    ∃ (Q : GroupScheme (Spec κ)) (_ : IsCommMonObj Q.X) (_ : IsAffineHom Q.X.hom),
      Smooth Q.X.hom ∧ Nonempty (PositiveQuotient f Q) ∧
      lieColength f = (Module.finrank K (Additive (lieKernel Q K)) : ℕ∞) := by
  obtain ⟨d, hd⟩ := deepLifting f hf
  have hn : 0 < 1 + d := by omega
  obtain ⟨Q, hQ, hs, hc, ⟨p⟩⟩ := exists_quotient (hom (1 + d) f)
  let P := positiveQuotient hn p fun A y hy => by
    obtain ⟨x, hx, _⟩ := hd 1 A y hy
    exact ⟨x, hx⟩
  refine ⟨Q, hc, hQ, hs, ⟨P⟩, ?_⟩
  exact Differential.lieColength_eq P.q f (P.ker_iff hf _) (tangent_lift hn p)

/-- A finite jet quotient gives the positive loop quotient, with dimension
computed by differentiating over the dual numbers. -/
theorem exists_positiveQuotient [IsAlgClosed K] [IsCommMonObj H.X] (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f)) :
    ∃ Q : GroupScheme (Spec κ), IsCommMonObj Q.X ∧ IsAffineHom Q.X.hom ∧
      Smooth Q.X.hom ∧ Nonempty (PositiveQuotient f Q) ∧
      topologicalKrullDim Q.X.left = (↑(lieColength f) : WithBot ℕ∞) := by
  obtain ⟨Q, hc, hQ, hs, hP, hr⟩ := exists_positiveQuotient_rank f hf
  refine ⟨Q, hc, hQ, hs, hP, ?_⟩
  rw [Lie.topologicalKrullDim_eq_finrank_kernel, hr]
  simp

end Langlands.GroupScheme.Loop.Jets
