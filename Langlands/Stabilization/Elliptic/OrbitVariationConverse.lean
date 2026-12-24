import Langlands.Stabilization.Elliptic.CocenterApproximation
import Langlands.Stabilization.Elliptic.TorusVariation

/-! # The converse direction of the orbit variation criterion -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj TensorProduct
open CategoryTheory.SemiCartesianMonoidalCategory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace OrbitVariationConverse

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

/-- The point of the algebraic closure underlying the geometric adeles. -/
abbrev incl : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F B)) ⟶
    (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)) :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : K →ₐ[F] B)).op

/-- The centralizer torus mapped into the inner form over the geometric adeles. -/
def torusImage (r : RegularDatum F G) : OverAdeles F r.a.torus.toGrp →* OverAdeles F G :=
  (r.ψ.toFun incl).toMonoidHom.comp (GroupScheme.affinePointsTarget r.a.torus.toGrp
    r.a.inclusion (CommAlgCat.of F B))

/-- The map of the preimage torus to the centralizer torus on geometric adelic points. -/
abbrev scMapB (r : RegularDatum F G) :
    OverAdeles F r.a.scTorus.toGrp →* OverAdeles F r.a.torus.toGrp :=
  GroupScheme.affinePointsTarget r.a.scTorus.toGrp (CommGroupScheme.groupHom r.a.scToTorus)
    (CommAlgCat.of F B)

/-- The map of the preimage torus to the centralizer torus on geometric points. -/
abbrev scMapK (r : RegularDatum F G) :
    Lie.AffinePoints r.a.scTorus.toGrp K →* Lie.AffinePoints r.a.torus.toGrp K :=
  GroupScheme.affinePointsTarget r.a.scTorus.toGrp (CommGroupScheme.groupHom r.a.scToTorus)
    (CommAlgCat.of F K)

/-- Conjugation of the algebraic-closure factor. -/
abbrev conj (X : GroupScheme (Spec (CommRingCat.of F))) (σ : Γ) :
    OverAdeles F X →* OverAdeles F X :=
  TensorGaloisPoint.conjugate F K (Adeles F) X σ

theorem transport_eq (r : RegularDatum F G) (t : OverAdeles F r.a.scTorus.toGrp) :
    r.transport t = torusImage r (scMapB r t) := by
  change r.ψ.toFun incl (t ≫ (CommGroupScheme.groupHom r.a.scToTorus ≫ r.a.inclusion).hom.hom) =
    r.ψ.toFun incl ((t ≫ (CommGroupScheme.groupHom r.a.scToTorus).hom.hom) ≫
      r.a.inclusion.hom.hom)
  rw [Category.assoc]
  rfl

theorem conj_affinePointsTarget {X Y : GroupScheme (Spec (CommRingCat.of F))} (f : X ⟶ Y)
    (σ : Γ) (x : OverAdeles F X) :
    conj Y σ (GroupScheme.affinePointsTarget X f (CommAlgCat.of F B) x) =
      GroupScheme.affinePointsTarget X f (CommAlgCat.of F B) (conj X σ x) := by
  simp only [conj, TensorGaloisPoint.conjugate, Lie.affineMap_apply,
    GroupScheme.affinePointsTarget_apply, Category.assoc]

theorem diag_affinePointsTarget {X Y : GroupScheme (Spec (CommRingCat.of F))} (f : X ⟶ Y)
    (x : Lie.AffinePoints X K) :
    GroupScheme.affinePointsTarget X f (CommAlgCat.of F B) (geometricDiagonal F X x) =
      geometricDiagonal F Y (GroupScheme.affinePointsTarget X f (CommAlgCat.of F K) x) := by
  simp only [geometricDiagonal, Lie.affineMap_apply, GroupScheme.affinePointsTarget_apply,
    Category.assoc]

theorem conj_diag (X : GroupScheme (Spec (CommRingCat.of F))) (σ : Γ)
    (x : Lie.AffinePoints X K) :
    conj X σ (geometricDiagonal F X x) =
      geometricDiagonal F X (Lie.affineMap X σ.toAlgHom x) := by
  unfold conj geometricDiagonal TensorGaloisPoint.conjugate
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  congr 1

/-- Points of the centralizer torus commute with the image of the regular element. -/
theorem torusImage_commute (r : RegularDatum F G)
    (hrep : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    (s : OverAdeles F r.a.torus.toGrp) :
    torusImage r s * geometricDiagonal F G r.geometricPoint =
      geometricDiagonal F G r.geometricPoint * torusImage r s := by
  have hP : geometricDiagonal F G r.geometricPoint =
      r.ψ.toFun incl (toUnit _ ≫ r.γ₀) := by
    unfold geometricDiagonal RegularDatum.geometricPoint
    rw [Lie.affineMap_apply, ← r.ψ.naturality, Category.comp_id]
    congr 1
    change incl ≫ (toUnit _ ≫ r.γ₀) = _
    rw [← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _
  have hmem : s ≫ r.a.inclusion.hom.hom ∈
      (r.G₀.pointCentralizer r.γ₀).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F B))) := by
    rw [← hrep.2]
    exact ⟨s, rfl⟩
  rw [hP]
  change r.ψ.toFun incl (s ≫ r.a.inclusion.hom.hom) * r.ψ.toFun incl (toUnit _ ≫ r.γ₀) =
    r.ψ.toFun incl (toUnit _ ≫ r.γ₀) * r.ψ.toFun incl (s ≫ r.a.inclusion.hom.hom)
  rw [← map_mul, ← map_mul]
  exact congrArg _ ((GroupScheme.mem_pointCentralizer _ _ _).mp hmem)

/-- The discrepancy relation of `ψ` on points over the geometric adeles: conjugating the
algebraic-closure factor of the image of a point equals conjugating by the image of a lift of the
discrepancy. -/
def ConjugatesByDiscrepancy (r : RegularDatum F G) : Prop :=
  ∀ (σ : Γ) (h : Lie.AffinePoints r.D K), r.IsDiscrepancy σ h →
    ∀ x : OverAdeles F r.G₀,
      conj G σ (r.ψ.toFun incl x) =
        r.derivedImage (geometricDiagonal F r.D h) * r.ψ.toFun incl (conj r.G₀ σ x) *
          (r.derivedImage (geometricDiagonal F r.D h))⁻¹

theorem conj_torusImage (r : RegularDatum F G) (hc : ConjugatesByDiscrepancy r) (σ : Γ)
    (h : Lie.AffinePoints r.D K) (hσ : r.IsDiscrepancy σ h) (s : OverAdeles F r.a.torus.toGrp) :
    conj G σ (torusImage r s) =
      r.derivedImage (geometricDiagonal F r.D h) * torusImage r (conj _ σ s) *
        (r.derivedImage (geometricDiagonal F r.D h))⁻¹ := by
  change conj G σ (r.ψ.toFun incl
    (GroupScheme.affinePointsTarget r.a.torus.toGrp r.a.inclusion (CommAlgCat.of F B) s)) = _
  rw [hc σ h hσ, conj_affinePointsTarget]
  rfl

theorem conj_derivedImage (r : RegularDatum F G) (σ : Γ) (g : OverAdeles F r.D) :
    conj G σ (r.derivedImage g) = r.derivedImage (conj r.D σ g) :=
  conj_affinePointsTarget r.d σ g

theorem comm_aux {M : Type*} [CommGroup M] (x t c w w' : M) :
    x * (t * c⁻¹) * (w * w'⁻¹) = w * t * x * (w' * c)⁻¹ := by
  simp only [mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The converse direction of the orbit variation criterion, from the cocenter approximation
and the discrepancy relation over the geometric adeles. -/
theorem hasFirstClass_conj_of_isTorusVariation (hAC : CocenterApproximationStatement)
    (r : RegularDatum F G) (hr : r.IsRegularElliptic) (hc : ConjugatesByDiscrepancy r)
    (γA : AdelicGroupPoints F G) (y : TorusAdeleH1 F r.a.scTorus) (hy : r.HasFirstClass γA y)
    (y' : TorusAdeleH1 F r.a.scTorus) (hv : IsTorusVariation r.a (y' / y)) :
    ∃ k : AdelicGroupPoints F G, r.HasFirstClass (k * γA * k⁻¹) y' := by
  obtain ⟨g, z, hz, hγ, hzy, hσ⟩ := hy
  obtain ⟨t, b, z'', hz'', -, -, hb, hbz, hz''y⟩ := hv
  obtain ⟨w, ε, u, k, hε, hk⟩ := hAC r hr t (fun σ => ⟨b σ, hb σ⟩) g
  obtain ⟨s, hs⟩ : ∃ s, s = geometricDiagonal F r.a.torus.toGrp w * t := ⟨_, rfl⟩
  have hk' : torusImage r s * r.derivedImage g =
      r.derivedImage u * TensorGaloisPoint.extend F K (Adeles F) G k := by
    rw [hs]
    exact hk
  have hu : r.derivedImage u = torusImage r s * r.derivedImage g *
      (TensorGaloisPoint.extend F K (Adeles F) G k)⁻¹ :=
    eq_mul_inv_of_mul_eq hk'.symm
  refine ⟨k, u, mulCocycle z z'', hz.mul hz'', ?_, ?_, ?_⟩
  · rw [hu, map_mul (TensorGaloisPoint.extend F K (Adeles F) G),
      map_mul (TensorGaloisPoint.extend F K (Adeles F) G),
      map_inv (TensorGaloisPoint.extend F K (Adeles F) G)]
    calc _ = torusImage r s * (r.derivedImage g * TensorGaloisPoint.extend F K (Adeles F) G γA *
          (r.derivedImage g)⁻¹) * (torusImage r s)⁻¹ := by group
      _ = _ := by rw [hγ, torusImage_commute r hr.2.2.2.2.2.1, mul_inv_cancel_right]
  · calc lcClass (mulCocycle z z'') (hz.mul hz'') = lcClass z hz * lcClass z'' hz'' := rfl
      _ = y' := by rw [hzy, hz''y, mul_div_cancel]
  · intro σ
    obtain ⟨h, tσ, hdisc, htσ, hmk⟩ := hσ σ
    refine ⟨h, tσ * b σ * geometricDiagonal F _ (ε σ), hdisc, ?_, ?_⟩
    · have hcu : r.derivedImage (conj r.D σ u) =
          r.derivedImage (geometricDiagonal F r.D h) * torusImage r (conj _ σ s) *
            (r.derivedImage (geometricDiagonal F r.D h))⁻¹ * r.derivedImage (conj r.D σ g) *
            (TensorGaloisPoint.extend F K (Adeles F) G k)⁻¹ := by
        rw [← conj_derivedImage, hu, map_mul, map_mul, map_inv,
          TensorGaloisPoint.conjugate_extend, conj_torusImage r hc σ h hdisc, conj_derivedImage]
      have e1 : r.derivedImage g * (r.derivedImage (conj r.D σ g))⁻¹ *
          r.derivedImage (geometricDiagonal F r.D h) = r.transport tσ := by
        rw [htσ, map_mul, map_mul, map_inv]
      change _ = r.derivedImage (u * (conj r.D σ u)⁻¹ * geometricDiagonal F r.D h)
      rw [map_mul r.derivedImage, map_mul r.derivedImage, map_inv r.derivedImage, hcu, hu]
      refine Eq.trans ?_ (show torusImage r s * (r.derivedImage g *
          (r.derivedImage (conj r.D σ g))⁻¹ * r.derivedImage (geometricDiagonal F r.D h)) *
          (torusImage r (conj _ σ s))⁻¹ = _ by group)
      rw [e1, transport_eq, transport_eq, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      rw [map_mul, map_mul, hb σ, diag_affinePointsTarget, hε σ, hs, map_mul (conj _ σ),
        conj_diag, map_mul (geometricDiagonal F r.a.torus.toGrp),
        map_inv (geometricDiagonal F r.a.torus.toGrp)]
      exact comm_aux _ _ _ _ _
    · have h1 : QuotientGroup.mk' (geometricDiagonal F r.a.scTorus.toGrp).range
          (geometricDiagonal F _ (ε σ)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨ε σ, rfl⟩
      rw [map_mul, map_mul, hmk, hbz, h1, mul_one]
      rfl

end OrbitVariationConverse

end Langlands.Stabilization.Elliptic
