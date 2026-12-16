import Langlands.GroupScheme.Rational.MaximalTorusTransporterDescentStatement
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Rational descent of cohomologous maximal-torus transporters -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme

namespace TorusTransporter

/-- The corrected transporter is fixed under any automorphism satisfying
this coboundary equation. -/
theorem fixed_of_cohomologous {A : Type*} [Group A] (σ : MulAut A) (g h n : A)
    (hc : h⁻¹ * σ h = n⁻¹ * (g⁻¹ * σ g) * σ n) :
    σ (h * n⁻¹ * g⁻¹) = h * n⁻¹ * g⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul.mp hc]
  group

/-- A point of a closed commutative subgroup belongs to its normalizer. -/
theorem point_mem_normalizer {B : Scheme.{u}} {D : CommGroupScheme B} {H : GroupScheme B}
    (f : D.toGrp ⟶ H) (hf : IsClosedSubgroup f) (t : Over.mk (𝟙 B) ⟶ D.X) :
    t ≫ f.hom.hom ∈ normalizerPoints f := by
  have := hf.mono
  exact torusNormalizer_le_normalizerPoints f
    ((SubgroupFunctor.range f).le_normalizer _ (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩))

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {T S S' : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F K
local notation "Gk" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "Tk" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "Sk" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "S'k" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S'
local notation "bc" => CategoryTheory.Functor.map (GroupScheme.baseChange b)

/-- Fixed rational points of the base change of an affine group descend
along arbitrary Galois field extensions. -/
theorem exists_rationalExtend_of_fixed [IsGalois F K] [IsAffineHom G.X.hom]
    (x : rationalPoints Gk) (hx : ∀ σ : K ≃ₐ[F] K, rationalConjugate F K G σ x = x) :
    ∃ a : rationalPoints G, rationalExtend F K G a = x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hfix : baseChangeCoeffEquiv F K G x ∈ GaloisPoint.fixedSubgroup F K G := fun σ => by
    rw [← baseChangeCoeffEquiv_rationalConjugate, hx σ]
  obtain ⟨y, hy⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K G _).mpr hfix
  refine ⟨(rationalCoeffEquiv F G).symm y, ?_⟩
  apply (baseChangeCoeffEquiv F K G).injective
  rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply, hy]

/-- Cohomology by a normalizing point gives a rational conjugator with
specified extension, together with its isomorphism of the original domains. -/
theorem exists_conjugacy_of_cohomologous [IsGalois F K] [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (j : S.toGrp ⟶ G) (j' : S'.toGrp ⟶ G)
    (hj : IsClosedSubgroup j) (hj' : IsClosedSubgroup j')
    (g h : rationalPoints Gk) (e : Tk ≅ Sk) (e' : Tk ≅ S'k)
    (hg : bc i ≫ ((Gk).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j)
    (hh : bc i ≫ ((Gk).innerIso h).hom = CommGroupScheme.groupHom e'.hom ≫ bc j')
    (n : rationalPoints Gk) (hn : n ∈ normalizerPoints (T := Tk) (bc i))
    (hc : ∀ σ : K ≃ₐ[F] K, h⁻¹ * rationalConjugate F K G σ h =
      n⁻¹ * (g⁻¹ * rationalConjugate F K G σ g) * rationalConjugate F K G σ n) :
    ∃ (a : rationalPoints G) (d : S.toGrp ≅ S'.toGrp),
      rationalExtend F K G a = h * n⁻¹ * g⁻¹ ∧ j ≫ (G.innerIso a).hom = d.hom ≫ j' := by
  obtain ⟨a, ha⟩ := exists_rationalExtend_of_fixed F K (G := G) (h * n⁻¹ * g⁻¹)
    (fun σ => fixed_of_cohomologous _ g h n (hc σ))
  obtain ⟨v, hv⟩ := hn
  have hg' : StarActionIndependence.IsConjugatingPoint (bc i) (bc j) g e := hg
  have hh' : StarActionIndependence.IsConjugatingPoint (bc i) (bc j') h e' := hh
  have hv' : StarActionIndependence.IsConjugatingPoint (bc i) (bc i) n v := hv
  let w := CommGroupScheme.groupIso (e.symm ≪≫ v.symm ≪≫ e')
  have hw : bc j ≫ ((Gk).innerIso (baseChangeBasePoint b G a)).hom = w.hom ≫ bc j' := by
    rw [← rationalExtend_eq_baseChangeBasePoint F K G, ha]
    exact hg'.inv.mul (hv'.inv.mul hh')
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
  have := hj.mono_overHom
  have := hj'.mono_overHom
  exact ⟨a, subgroupConjugacyIsoOfBaseChange b j j' a w hw, ha,
    (subgroupConjugacyIsoOfBaseChange_hom_comp b j j' a w hw).symm⟩

/-- Torus-valued cohomology suffices. The last factor uses the Galois
action on the original torus before applying the embedding. -/
theorem subgroupConjugate_of_torus_cohomologous [IsGalois F K] [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (j : S.toGrp ⟶ G) (j' : S'.toGrp ⟶ G)
    (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j) (hj' : IsClosedSubgroup j')
    (g h : rationalPoints Gk) (e : Tk ≅ Sk) (e' : Tk ≅ S'k)
    (hg : bc i ≫ ((Gk).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j)
    (hh : bc i ≫ ((Gk).innerIso h).hom = CommGroupScheme.groupHom e'.hom ≫ bc j')
    (t : rationalPoints (baseChanged F K T.toGrp))
    (hc : ∀ σ : K ≃ₐ[F] K, h⁻¹ * rationalConjugate F K G σ h =
      (t ≫ (bc i).hom.hom)⁻¹ * (g⁻¹ * rationalConjugate F K G σ g) *
        (rationalConjugate F K T.toGrp σ t ≫ (bc i).hom.hom)) :
    SubgroupConjugate j j' := by
  have hn := point_mem_normalizer (D := Tk) (bc i) (hi.baseChange b) t
  obtain ⟨a, d, -, hd⟩ := exists_conjugacy_of_cohomologous F K i j j' hj hj' g h e e' hg hh
    (t ≫ (bc i).hom.hom) hn (fun σ => by
      rw [rationalConjugate_naturality F K i σ t]
      exact hc σ)
  exact ⟨a, d, hd⟩

end TorusTransporter

/-- Geometric transporter existence and rational descent for maximal tori. -/
theorem maximalTorusTransporterDescent : MaximalTorusTransporterDescentStatement.{u} := by
  intro F K _ _ _ _ _ G hG T S i j hi hj
  have := hG.isAffineHom
  constructor
  · have := hG.smooth
    have := hG.connectedSpace
    have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
    let b := algebraBaseMap F K
    have : Smooth ((GroupScheme.baseChange b).obj G).X.hom := by
      change Smooth (Limits.pullback.snd G.X.hom b)
      infer_instance
    have : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
      change IsAffineHom (Limits.pullback.snd G.X.hom b)
      infer_instance
    have := G.connectedSpace_baseChange_of_smooth_affine b
    exact maximalTorusConjugacy K ((GroupScheme.baseChange b).obj G)
      ((CommGroupScheme.baseChange b).obj T) ((CommGroupScheme.baseChange b).obj S)
      ((GroupScheme.baseChange b).map i) ((GroupScheme.baseChange b).map j)
      ((maximalTorusBaseChange F K G T i hi.1 hi.2.1).mp hi)
      ((maximalTorusBaseChange F K G S j hj.1 hj.2.1).mp hj)
  · intro S' j' hj' g h e e' hg hh n hn hc
    obtain ⟨a, d, -, hd⟩ := TorusTransporter.exists_conjugacy_of_cohomologous F K
      i j j' hj.2.1 hj'.2.1 g h e e' hg hh n hn hc
    exact ⟨a, d, hd⟩

end Langlands.GroupScheme
