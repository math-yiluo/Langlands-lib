import Langlands.Endoscopy.LieGlobal.StableTransport
import Langlands.Endoscopy.Weighted.LocalCompletedOrbits
import Langlands.Endoscopy.Weighted.WeightTwoDescent
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.FiniteOrderStableTorusReduction

/-! # Descent of the canonical transport of commutative Lie centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme GaloisPointComparison Weighted
open scoped Weighted.RationalLie

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

namespace TransportsLie

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {X Y : Additive (lieKernel G k)} {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ G}

local notation "b" => algebraBaseMap k K
local notation "B" => GroupScheme.baseChange b
local notation "H" => baseChanged k K G

local instance : IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

private theorem same_restriction (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    {g h : rationalPoints H}
    (hg : g • RationalLie.extend K X = RationalLie.extend K Y)
    (hh : h • RationalLie.extend K X = RationalLie.extend K Y) :
    (B).map i ≫ ((H).innerIso g).hom = (B).map i ≫ ((H).innerIso h).hom := by
  have hf : (h⁻¹ * g) • RationalLie.extend K X = RationalLie.extend K X := by
    rw [mul_smul, hg, ← hh, inv_smul_smul]
  obtain ⟨z, hz⟩ := (GeometricLie.upperMap_centralizer K i X hi (h⁻¹ * g)).mp hf
  have hfix : (B).map i ≫ ((H).innerIso (h⁻¹ * g)).hom = (B).map i := by
    rw [← hz]
    have hcomm : (((B).obj T.toGrp).innerIso z).hom = 𝟙 _ :=
      FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
        ((CommGroupScheme.baseChange b).obj T) z
    exact (innerIso_hom_comp ((B).map i) z).symm.trans (by rw [hcomm, Category.id_comp])
  rw [innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc] at hfix
  rw [← cancel_mono ((H).innerIso h).inv, hfix, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem conjugate {g : rationalPoints H}
    (hg : g • RationalLie.extend K X = RationalLie.extend K Y) (σ : K ≃ₐ[k] K) :
    rationalConjugate k K G σ g • RationalLie.extend K X = RationalLie.extend K Y := by
  have h := congrArg (Lie.baseChangeGaloisEquiv k K G σ) hg
  rwa [RationalLie.conjugate_smul, RationalLie.conjugate_extend, RationalLie.conjugate_extend] at h

private theorem descent_inner {S W : Scheme.{u}} (p : S ⟶ W) (a : S ⟶ S) (ha : a ≫ p = p)
    (A : GroupScheme W) (g h : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange p).obj A).X)
    (hh : h = baseChangeBasePoint a ((GroupScheme.baseChange p).obj A) g ≫
      (descentBaseChangeIso p a ha A).hom.hom.hom) :
    (GroupScheme.baseChange a).map (((GroupScheme.baseChange p).obj A).innerIso g).hom ≫
      (descentBaseChangeIso p a ha A).hom = (descentBaseChangeIso p a ha A).hom ≫
        (((GroupScheme.baseChange p).obj A).innerIso h).hom := by
  subst h
  exact descentBasePoint_innerIso p a ha A g

omit [IsAffineHom G.X.hom] in
private theorem inner_square (g : rationalPoints H) (σ : K ≃ₐ[k] K) :
    let a := galoisBaseMap k K σ
    let ha := galoisBaseMap_over k K σ
    (GroupScheme.baseChange a).map ((H).innerIso g).hom ≫ (descentBaseChangeIso b a ha G).hom =
      (descentBaseChangeIso b a ha G).hom ≫
        ((H).innerIso (rationalConjugate k K G σ g)).hom :=
  descent_inner b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G g
    (rationalConjugate k K G σ g) (rationalConjugate_eq_baseChange_descent k K σ g)

variable [LocallyOfFiniteType G.X.hom] [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom]

private theorem geometric_iso (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (hj : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j)
    {g : rationalPoints H} (hg : g • RationalLie.extend K X = RationalLie.extend K Y) :
    ∃ e : (B).obj T.toGrp ≅ (B).obj U.toGrp,
      e.hom ≫ (B).map j = (B).map i ≫ ((H).innerIso g).hom := by
  let a := (H).innerIso g
  have hx := Lie.elementCentralizer_isRepresentedBy_baseChange (K := K) X.toMul i hi
  have hy := (Lie.elementCentralizer_isRepresentedBy_baseChange (K := K) Y.toMul j hj).comp_iso a.symm
  have h : Lie.targetMap a.hom K (Lie.kernelFieldExtension (K := K) G X.toMul) =
      Lie.kernelFieldExtension (K := K) G Y.toMul := by
    rw [GradedNilpotent.smul_eq_targetMapLinear_innerIso] at hg
    exact congrArg Additive.toMul hg
  rw [Iso.symm_inv, ← h, Lie.elementCentralizer_comap_iso] at hy
  refine ⟨hx.isoOfIsRepresentedBy hy, ?_⟩
  apply (Iso.comp_inv_eq a).mp
  rw [Category.assoc]
  exact hx.isoOfIsRepresentedBy_hom_comp hy

omit [IsAffineHom T.toGrp.X.hom] in
private theorem compatible (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (hj : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j)
    {g : rationalPoints H} (hg : g • RationalLie.extend K X = RationalLie.extend K Y)
    (e : (B).obj T.toGrp ≅ (B).obj U.toGrp)
    (he : e.hom ≫ (B).map j = (B).map i ≫ ((H).innerIso g).hom) (σ : K ≃ₐ[k] K) :
    let a := galoisBaseMap k K σ
    let ha := galoisBaseMap_over k K σ
    (GroupScheme.baseChange a).map e.hom ≫ (descentBaseChangeIso b a ha U.toGrp).hom =
      (descentBaseChangeIso b a ha T.toGrp).hom ≫ e.hom := by
  intro a ha
  apply (Lie.elementCentralizer_isRepresentedBy_baseChange (K := K) Y.toMul j hj).hom_ext
  rw [Category.assoc, ← descentBaseChangeIso_naturality b a ha j, ← Category.assoc,
    ← Functor.map_comp, he, Functor.map_comp, Category.assoc, inner_square g σ,
    ← Category.assoc, descentBaseChangeIso_naturality b a ha i, Category.assoc,
    same_restriction hi (conjugate hg σ) hg, Category.assoc _ e.hom, he]

private theorem faithful {A C : GroupScheme (Spec (CommRingCat.of k))}
    {p q : A ⟶ C} (h : (B).map p = (B).map q) : p = q := by
  obtain ⟨h₁, h₂, h₃⟩ := fieldExtension_fpqc k K
  apply Grp.hom_ext
  apply (Over.pullback b).map_injective
  exact congrArg (fun f => f.hom.hom) h

end TransportsLie

open TransportsLie

theorem stableTransport : StableTransportStatement.{u} := by
  intro k _ K _ _ _ G _ _ T U _ _ X Y i j hi hj h
  let B := GroupScheme.baseChange (algebraBaseMap k K)
  let H := baseChanged k K G
  obtain ⟨z, hz⟩ := h
  obtain ⟨g, rfl⟩ := (baseChangeCoeffEquiv k K G).surjective z
  have hg := (GeometricLie.upper_smul_iff K X Y g).mpr hz
  obtain ⟨e, he⟩ := geometric_iso hi hj hg
  have hc := compatible hi hj hg e he
  let d := Descent.GaloisHom.iso e.hom hc
  have hd : B.map d.hom = e.hom := Descent.GaloisHom.baseChange_iso_hom e.hom hc
  constructor
  · refine ⟨d, ?_, ?_⟩
    · intro x hx
      exact (congrArg (fun p => p ≫ B.map j) hd).trans
        (he.trans (same_restriction hi hg ((GeometricLie.upper_smul_iff K X Y x).mpr hx)))
    · intro d' hd'
      apply Iso.ext
      apply faithful (K := K)
      rw [hd]
      exact (Lie.elementCentralizer_isRepresentedBy_baseChange (K := K) Y.toMul j hj).hom_ext
        ((hd' g hz).trans he.symm)
  · intro d' hd' A χ
    apply faithful (K := K)
    have hχ : (H.innerIso g).hom ≫ B.map χ = B.map χ := by
      rw [innerIso_hom_comp]
      have hcomm := FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
        ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj A) (g ≫ (B.map χ).hom.hom)
      exact (congrArg (fun p => B.map χ ≫ p) hcomm).trans (Category.comp_id _)
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hd' g hz, Category.assoc,
      hχ, Functor.map_comp]

end Langlands.Endoscopy.LieGlobal
