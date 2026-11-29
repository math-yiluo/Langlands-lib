import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentStatement
import Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra
import Langlands.AbelianScheme.Tate.ConnectedTorsionDetection
import Langlands.AbelianScheme.Tate.IntegralBaseChange
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.GroupScheme.Descent.EtaleCoverHomDescent
import Langlands.AlgebraicGeometry.LocallyNoetherianConnectedComponentOpenProof
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Étale descent of rational homomorphisms of abelian schemes over a connected base -/

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.AbelianScheme.ConnectedEtaleRationalHomDescent

/-! ### Invertible integers and torsion levels -/

/-- Invertibility of every positive integer pulls back along any scheme morphism. -/
theorem isUnit_index_of_hom {X Y : Scheme.{u}} (ψ : X ⟶ Y)
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(Y, ⊤))) :
    ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(X, ⊤)) := fun k => by
  simpa only [map_natCast] using (hu k).map ψ.appTop.hom

/-- The action on torsion points of a composite homomorphism is the composite action. -/
theorem levelMap_comp {S : Scheme.{u}} {G H K : Grp (Over S)} [IsCommMonObj G.X]
    [IsCommMonObj H.X] [IsCommMonObj K.X] (T : Over S) (f : G ⟶ H) (g : H ⟶ K) (n : ℕ)
    (x : GroupScheme.Tate.Level G T n) :
    GroupScheme.Tate.levelMap T (f ≫ g) n x =
      GroupScheme.Tate.levelMap T g n (GroupScheme.Tate.levelMap T f n x) := by
  apply GroupScheme.Tate.toSection_injective K T n
  change (Additive.toMul x).val ≫ (f ≫ g).hom.hom =
    ((Additive.toMul x).val ≫ f.hom.hom) ≫ g.hom.hom
  exact (Category.assoc _ _ _).symm

/-- Multiplication by `n` kills the level-`n` torsion points. -/
theorem levelMap_multiplication {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    (T : Over S) (n : ℕ) (x : GroupScheme.Tate.Level G T n) :
    GroupScheme.Tate.levelMap T (GroupScheme.multiplication G (n : ℤ)) n x = 0 := by
  apply GroupScheme.Tate.toSection_injective G T n
  change (Additive.toMul x).val ≫ (GroupScheme.multiplication G (n : ℤ)).hom.hom = 1
  rw [GroupScheme.points_multiplication, zpow_natCast]
  exact (GroupScheme.Tate.mem_levelGroup G T n _).mp (Additive.toMul x).property

/-! ### Rational composition -/

theorem smul_comp0 {Z : Scheme.{u}} {X Y Y' : AbelianScheme Z} (c : ℚ) (r : Hom0 X Y)
    (s : Hom0 Y Y') : comp0 _ _ _ (c • r) s = c • comp0 _ _ _ r s := by
  rw [map_smul, LinearMap.smul_apply]

theorem comp0_smul {Z : Scheme.{u}} {X Y Y' : AbelianScheme Z} (c : ℚ) (r : Hom0 X Y)
    (s : Hom0 Y Y') : comp0 _ _ _ r (c • s) = c • comp0 _ _ _ r s :=
  map_smul _ c s

/-- Solving a commuting square of rational homomorphisms for its second arrow. -/
theorem eq_comp0_of_square {Z : Scheme.{u}} {X X' Y Y' : AbelianScheme Z} (iX : X ≅ X')
    (iY : Y ≅ Y') {r : Hom0 X Y} {r' : Hom0 X' Y'}
    (h : comp0 _ _ _ r (homToHom0 iY.hom) = comp0 _ _ _ (homToHom0 iX.hom) r') :
    r' = comp0 _ _ _ (homToHom0 iX.inv) (comp0 _ _ _ r (homToHom0 iY.hom)) := by
  rw [h, ← comp0_assoc, comp0_homToHom0, Iso.inv_hom_id, homToHom0_id, id0_comp0]

/-! ### Integrality detected after pullback to a nonempty scheme -/

/-- Over a connected locally noetherian base on which every positive integer is
invertible, a rational homomorphism is actual as soon as its pullback to some
nonempty scheme is actual. -/
theorem exists_homToHom0_of_baseChange {W Z : Scheme.{u}} [IsLocallyNoetherian W]
    [ConnectedSpace W]
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(W, ⊤)))
    (b : Z ⟶ W) (z : Z) {A B : AbelianScheme W} (r : Hom0 A B)
    (χ : (baseChange b).obj A ⟶ (baseChange b).obj B)
    (hχ : rationalBaseChangeHom b r = homToHom0 χ) :
    ∃ f : A ⟶ B, homToHom0 f = r := by
  obtain ⟨n, hn, f, hf⟩ := Tate.exists_positive_integral_multiple r
  have huZ := isUnit_index_of_hom b hu
  have hbf : (baseChange b).map f = n • χ := by
    apply Tate.ofHom_injective huZ
    rw [← rationalBaseChangeHom_ofHom, hf, map_nsmul, map_nsmul]
    exact congrArg (n • ·) hχ
  let κ := Z.residueField z
  let Ω := AlgebraicClosure κ
  let t : Spec (CommRingCat.of Ω) ⟶ Z :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ Z.fromSpecResidueField z
  have hg : (Over.pullback b).mapGrp.map (groupHom f) =
      GroupScheme.multiplication ((baseChange b).obj A).toGrp (n : ℤ) ≫ groupHom χ := by
    rw [← Tate.groupHom_nsmul_id]
    change groupHom ((baseChange b).map f) = groupHom ((n • 𝟙 _) ≫ χ)
    rw [Preadditive.nsmul_comp, Category.id_comp, hbf]
  have hz : ∀ x : GroupScheme.Tate.Level A.toGrp ((Over.map b).obj (Over.mk t)) n,
      GroupScheme.Tate.levelMap ((Over.map b).obj (Over.mk t)) (groupHom f) n x = 0 := by
    intro x
    obtain ⟨x', rfl⟩ :=
      (GroupScheme.Tate.levelBaseChange b A.toGrp (Over.mk t) n).surjective x
    have hz' : GroupScheme.Tate.levelMap (Over.mk t)
        (GroupScheme.multiplication ((baseChange b).obj A).toGrp (n : ℤ) ≫ groupHom χ) n x' =
          0 := by
      rw [levelMap_comp, levelMap_multiplication, map_zero]
    rw [← GroupScheme.Tate.levelBaseChange_map]
    exact (congrArg _ ((congrArg (fun φ => GroupScheme.Tate.levelMap (Over.mk t) φ n x')
      hg).trans hz')).trans (GroupScheme.Tate.levelBaseChange b B.toGrp (Over.mk t) n).map_zero
  have hker := Tate.kernel_comp_eq_one_of_levelMap_eq_zero torsionFiniteEtale (t ≫ b) f n hn
    (hu ⟨n, hn, trivial⟩) hz
  let hniso := multiplication_isIsogeny_of_isUnit A n (hu ⟨n, hn, trivial⟩)
  let g : A ⟶ B := Additive.ofMul
    (GroupScheme.IsogenyFactorization.lift hniso (groupHom f) hker)
  have hfac : (n • 𝟙 A) ≫ g = f := by
    apply Additive.toMul.injective
    change groupHom (n • 𝟙 A) ≫ groupHom g = groupHom f
    rw [Tate.groupHom_nsmul_id]
    exact GroupScheme.IsogenyFactorization.fac hniso (groupHom f) hker
  have hng : n • g = f := by
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using hfac
  refine ⟨g, ?_⟩
  have hng' : n • homToHom0 g = n • r := by
    rw [← map_nsmul, hng]
    exact hf
  have hnr : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc := congrArg (fun s : Hom0 A B => (n : ℚ)⁻¹ • s) hng'
  simpa only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hnr, one_smul] using hc

/-! ### The square comparison on underlying schemes -/

section Square

variable {S W W' V : Scheme.{u}}

@[reassoc]
theorem hom_baseChangeCompIso_inv_fst (b : W ⟶ S) (c : V ⟶ W) (A : AbelianScheme S) :
    hom (baseChangeCompIso b c A).inv ≫ pullback.fst A.X.hom (c ≫ b) =
      pullback.fst ((baseChange b).obj A).X.hom c ≫ pullback.fst A.X.hom b :=
  GroupScheme.baseChangeCompIso_inv_fst b c A.toGrp

@[reassoc]
theorem hom_baseChangeCompIso_hom_fst (b : W ⟶ S) (c : V ⟶ W) (A : AbelianScheme S) :
    hom (baseChangeCompIso b c A).hom ≫ pullback.fst ((baseChange b).obj A).X.hom c ≫
        pullback.fst A.X.hom b = pullback.fst A.X.hom (c ≫ b) := by
  rw [← hom_baseChangeCompIso_inv_fst, ← Category.assoc, ← hom_comp, Iso.hom_inv_id, hom_id,
    Category.id_comp]

theorem hom_eqToHom_fst {u u' : V ⟶ S} (hu : u = u') (A : AbelianScheme S)
    (p : (baseChange u).obj A = (baseChange u').obj A) :
    hom (eqToHom p) ≫ pullback.fst A.X.hom u' = pullback.fst A.X.hom u := by
  subst hu
  rw [eqToHom_refl]
  exact Category.id_comp _

theorem hom_baseChangeSquareIso_fst (g : W ⟶ S) (g' : W' ⟶ S) (a : V ⟶ W) (a' : V ⟶ W')
    (h : a ≫ g = a' ≫ g') (A : AbelianScheme S) :
    hom (baseChangeSquareIso g g' a a' h A).hom ≫ pullback.fst ((baseChange g').obj A).X.hom a' ≫
        pullback.fst A.X.hom g' =
      pullback.fst ((baseChange g).obj A).X.hom a ≫ pullback.fst A.X.hom g := by
  have p : (baseChange (a ≫ g)).obj A = (baseChange (a' ≫ g')).obj A := by rw [h]
  have e1 := hom_baseChangeCompIso_hom_fst g' a' A
  have e2 := hom_eqToHom_fst h A p
  have e3 := hom_baseChangeCompIso_inv_fst g a A
  calc hom (baseChangeSquareIso g g' a a' h A).hom ≫
        pullback.fst ((baseChange g').obj A).X.hom a' ≫ pullback.fst A.X.hom g'
      = hom (baseChangeCompIso g a A).inv ≫ hom (eqToHom p) ≫
          (hom (baseChangeCompIso g' a' A).hom ≫ pullback.fst ((baseChange g').obj A).X.hom a' ≫
            pullback.fst A.X.hom g') := by
        simp only [baseChangeSquareIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, hom_comp,
          Category.assoc]
    _ = hom (baseChangeCompIso g a A).inv ≫ hom (eqToHom p) ≫ pullback.fst A.X.hom (a' ≫ g') :=
        congrArg (fun k => hom (baseChangeCompIso g a A).inv ≫ hom (eqToHom p) ≫ k) e1
    _ = hom (baseChangeCompIso g a A).inv ≫ pullback.fst A.X.hom (a ≫ g) :=
        congrArg (fun k => hom (baseChangeCompIso g a A).inv ≫ k) e2
    _ = pullback.fst ((baseChange g).obj A).X.hom a ≫ pullback.fst A.X.hom g := e3

theorem hom_baseChangeSquareIso_snd (g : W ⟶ S) (g' : W' ⟶ S) (a : V ⟶ W) (a' : V ⟶ W')
    (h : a ≫ g = a' ≫ g') (A : AbelianScheme S) :
    hom (baseChangeSquareIso g g' a a' h A).hom ≫ pullback.snd ((baseChange g').obj A).X.hom a' =
      pullback.snd ((baseChange g).obj A).X.hom a :=
  Over.w (groupHom (baseChangeSquareIso g g' a a' h A).hom).hom.hom

theorem hom_baseChange_map_fst (a : V ⟶ W) {A B : AbelianScheme W} (ψ : A ⟶ B) :
    hom ((baseChange a).map ψ) ≫ pullback.fst B.X.hom a = pullback.fst A.X.hom a ≫ hom ψ := by
  change ((Over.pullback a).map (groupHom ψ).hom.hom).left ≫ pullback.fst B.X.hom a = _
  simp only [Over.pullback_map_left, pullback.lift_fst]

/-- If two local homomorphisms commute with the square comparison over `V`, then
they take equal values on points of the two pullbacks with the same image in the
original abelian scheme lying over a common point of `V`. -/
theorem square_point_eq (g : W ⟶ S) (g' : W' ⟶ S) (a : V ⟶ W) (a' : V ⟶ W')
    (h : a ≫ g = a' ≫ g') {A B : AbelianScheme S}
    (φ : (baseChange g).obj A ⟶ (baseChange g).obj B)
    (φ' : (baseChange g').obj A ⟶ (baseChange g').obj B)
    (hφ : (baseChange a).map φ ≫ (baseChangeSquareIso g g' a a' h B).hom =
      (baseChangeSquareIso g g' a a' h A).hom ≫ (baseChange a').map φ')
    {Z : Scheme.{u}} (x : Z ⟶ pullback A.X.hom g) (y : Z ⟶ pullback A.X.hom g')
    (c : Z ⟶ V) (hx : x ≫ pullback.snd A.X.hom g = c ≫ a)
    (hy : y ≫ pullback.snd A.X.hom g' = c ≫ a')
    (hxy : x ≫ pullback.fst A.X.hom g = y ≫ pullback.fst A.X.hom g') :
    x ≫ hom φ ≫ pullback.fst B.X.hom g = y ≫ hom φ' ≫ pullback.fst B.X.hom g' := by
  let σ : Z ⟶ ((baseChange a).obj ((baseChange g).obj A)).X.left :=
    pullback.lift (f := ((baseChange g).obj A).X.hom) (g := a) x c hx
  let σ' : Z ⟶ ((baseChange a').obj ((baseChange g').obj A)).X.left :=
    pullback.lift (f := ((baseChange g').obj A).X.hom) (g := a') y c hy
  have hσx : σ ≫ pullback.fst ((baseChange g).obj A).X.hom a = x := pullback.lift_fst _ _ _
  have hσc : σ ≫ pullback.snd ((baseChange g).obj A).X.hom a = c := pullback.lift_snd _ _ _
  have hσy : σ' ≫ pullback.fst ((baseChange g').obj A).X.hom a' = y := pullback.lift_fst _ _ _
  have hσc' : σ' ≫ pullback.snd ((baseChange g').obj A).X.hom a' = c := pullback.lift_snd _ _ _
  have sqA := hom_baseChangeSquareIso_fst g g' a a' h A
  have sqB := hom_baseChangeSquareIso_fst g g' a a' h B
  have sndA := hom_baseChangeSquareIso_snd g g' a a' h A
  have cond : pullback.fst ((baseChange g').obj A).X.hom a' ≫ pullback.snd A.X.hom g' =
      pullback.snd ((baseChange g').obj A).X.hom a' ≫ a' := pullback.condition
  have hσ : σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom = σ' := by
    refine pullback.hom_ext (f := ((baseChange g').obj A).X.hom) (g := a') ?_ ?_
    · refine pullback.hom_ext (f := A.X.hom) (g := g') ?_ ?_
      · calc ((σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom) ≫
              pullback.fst ((baseChange g').obj A).X.hom a') ≫ pullback.fst A.X.hom g'
            = σ ≫ (hom (baseChangeSquareIso g g' a a' h A).hom ≫
              pullback.fst ((baseChange g').obj A).X.hom a' ≫ pullback.fst A.X.hom g') := by
              simp only [Category.assoc]
          _ = σ ≫ (pullback.fst ((baseChange g).obj A).X.hom a ≫ pullback.fst A.X.hom g) :=
              congrArg (σ ≫ ·) sqA
          _ = x ≫ pullback.fst A.X.hom g := by rw [← Category.assoc, hσx]
          _ = y ≫ pullback.fst A.X.hom g' := hxy
          _ = (σ' ≫ pullback.fst ((baseChange g').obj A).X.hom a') ≫ pullback.fst A.X.hom g' := by
              rw [hσy]
      · calc ((σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom) ≫
              pullback.fst ((baseChange g').obj A).X.hom a') ≫ pullback.snd A.X.hom g'
            = σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom ≫
              (pullback.fst ((baseChange g').obj A).X.hom a' ≫ pullback.snd A.X.hom g') := by
              simp only [Category.assoc]
          _ = σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom ≫
              (pullback.snd ((baseChange g').obj A).X.hom a' ≫ a') :=
              congrArg (fun k => σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom ≫ k) cond
          _ = σ ≫ (hom (baseChangeSquareIso g g' a a' h A).hom ≫
              pullback.snd ((baseChange g').obj A).X.hom a') ≫ a' := by
              simp only [Category.assoc]
          _ = σ ≫ pullback.snd ((baseChange g).obj A).X.hom a ≫ a' :=
              congrArg (fun k => σ ≫ k ≫ a') sndA
          _ = c ≫ a' := by rw [← Category.assoc, hσc]
          _ = y ≫ pullback.snd A.X.hom g' := hy.symm
          _ = (σ' ≫ pullback.fst ((baseChange g').obj A).X.hom a') ≫ pullback.snd A.X.hom g' := by
              rw [hσy]
    · calc (σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom) ≫
            pullback.snd ((baseChange g').obj A).X.hom a'
          = σ ≫ (hom (baseChangeSquareIso g g' a a' h A).hom ≫
            pullback.snd ((baseChange g').obj A).X.hom a') := Category.assoc _ _ _
        _ = σ ≫ pullback.snd ((baseChange g).obj A).X.hom a := congrArg (σ ≫ ·) sndA
        _ = c := hσc
        _ = σ' ≫ pullback.snd ((baseChange g').obj A).X.hom a' := hσc'.symm
  have mapA := hom_baseChange_map_fst a φ
  have mapA' := hom_baseChange_map_fst a' φ'
  have key := congrArg (fun k => σ ≫ hom k ≫ pullback.fst ((baseChange g').obj B).X.hom a' ≫
    pullback.fst B.X.hom g') hφ
  calc x ≫ hom φ ≫ pullback.fst B.X.hom g
      = σ ≫ (pullback.fst ((baseChange g).obj A).X.hom a ≫ hom φ) ≫ pullback.fst B.X.hom g := by
        rw [← hσx]; simp only [Category.assoc]
    _ = σ ≫ (hom ((baseChange a).map φ) ≫ pullback.fst ((baseChange g).obj B).X.hom a) ≫
          pullback.fst B.X.hom g := congrArg (fun k => σ ≫ k ≫ pullback.fst B.X.hom g) mapA.symm
    _ = σ ≫ hom ((baseChange a).map φ) ≫
          (pullback.fst ((baseChange g).obj B).X.hom a ≫ pullback.fst B.X.hom g) := by
        simp only [Category.assoc]
    _ = σ ≫ hom ((baseChange a).map φ) ≫ (hom (baseChangeSquareIso g g' a a' h B).hom ≫
          pullback.fst ((baseChange g').obj B).X.hom a' ≫ pullback.fst B.X.hom g') :=
        congrArg (fun k => σ ≫ hom ((baseChange a).map φ) ≫ k) sqB.symm
    _ = σ ≫ hom ((baseChange a).map φ ≫ (baseChangeSquareIso g g' a a' h B).hom) ≫
          pullback.fst ((baseChange g').obj B).X.hom a' ≫ pullback.fst B.X.hom g' := by
        simp only [hom_comp, Category.assoc]
    _ = σ ≫ hom ((baseChangeSquareIso g g' a a' h A).hom ≫ (baseChange a').map φ') ≫
          pullback.fst ((baseChange g').obj B).X.hom a' ≫ pullback.fst B.X.hom g' := key
    _ = (σ ≫ hom (baseChangeSquareIso g g' a a' h A).hom) ≫
          (hom ((baseChange a').map φ') ≫ pullback.fst ((baseChange g').obj B).X.hom a') ≫
            pullback.fst B.X.hom g' := by
        simp only [hom_comp, Category.assoc]
    _ = σ' ≫ (pullback.fst ((baseChange g').obj A).X.hom a' ≫ hom φ') ≫
          pullback.fst B.X.hom g' := by
        rw [hσ, mapA']
    _ = y ≫ hom φ' ≫ pullback.fst B.X.hom g' := by
        rw [← hσy]; simp only [Category.assoc]

end Square

/-! ### Spreading a common denominator across overlapping members -/

theorem rationalBaseChangeHom_homToHom0 {X Y : Scheme.{u}} (b : X ⟶ Y) {A B : AbelianScheme Y}
    (f : A ⟶ B) : rationalBaseChangeHom b (homToHom0 f) = homToHom0 ((baseChange b).map f) :=
  rationalBaseChangeHom_ofHom b f

/-- If a multiple `c • e₁` is actual on one member and the two members meet over
`S`, then `c • e₂` is actual on the other member. The overlap is tested on the
connected component of a common point in the fibre product. -/
theorem exists_homToHom0_of_meet {S : Scheme.{u}}
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    {W₁ W₂ : Scheme.{u}} [IsLocallyNoetherian W₁] [IsLocallyNoetherian W₂] [ConnectedSpace W₂]
    (g₁ : W₁ ⟶ S) (g₂ : W₂ ⟶ S) [LocallyOfFiniteType g₂] {A B : AbelianScheme S}
    (e₁ : Hom0 ((baseChange g₁).obj A) ((baseChange g₁).obj B))
    (e₂ : Hom0 ((baseChange g₂).obj A) ((baseChange g₂).obj B))
    (hcompat : ∀ (Z : Scheme.{u}) [IsLocallyNoetherian Z] [ConnectedSpace Z]
      (a : Z ⟶ W₁) (b : Z ⟶ W₂) (h : a ≫ g₁ = b ≫ g₂),
      comp0 _ _ _ (rationalBaseChangeHom a e₁)
          (homToHom0 (baseChangeSquareIso g₁ g₂ a b h B).hom) =
        comp0 _ _ _ (homToHom0 (baseChangeSquareIso g₁ g₂ a b h A).hom)
          (rationalBaseChangeHom b e₂))
    (c : ℚ) (φ₁ : (baseChange g₁).obj A ⟶ (baseChange g₁).obj B)
    (hφ₁ : homToHom0 φ₁ = c • e₁) (y₁ : W₁) (y₂ : W₂) (hy : g₁ y₁ = g₂ y₂) :
    ∃ φ₂ : (baseChange g₂).obj A ⟶ (baseChange g₂).obj B, homToHom0 φ₂ = c • e₂ := by
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ hy
  let V : (pullback g₁ g₂).Opens :=
    ⟨connectedComponent p,
      Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof _ p⟩
  have : ConnectedSpace (V : Scheme.{u}) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let a : (V : Scheme.{u}) ⟶ W₁ := V.ι ≫ pullback.fst g₁ g₂
  let b : (V : Scheme.{u}) ⟶ W₂ := V.ι ≫ pullback.snd g₁ g₂
  have hab : a ≫ g₁ = b ≫ g₂ := by
    simp only [a, b, Category.assoc, pullback.condition]
  let iA := baseChangeSquareIso g₁ g₂ a b hab A
  let iB := baseChangeSquareIso g₁ g₂ a b hab B
  have hr := eq_comp0_of_square iA iB (hcompat V a b hab)
  refine exists_homToHom0_of_baseChange (isUnit_index_of_hom g₂ hu) b
    ⟨p, mem_connectedComponent⟩ (c • e₂) (iA.inv ≫ (baseChange a).map φ₁ ≫ iB.hom) ?_
  calc rationalBaseChangeHom b (c • e₂) = c • rationalBaseChangeHom b e₂ := map_smul _ _ _
    _ = c • comp0 _ _ _ (homToHom0 iA.inv)
          (comp0 _ _ _ (rationalBaseChangeHom a e₁) (homToHom0 iB.hom)) := by rw [hr]
    _ = comp0 _ _ _ (homToHom0 iA.inv)
          (comp0 _ _ _ (rationalBaseChangeHom a (c • e₁)) (homToHom0 iB.hom)) := by
        rw [map_smul, smul_comp0, comp0_smul]
    _ = homToHom0 (iA.inv ≫ (baseChange a).map φ₁ ≫ iB.hom) := by
        rw [← hφ₁, rationalBaseChangeHom_homToHom0, comp0_homToHom0, comp0_homToHom0]

/-! ### Agreement of the integral numerators on the full overlap -/

/-- Local homomorphisms satisfying the actual square identity on every connected
locally noetherian common test agree on all points with equal image in the
original abelian scheme. The test is applied to the connected components of the
fibre product of the two members. -/
theorem point_eq_of_square {S W₁ W₂ : Scheme.{u}} [IsLocallyNoetherian W₁]
    (g₁ : W₁ ⟶ S) (g₂ : W₂ ⟶ S) [LocallyOfFiniteType g₂] {A B : AbelianScheme S}
    (φ₁ : (baseChange g₁).obj A ⟶ (baseChange g₁).obj B)
    (φ₂ : (baseChange g₂).obj A ⟶ (baseChange g₂).obj B)
    (hact : ∀ (V : Scheme.{u}) [IsLocallyNoetherian V] [ConnectedSpace V]
      (a : V ⟶ W₁) (b : V ⟶ W₂) (h : a ≫ g₁ = b ≫ g₂),
      (baseChange a).map φ₁ ≫ (baseChangeSquareIso g₁ g₂ a b h B).hom =
        (baseChangeSquareIso g₁ g₂ a b h A).hom ≫ (baseChange b).map φ₂)
    {Z : Scheme.{u}} (x : Z ⟶ pullback A.X.hom g₁) (y : Z ⟶ pullback A.X.hom g₂)
    (hxy : x ≫ pullback.fst A.X.hom g₁ = y ≫ pullback.fst A.X.hom g₂) :
    x ≫ hom φ₁ ≫ pullback.fst B.X.hom g₁ = y ≫ hom φ₂ ≫ pullback.fst B.X.hom g₂ := by
  have hc : (x ≫ pullback.snd A.X.hom g₁) ≫ g₁ = (y ≫ pullback.snd A.X.hom g₂) ≫ g₂ := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
      ← Category.assoc, ← Category.assoc, hxy]
  let c : Z ⟶ pullback g₁ g₂ := pullback.lift _ _ hc
  have hc1 : c ≫ pullback.fst g₁ g₂ = x ≫ pullback.snd A.X.hom g₁ := pullback.lift_fst _ _ _
  have hc2 : c ≫ pullback.snd g₁ g₂ = y ≫ pullback.snd A.X.hom g₂ := pullback.lift_snd _ _ _
  refine Scheme.hom_ext_of_forall _ _ (fun z => ?_)
  let V : (pullback g₁ g₂).Opens :=
    ⟨connectedComponent (c z),
      Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof _ (c z)⟩
  have : ConnectedSpace (V : Scheme.{u}) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  refine ⟨c ⁻¹ᵁ V, (mem_connectedComponent : c z ∈ connectedComponent (c z)), ?_⟩
  have hres : c ∣_ V ≫ V.ι = (c ⁻¹ᵁ V).ι ≫ c := morphismRestrict_ι c V
  have hsq : (V.ι ≫ pullback.fst g₁ g₂) ≫ g₁ = (V.ι ≫ pullback.snd g₁ g₂) ≫ g₂ := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hx' : ((c ⁻¹ᵁ V).ι ≫ x) ≫ pullback.snd A.X.hom g₁ =
      c ∣_ V ≫ V.ι ≫ pullback.fst g₁ g₂ := by
    rw [← Category.assoc (c ∣_ V), hres, Category.assoc (c ⁻¹ᵁ V).ι c, hc1, Category.assoc]
  have hy' : ((c ⁻¹ᵁ V).ι ≫ y) ≫ pullback.snd A.X.hom g₂ =
      c ∣_ V ≫ V.ι ≫ pullback.snd g₁ g₂ := by
    rw [← Category.assoc (c ∣_ V), hres, Category.assoc (c ⁻¹ᵁ V).ι c, hc2, Category.assoc]
  have hxy' : ((c ⁻¹ᵁ V).ι ≫ x) ≫ pullback.fst A.X.hom g₁ =
      ((c ⁻¹ᵁ V).ι ≫ y) ≫ pullback.fst A.X.hom g₂ := by
    rw [Category.assoc, Category.assoc, hxy]
  have key := square_point_eq g₁ g₂ (V.ι ≫ pullback.fst g₁ g₂) (V.ι ≫ pullback.snd g₁ g₂) hsq
    φ₁ φ₂ (hact V _ _ hsq) ((c ⁻¹ᵁ V).ι ≫ x) ((c ⁻¹ᵁ V).ι ≫ y) (c ∣_ V) hx' hy' hxy'
  simpa only [Category.assoc] using key

end Langlands.AbelianScheme.ConnectedEtaleRationalHomDescent

namespace Langlands.AbelianScheme

open ConnectedEtaleRationalHomDescent

/-- Étale descent of rational homomorphisms of abelian schemes over a connected
locally noetherian base on which every positive integer is invertible. -/
theorem connectedEtaleRationalHomDescent : ConnectedEtaleRationalHomDescentStatement.{u} := by
  intro S _ _ hu K W _ _ g hg hcov A B e hcompat
  have hlft : ∀ k, LocallyOfFiniteType (g k) := fun k => by have := hg k; infer_instance
  obtain ⟨k₀, y₀, -⟩ := hcov (Classical.arbitrary S)
  obtain ⟨N, hN, φ₀, hφ₀⟩ := Tate.exists_positive_integral_multiple (e k₀)
  have hgood₀ : ∃ φ : (baseChange (g k₀)).obj A ⟶ (baseChange (g k₀)).obj B,
      homToHom0 φ = (N : ℚ) • e k₀ :=
    ⟨φ₀, by rw [Nat.cast_smul_eq_nsmul ℚ]; exact hφ₀⟩
  have hprop : ∀ (k l : K) (y : W k) (y' : W l), g k y = g l y' →
      (∃ φ : (baseChange (g k)).obj A ⟶ (baseChange (g k)).obj B,
        homToHom0 φ = (N : ℚ) • e k) →
      ∃ φ : (baseChange (g l)).obj A ⟶ (baseChange (g l)).obj B,
        homToHom0 φ = (N : ℚ) • e l := by
    rintro k l y y' hy ⟨φ, hφ⟩
    exact exists_homToHom0_of_meet hu (g k) (g l) (e k) (e l) (hcompat k l) (N : ℚ) φ hφ
      y y' hy
  let U : Set S := {x | ∃ k, (∃ φ : (baseChange (g k)).obj A ⟶ (baseChange (g k)).obj B,
    homToHom0 φ = (N : ℚ) • e k) ∧ ∃ y : W k, g k y = x}
  have hUo : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨k, hk, y, rfl⟩
    have := hg k
    refine ⟨Set.range (g k), ?_, (g k).isOpenMap.isOpen_range, ⟨y, rfl⟩⟩
    rintro _ ⟨y', rfl⟩
    exact ⟨k, hk, y', rfl⟩
  have hUc : IsClosed U := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨l, y, rfl⟩ := hcov x
    have := hg l
    refine ⟨Set.range (g l), ?_, (g l).isOpenMap.isOpen_range, ⟨y, rfl⟩⟩
    rintro _ ⟨y', rfl⟩ ⟨k, hk, z, hz⟩
    exact hx ⟨l, hprop k l z y' hz hk, y, rfl⟩
  have hU : U = Set.univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨_, k₀, hgood₀, y₀, rfl⟩
  have hgood : ∀ l, ∃ φ : (baseChange (g l)).obj A ⟶ (baseChange (g l)).obj B,
      homToHom0 φ = (N : ℚ) • e l := by
    intro l
    obtain ⟨y⟩ := (inferInstance : Nonempty (W l))
    have hx : g l y ∈ U := by rw [hU]; exact Set.mem_univ _
    obtain ⟨k, hk, z, hz⟩ := hx
    exact hprop k l z y hz hk
  choose φ hφ using hgood
  have hact : ∀ (k l : K) (Z : Scheme.{u}) [IsLocallyNoetherian Z] [ConnectedSpace Z]
      (a : Z ⟶ W k) (b : Z ⟶ W l) (h : a ≫ g k = b ≫ g l),
      (baseChange a).map (φ k) ≫ (baseChangeSquareIso (g k) (g l) a b h B).hom =
        (baseChangeSquareIso (g k) (g l) a b h A).hom ≫ (baseChange b).map (φ l) := by
    intro k l Z _ _ a b h
    apply Tate.ofHom_injective (isUnit_index_of_hom (a ≫ g k) hu)
    change homToHom0 _ = homToHom0 _
    rw [← comp0_homToHom0, ← comp0_homToHom0, ← rationalBaseChangeHom_homToHom0,
      ← rationalBaseChangeHom_homToHom0, hφ k, hφ l, map_smul (rationalBaseChangeHom a),
      map_smul (rationalBaseChangeHom b), smul_comp0, comp0_smul, hcompat k l Z a b h]
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S :=
    Scheme.Cover.mkOfCovers K W g hcov hg
  let a : ∀ i : 𝒰.I₀, (GroupScheme.baseChange (𝒰.f i)).obj A.toGrp ⟶
      (GroupScheme.baseChange (𝒰.f i)).obj B.toGrp := fun k => groupHom (φ k)
  have hC : GroupScheme.Descent.EtaleCoverHomDescent.Compatible 𝒰 a := by
    intro Z i j x y hxy
    exact point_eq_of_square (g i) (g j) (φ i) (φ j) (hact i j) x y hxy
  let F : A ⟶ B := Additive.ofMul (GroupScheme.Descent.EtaleCoverHomDescent.hom 𝒰 a hC)
  have hF : ∀ k, (baseChange (g k)).map F = φ k := fun k =>
    Additive.toMul.injective (GroupScheme.Descent.EtaleCoverHomDescent.baseChange_hom 𝒰 a hC k)
  refine ⟨(N : ℚ)⁻¹ • homToHom0 F, fun k => ?_⟩
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [map_smul, rationalBaseChangeHom_homToHom0, hF k, hφ k, smul_smul, inv_mul_cancel₀ hN',
    one_smul]

end Langlands.AbelianScheme
