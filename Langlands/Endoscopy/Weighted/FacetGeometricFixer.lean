import Langlands.Endoscopy.Weighted.FacetTameDescentModel
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointDescent
import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints

/-! # The full fixer and the fixed group of a geometric grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

local instance fixerAffineBaseChange {k : Type r} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k (AlgebraicClosure k)))
  infer_instance

namespace GeometricFixer

/-- Composition with a homomorphism of group schemes on affine points. -/
def pointComp {S : CommRingCat.{r}} {H G : GroupScheme (Spec S)} (f : H ⟶ G)
    (A : Type r) [CommRing A] [Algebra S A] : Lie.AffinePoints H A →* Lie.AffinePoints G A where
  toFun c := c ≫ f.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' _ _ := MonObj.mul_comp _ _ _

theorem pointComp_apply {S : CommRingCat.{r}} {H G : GroupScheme (Spec S)} (f : H ⟶ G)
    (A : Type r) [CommRing A] [Algebra S A] (c : Lie.AffinePoints H A) :
    pointComp f A c = c ≫ f.hom.hom := rfl

theorem comp_hom_inv {S : CommRingCat.{r}} {H G : GroupScheme (Spec S)} (e : H ≅ G)
    {T : Over (Spec S)} (c : T ⟶ H.X) : (c ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = c := by
  have h : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 H.X :=
    congrArg (fun φ : H ⟶ H => φ.hom.hom) e.hom_inv_id
  rw [Category.assoc, h, Category.comp_id]

theorem comp_inv_hom {S : CommRingCat.{r}} {H G : GroupScheme (Spec S)} (e : H ≅ G)
    {T : Over (Spec S)} (c : T ⟶ G.X) : (c ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = c :=
  comp_hom_inv e.symm c

variable {k : Type r} [Field k]

/-- A rational point as a geometric point. -/
def extendPoint (H : GroupScheme (Spec (CommRingCat.of k))) :
    rationalPoints H →* GeometricLie.Points (AlgebraicClosure k) H :=
  (GaloisPoint.extend k (AlgebraicClosure k) H).comp (AffineWeil.sectionsCoeffEquiv k H).toMonoidHom

theorem extendPoint_injective (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine H.X.left] :
    Function.Injective (extendPoint H) :=
  (GaloisPoint.extend_injective k (AlgebraicClosure k) H).comp (AffineWeil.sectionsCoeffEquiv k H).injective

theorem extendPoint_map {H G : GroupScheme (Spec (CommRingCat.of k))} (f : H ⟶ G)
    (c : rationalPoints H) :
    extendPoint G (rationalPoints.map f c) = extendPoint H c ≫ f.hom.hom := by
  change Lie.affineMap G (Algebra.ofId k (AlgebraicClosure k))
      (AffineWeil.sectionsCoeffEquiv k G (rationalPoints.map f c)) =
    Lie.affineMap H (Algebra.ofId k (AlgebraicClosure k)) (AffineWeil.sectionsCoeffEquiv k H c) ≫ f.hom.hom
  rw [AffineWeil.sectionsCoeffEquiv_target, Lie.affineMap_apply, Lie.affineMap_apply,
    Category.assoc]

variable [Finite k]

theorem frobenius_comp {H G : GroupScheme (Spec (CommRingCat.of k))} (f : H ⟶ G)
    (z : GeometricLie.Points (AlgebraicClosure k) H) :
    arithmeticFrobenius k • (z ≫ f.hom.hom) = (arithmeticFrobenius k • z) ≫ f.hom.hom := by
  change Lie.affineMap G (arithmeticFrobenius k).toAlgHom (z ≫ f.hom.hom) =
    Lie.affineMap H (arithmeticFrobenius k).toAlgHom z ≫ f.hom.hom
  rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

theorem frobenius_extendPoint (H : GroupScheme (Spec (CommRingCat.of k)))
    (c : rationalPoints H) : arithmeticFrobenius k • extendPoint H c = extendPoint H c :=
  GaloisPoint.conjugate_extend k (AlgebraicClosure k) H (arithmeticFrobenius k)
    (AffineWeil.sectionsCoeffEquiv k H c)

/-- A geometric point of an affine scheme over a finite field fixed by the
arithmetic Frobenius comes from a rational point. -/
theorem exists_extendPoint_of_frobenius (H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine H.X.left] (z : GeometricLie.Points (AlgebraicClosure k) H)
    (hz : arithmeticFrobenius k • z = z) : ∃ c, extendPoint H c = z := by
  let := Fintype.ofFinite k
  have hm : ∀ a, ∃ s : k, algebraMap k (AlgebraicClosure k) s = GaloisPoint.coordinates k H (AlgebraicClosure k) z a := by
    intro a
    have h := congrArg (fun p => GaloisPoint.coordinates k H (AlgebraicClosure k) p a) hz
    change GaloisPoint.coordinates k H (AlgebraicClosure k)
      (GaloisPoint.conjugate k (AlgebraicClosure k) H (arithmeticFrobenius k) z) a = _ at h
    rw [GaloisPoint.coordinates_conjugate] at h
    change FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) _ = _ at h
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at h
    exact FiniteFieldTorsorPoint.mem_range_algebraMap_of_pow_card_eq h
  choose d hd using hm
  let d' : AffineCoordinateRing k H.X →ₐ[k] k :=
    { toFun := d
      map_one' := (algebraMap k (AlgebraicClosure k)).injective (by simp only [hd, map_one])
      map_mul' := fun a b => (algebraMap k (AlgebraicClosure k)).injective (by simp only [map_mul, hd])
      map_zero' := (algebraMap k (AlgebraicClosure k)).injective (by simp only [hd, map_zero])
      map_add' := fun a b => (algebraMap k (AlgebraicClosure k)).injective (by simp only [map_add, hd])
      commutes' := fun s => (algebraMap k (AlgebraicClosure k)).injective (by
        rw [hd, (GaloisPoint.coordinates k H (AlgebraicClosure k) z).commutes]
        simp) }
  refine ⟨(AffineWeil.sectionsCoeffEquiv k H).symm ((GaloisPoint.coordinates k H k).symm d'), ?_⟩
  apply (GaloisPoint.coordinates k H (AlgebraicClosure k)).injective
  ext a
  change GaloisPoint.coordinates k H (AlgebraicClosure k) (GaloisPoint.extend k (AlgebraicClosure k) H
    ((AffineWeil.sectionsCoeffEquiv k H) ((AffineWeil.sectionsCoeffEquiv k H).symm
      ((GaloisPoint.coordinates k H k).symm d')))) a = _
  rw [MulEquiv.apply_symm_apply, GaloisPoint.coordinates_extend, Equiv.apply_symm_apply]
  exact hd a

end GeometricFixer

open GeometricFixer

namespace GeometricGrading

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

/-- A geometric point of the fixed group of a geometric grading, as a
geometric point of the split group. -/
def fixedPoint (Γ : GeometricGrading t v w) :
    Lie.AffinePoints Γ.C (AlgebraicClosure k) →* GeometricLie.Points (AlgebraicClosure k) Γ.S.G :=
  (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).toMonoidHom.comp (pointComp Γ.j (AlgebraicClosure k))

theorem fixedPoint_apply (Γ : GeometricGrading t v w) (c : Lie.AffinePoints Γ.C (AlgebraicClosure k)) :
    Γ.fixedPoint c = Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k) (c ≫ Γ.j.hom.hom) := rfl

/-- A geometric point of the fixed group is fixed by the twisted Frobenius
`φ ∘ Frob` in the split group. -/
def TwistFixed (Γ : GeometricGrading t v w) (c : Lie.AffinePoints Γ.C (AlgebraicClosure k)) : Prop :=
  Γ.twistPoints (arithmeticFrobenius k • Γ.fixedPoint c) = Γ.fixedPoint c

end GeometricGrading

local instance geometricFixerTopology {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

/-- **Reduction through the fixed group.** At positions with tame root values,
for a chart normalized by the words and realizing the transport, and for every
standard geometric grading for these words, the full fixer maps
homomorphically onto the geometric points of the fixed group of the grading
that are fixed by the twisted Frobenius `φ ∘ Frob`, with open kernel, so that
the leading terms in the common grades transform through the adjoint action of
the image in the split group. -/
def GeometricFixerReductionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (Γ : GeometricGrading t v w), Γ.Standard →
      ∃ ρ : C.fixer v →* Lie.AffinePoints Γ.C (AlgebraicClosure k),
        (∀ c, c ∈ ρ.range ↔ Γ.TwistFixed c) ∧
        IsOpen (ρ.ker.map (C.fixer v).subtype : Set (rationalPoints C.G)) ∧
        ∀ (d : ℚ) (g : C.fixer v) (X Y : f.lattice v d), Y.val = g.val • X.val →
          f.leading v d X ∈ t.grade v d → f.leading v d Y ∈ t.grade v d →
            Γ.S.expand (f.leading v d Y) =
              adjoint Γ.S.G (AlgebraicClosure k) (Γ.fixedPoint (ρ g))
                (Γ.S.expand (f.leading v d X))

namespace GeometricFixer

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W} {M : Residual t v}
  (L : M.Grading) (Γ : GeometricGrading t v w)
  (ψ : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj L.G ≅ (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj Γ.S.G)
  (ψC : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj L.C ≅ Γ.C)

/-- Geometric points of the residual group transported to the split group. -/
def pointTransfer : GeometricLie.Points (AlgebraicClosure k) L.G →* GeometricLie.Points (AlgebraicClosure k) Γ.S.G :=
  (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).toMonoidHom.comp
    ((pointComp ψ.hom (AlgebraicClosure k)).comp (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm.toMonoidHom)

theorem pointTransfer_apply (z : GeometricLie.Points (AlgebraicClosure k) L.G) :
    pointTransfer L Γ ψ z = Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)
      ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm z ≫ ψ.hom.hom.hom) := rfl

theorem pointTransfer_injective : Function.Injective (pointTransfer L Γ ψ) := by
  intro z z' h
  rw [pointTransfer_apply, pointTransfer_apply] at h
  have h' := congrArg (fun p => p ≫ ψ.inv.hom.hom)
    ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).injective h)
  simp only [comp_hom_inv] at h'
  exact (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm.injective h'

/-- Rational points of the residual fixed group as geometric points of the
fixed group of the geometric grading. -/
def descentMap : rationalPoints L.C →* Lie.AffinePoints Γ.C (AlgebraicClosure k) :=
  (pointComp ψC.hom (AlgebraicClosure k)).comp
    ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.C (AlgebraicClosure k)).symm.toMonoidHom.comp (extendPoint L.C))

theorem descentMap_apply (c : rationalPoints L.C) :
    descentMap L Γ ψC c =
      (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.C (AlgebraicClosure k)).symm (extendPoint L.C c) ≫ ψC.hom.hom.hom :=
  rfl

theorem descentMap_injective : Function.Injective (descentMap L Γ ψC) := by
  have : IsAffine L.C.X.left := isAffine_of_isAffineHom L.C.X.hom
  intro c c' h
  rw [descentMap_apply, descentMap_apply] at h
  have h' := congrArg (fun p => p ≫ ψC.inv.hom.hom) h
  simp only [comp_hom_inv] at h'
  exact extendPoint_injective L.C ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.C (AlgebraicClosure k)).symm.injective h')

omit [Finite k] in
theorem comp_j_injective :
    Function.Injective (fun z : GeometricLie.Points (AlgebraicClosure k) L.C => z ≫ L.j.hom.hom) := by
  intro z z' h
  apply (L.fixed.pointsEquiv _).injective
  apply Subtype.ext
  rw [SubgroupFunctor.IsRepresentedBy.pointsEquiv_apply_coe,
    SubgroupFunctor.IsRepresentedBy.pointsEquiv_apply_coe]
  exact h

variable {L Γ ψ ψC}

theorem pointTransfer_comp_j
    (hj : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).map L.j ≫ ψ.hom = ψC.hom ≫ Γ.j)
    (z : GeometricLie.Points (AlgebraicClosure k) L.C) :
    pointTransfer L Γ ψ (z ≫ L.j.hom.hom) =
      Γ.fixedPoint ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.C (AlgebraicClosure k)).symm z ≫ ψC.hom.hom.hom) := by
  have hb : (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm (z ≫ L.j.hom.hom) =
      (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.C (AlgebraicClosure k)).symm z ≫
        ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).map L.j).hom.hom := by
    rw [MulEquiv.symm_apply_eq, affineBaseChangeEquiv_comp_baseChange, MulEquiv.apply_symm_apply]
  have hj' : ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).map L.j).hom.hom ≫ ψ.hom.hom.hom =
      ψC.hom.hom.hom ≫ Γ.j.hom.hom :=
    congrArg (fun φ : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj L.C ⟶
      (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj Γ.S.G => φ.hom.hom) hj
  rw [pointTransfer_apply, hb, Category.assoc, hj', GeometricGrading.fixedPoint_apply,
    Category.assoc]

theorem mem_range_descentMap_iff
    (hj : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).map L.j ≫ ψ.hom = ψC.hom ≫ Γ.j)
    (hfrob : ∀ z : GeometricLie.Points (AlgebraicClosure k) L.G,
      Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm (arithmeticFrobenius k • z) ≫
            ψ.hom.hom.hom) =
        Γ.twistPoints (arithmeticFrobenius k • Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm z ≫ ψ.hom.hom.hom)))
    (c : Lie.AffinePoints Γ.C (AlgebraicClosure k)) :
    c ∈ (descentMap L Γ ψC).range ↔ Γ.TwistFixed c := by
  constructor
  · rintro ⟨e, rfl⟩
    have h := pointTransfer_comp_j hj (extendPoint L.C e)
    rw [← extendPoint_map, ← descentMap_apply] at h
    unfold GeometricGrading.TwistFixed
    rw [← h]
    have h2 := hfrob (extendPoint L.G (rationalPoints.map L.j e))
    rw [← pointTransfer_apply, ← pointTransfer_apply, frobenius_extendPoint] at h2
    exact h2.symm
  · intro hc
    have : IsAffine L.C.X.left := isAffine_of_isAffineHom L.C.X.hom
    set z := Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.C (AlgebraicClosure k) (c ≫ ψC.inv.hom.hom) with hz
    have hzc : (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.C (AlgebraicClosure k)).symm z ≫ ψC.hom.hom.hom = c := by
      rw [hz, MulEquiv.symm_apply_apply, comp_inv_hom]
    have hT := pointTransfer_comp_j hj z
    rw [hzc] at hT
    have hF : arithmeticFrobenius k • (z ≫ L.j.hom.hom) = z ≫ L.j.hom.hom := by
      apply pointTransfer_injective L Γ ψ
      have h2 := hfrob (z ≫ L.j.hom.hom)
      rw [← pointTransfer_apply, ← pointTransfer_apply, hT] at h2
      rw [h2, hT]
      exact hc
    rw [frobenius_comp] at hF
    obtain ⟨e, he⟩ := exists_extendPoint_of_frobenius L.C z (comp_j_injective L hF)
    exact ⟨e, by rw [descentMap_apply, he, hzc]⟩

variable (ψ) in
/-- The rational Lie algebra of the residual group transported into the
geometric Lie algebra of the split group. -/
def lieTransfer (Z : RationalLie.Space L.G) : Additive (lieKernel Γ.S.G (AlgebraicClosure k)) :=
  Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)
    (Lie.targetMapLinear ψ.hom (AlgebraicClosure k)
      ((Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm (GeometricLie.extend (AlgebraicClosure k) L.G Z).val))

variable (ψ) in
theorem lieTransfer_injective : Function.Injective (lieTransfer (L := L) (Γ := Γ) ψ) := by
  intro Z Z' h
  have hinv : ∀ p, Lie.targetMapLinear ψ.inv (AlgebraicClosure k) (Lie.targetMapLinear ψ.hom (AlgebraicClosure k) p) = p := by
    intro p
    have e := Lie.targetMapLinear_comp ψ.hom ψ.inv (AlgebraicClosure k)
    rw [Iso.hom_inv_id, Lie.targetMapLinear_id] at e
    exact (LinearMap.congr_fun e p).symm
  unfold lieTransfer at h
  have h1 := (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).injective h
  have h2 := congrArg (Lie.targetMapLinear ψ.inv (AlgebraicClosure k)) h1
  rw [hinv, hinv] at h2
  have h3 := (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm.injective h2
  exact Lie.lieKernelMapLinear_injective_of_injective L.G (Algebra.ofId k (AlgebraicClosure k))
    (fun a b hab => (algebraMap k (AlgebraicClosure k)).injective hab) h3

theorem lieTransfer_lie
    (hlie : ∀ (d : ℚ) (X : t.grade v d),
      Lie.targetMapLinear ψ.hom (AlgebraicClosure k) ((Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm
        (GeometricLie.extend (AlgebraicClosure k) L.G (L.lie d X)).val) =
          (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).symm (Γ.S.expand X.val))
    (d : ℚ) (X : t.grade v d) : lieTransfer ψ (L.lie d X) = Γ.S.expand X.val := by
  unfold lieTransfer
  rw [hlie d X, LinearEquiv.apply_symm_apply]

theorem lieTransfer_smul (g : rationalPoints L.G) (Z : RationalLie.Space L.G) :
    lieTransfer ψ (g • Z) =
      adjoint Γ.S.G (AlgebraicClosure k) (pointTransfer L Γ ψ (extendPoint L.G g)) (lieTransfer ψ Z) := by
  unfold lieTransfer
  have h1 : (GeometricLie.extend (AlgebraicClosure k) L.G (g • Z)).val =
      adjoint L.G (AlgebraicClosure k) (extendPoint L.G g) (GeometricLie.extend (AlgebraicClosure k) L.G Z).val :=
    adjoint_naturality L.G (Algebra.ofId k (AlgebraicClosure k)) (AffineWeil.sectionsCoeffEquiv k L.G g) Z
  have h2 : (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm
      (adjoint L.G (AlgebraicClosure k) (extendPoint L.G g) (GeometricLie.extend (AlgebraicClosure k) L.G Z).val) =
        adjoint ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj L.G) (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm (extendPoint L.G g))
          ((Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) L.G (AlgebraicClosure k)).symm
            (GeometricLie.extend (AlgebraicClosure k) L.G Z).val) := by
    rw [LinearEquiv.symm_apply_eq, Lie.kernelBaseChangeLinearEquiv_adjoint,
      MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [h1, h2, SplitExistence.targetMapLinear_adjoint, Lie.kernelBaseChangeLinearEquiv_adjoint,
    pointTransfer_apply]

end GeometricFixer

open GeometricFixer in
/-- A homomorphism from the full fixer onto the twisted-Frobenius-fixed
geometric points of the fixed group, with open kernel and compatible with the
leading terms, gives a reduction onto every residual group whose grading
descends the geometric grading. -/
theorem Chart.Coordinates.nonempty_reduction_of_fixer
    {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    (f : C.Coordinates) (Γ : GeometricGrading t v w) {M : Residual t v} (L : M.Grading)
    (hL : L.Descends Γ) (ρ : C.fixer v →* Lie.AffinePoints Γ.C (AlgebraicClosure k))
    (hrange : ∀ c, c ∈ ρ.range ↔ Γ.TwistFixed c)
    (hker : IsOpen (ρ.ker.map (C.fixer v).subtype : Set (rationalPoints C.G)))
    (hequiv : ∀ (d : ℚ) (g : C.fixer v) (X Y : f.lattice v d), Y.val = g.val • X.val →
      f.leading v d X ∈ t.grade v d → f.leading v d Y ∈ t.grade v d →
        Γ.S.expand (f.leading v d Y) =
          adjoint Γ.S.G (AlgebraicClosure k) (Γ.fixedPoint (ρ g))
            (Γ.S.expand (f.leading v d X))) :
    Nonempty (f.Reduction M) := by
  obtain ⟨ψ, ψC, -, hlie, hj, hfrob⟩ := hL
  have hΦ := descentMap_injective L Γ ψC
  have hmem : ∀ g, ρ g ∈ (descentMap L Γ ψC).range := fun g =>
    (mem_range_descentMap_iff hj hfrob (ρ g)).mpr ((hrange (ρ g)).mp ⟨g, rfl⟩)
  let e := MonoidHom.ofInjective hΦ
  let red : C.fixer v →* M.H := L.groupEquiv.symm.toMonoidHom.comp
    (e.symm.toMonoidHom.comp ((ρ.codRestrict (descentMap L Γ ψC).range hmem)))
  have key : ∀ g, descentMap L Γ ψC (L.groupEquiv (red g)) = ρ g := by
    intro g
    have h1 : L.groupEquiv (red g) = e.symm ⟨ρ g, hmem g⟩ := L.groupEquiv.apply_symm_apply _
    rw [h1]
    calc descentMap L Γ ψC (e.symm ⟨ρ g, hmem g⟩)
        = (e (e.symm ⟨ρ g, hmem g⟩)).val := (MonoidHom.ofInjective_apply hΦ).symm
      _ = ρ g := by rw [MulEquiv.apply_symm_apply]
  have hred : red.ker = ρ.ker := by
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro h1
      rw [← key g, h1, map_one, map_one]
    · intro h1
      apply L.groupEquiv.injective
      apply hΦ
      rw [key, h1, map_one, map_one]
  refine ⟨{ red := red, onto := ?_, kerOpen := ?_, equivariant := ?_ }⟩
  · intro h
    obtain ⟨g, hg⟩ := (hrange (descentMap L Γ ψC (L.groupEquiv h))).mpr
      ((mem_range_descentMap_iff hj hfrob _).mp ⟨_, rfl⟩)
    refine ⟨g, ?_⟩
    apply L.groupEquiv.injective
    apply hΦ
    rw [key, hg]
  · rw [hred]
    exact hker
  · intro d g X Y hXY hX hY
    apply L.injective d
    rw [L.equivariant d (red g)]
    apply lieTransfer_injective ψ
    rw [lieTransfer_smul, extendPoint_map, pointTransfer_comp_j hj, ← descentMap_apply, key g,
      lieTransfer_lie hlie, lieTransfer_lie hlie]
    exact hequiv d g X Y hXY hX hY

/-- The reduction of the full fixer onto every residual group whose grading
descends a standard geometric grading follows from the reduction through the
fixed group of the geometric grading. -/
theorem geometricReduction_of_fixer (h : GeometricFixerReductionStatement.{i,x,y,r,u}) :
    GeometricReductionStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC hv ht f Γ hΓ M L hL
  obtain ⟨ρ, hrange, hker, hequiv⟩ := h hp hr hCw htC hv ht f Γ hΓ
  exact f.nonempty_reduction_of_fixer Γ L hL ρ hrange hker hequiv

end Langlands.Endoscopy.Weighted.Facet
