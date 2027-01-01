import Langlands.GroupScheme.Descent.ConjugateComparison
import Langlands.GroupScheme.Reductive.PinnedVectorCriterion
import Langlands.GroupScheme.IntegralModel.PinnedRealization
import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.IntegralModel.PinnedIntegralAction

/-! # Galois conjugation of an integral pinning comparison -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

open GaloisPointComparison

private theorem SplitPinning.Iso.pinnedDifference
    {K : Type u} [Field K] {H G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    {p : SplitPinning H} {q : SplitPinning G}
    (e : p.Iso q) (u : H ≅ G) (t : p.torus ≅ q.torus)
    (h : p.inclusion ≫ u.hom = CommGroupScheme.groupHom t.hom ≫ q.inclusion)
    (ρ : Equiv.Perm q.base.support)
    (hv : ∀ s : p.base.support,
      Lie.targetMapLinear u.hom (CommRingCat.of K) (p.pinning.rootVector s) =
        q.pinning.rootVector (ρ ⟨e.indexEquiv s, (e.simple_iff s).mp s.property⟩)) :
    ∃ a : p.Iso p, a.groupIso.hom ≫ e.groupIso.hom = u.hom := by
  let b : p.base.support ≃ q.base.support := e.indexEquiv.subtypeEquiv e.simple_iff
  let β := (b.trans ρ).trans b.symm
  let τ := t ≪≫ e.torusIso.symm
  let w := u ≪≫ e.groupIso.symm
  have hτ : p.inclusion ≫ w.hom = CommGroupScheme.groupHom τ.hom ≫ p.inclusion := by
    apply (cancel_mono e.groupIso.hom).mp
    rw [Category.assoc, Category.assoc, e.square]
    change p.inclusion ≫ (u.hom ≫ e.groupIso.inv) ≫ e.groupIso.hom =
      ((CommGroupScheme.groupIso t).hom ≫ (CommGroupScheme.groupIso e.torusIso).inv) ≫
        (CommGroupScheme.groupIso e.torusIso).hom ≫ q.inclusion
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
      Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hβ (s : p.base.support) :
      Lie.targetMapLinear w.hom (CommRingCat.of K) (p.pinning.rootVector s) =
        p.pinning.rootVector (β s) := by
    have hb : b (β s) = ρ (b s) := b.apply_symm_apply _
    have h' : Lie.targetMapLinear e.groupIso.hom (CommRingCat.of K)
        (p.pinning.rootVector (β s)) = q.pinning.rootVector (ρ (b s)) :=
      (e.rootVector_eq (β s)).trans (congrArg q.pinning.rootVector hb)
    change Lie.targetMapLinear (u.hom ≫ e.groupIso.inv) (CommRingCat.of K)
      (p.pinning.rootVector s) = _
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply]
    have hh : Lie.targetMapLinear u.hom (CommRingCat.of K) (p.pinning.rootVector s) =
        q.pinning.rootVector (ρ (b s)) := hv s
    rw [hh, ← h', Lie.targetMapLinear_hom_inv]
  refine ⟨p.isoOfRootVectors p w τ hτ β hβ, ?_⟩
  rw [SplitPinning.isoOfRootVectors_groupIso]
  exact (Category.assoc _ _ _).trans ((congrArg (u.hom ≫ ·) e.groupIso.inv_hom_id).trans
    (Category.comp_id _))

namespace AffinePinnedModel

open GeneralLinear.DualNumber

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

private theorem integer_maps_eq (z : A ≃+* ℤ) (f g : A →+* B) : f = g := by
  have h := RingHom.ext_int (f.comp z.symm.toRingHom) (g.comp z.symm.toRingHom)
  exact RingHom.ext fun x => by
    have hh : f (z.symm (z x)) = g (z.symm (z x)) := DFunLike.congr_fun h (z x)
    rwa [RingEquiv.symm_apply_apply] at hh

private abbrev dspec (f : A →+* B) := Spec.map (CommRingCat.ofHom (coefficientMap f))

private theorem dspec_comp (f : A →+* B) (g : B →+* C) :
    dspec g ≫ dspec f = dspec (g.comp f) := by
  rw [dspec, dspec, dspec, ← Spec.map_comp]
  rfl

private theorem dspec_over (f : A →+* B) :
    dspec f ≫ algebraBaseMap A (DualNumber A) =
      algebraBaseMap B (DualNumber B) ≫ Spec.map (CommRingCat.ofHom f) := by
  simp only [dspec, algebraBaseMap, ← Spec.map_comp]
  congr 1
  ext x
  · rfl
  · exact map_zero f

variable (M : AffinePinnedModel.{u}) (R K : Type u) [CommRing R] [Field K]

private theorem rootVectorAt_left [Algebra M.ring R] (s : M.basis.support) :
    (M.rootVectorAt R s).val.left =
      dspec (algebraMap M.ring R) ≫ ((M.pinning s 1).val.toMul.val).left := rfl

variable [Algebra M.ring R] [Algebra R K] (z : M.ring ≃+* ℤ)
  {k : Type u} [Field k] [Algebra k K] (σ : K ≃ₐ[k] K)

local notation "f₀" => algebraBaseMap M.ring R
local notation "g₀" => algebraBaseMap R K
local notation "M₁" => M.scalarExtension R
local notation "P₀" => fieldPinning (M.scalarExtension R) K

private local instance : Algebra (M.scalarExtension R).ring K := inferInstanceAs (Algebra R K)

include z in
private theorem over_integers : galoisBaseMap k K σ ≫ g₀ ≫ f₀ = g₀ ≫ f₀ := by
  simp only [galoisBaseMap, algebraBaseMap, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (integer_maps_eq z _ _)

include z in
private theorem fieldPinning_projected_fixed (s : (P₀).base.support) :
    ((P₀).pinning.rootVector s).toMul.val.left ≫
        pullback.fst (M₁).group.X.hom g₀ ≫ pullback.fst M.group.X.hom f₀ =
      dspec σ.toRingHom ≫ ((P₀).pinning.rootVector s).toMul.val.left ≫
        pullback.fst (M₁).group.X.hom g₀ ≫ pullback.fst M.group.X.hom f₀ := by
  let i : M.basis.support := ⟨s.1, ((M₁).fieldBasis_mem_iff K _).mp s.2⟩
  have h : ((P₀).pinning.rootVector s).toMul.val.left ≫ pullback.fst (M₁).group.X.hom g₀ =
      dspec (algebraMap R K) ≫ (((M₁).pinning i 1).val.toMul.val).left :=
    ((M₁).scalarExtension_pinning_fst K i).trans ((M₁).rootVectorAt_left K i)
  have h' : (((M₁).pinning i 1).val.toMul.val).left ≫ pullback.fst M.group.X.hom f₀ =
      dspec (algebraMap M.ring R) ≫ ((M.pinning i 1).val.toMul.val).left :=
    (M.scalarExtension_pinning_fst R i).trans (M.rootVectorAt_left R i)
  rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc, dspec_comp,
    ← Category.assoc, dspec_comp, integer_maps_eq z (σ.toRingHom.comp _) _]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

local instance : IsAffineHom (baseChanged k K G).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K)))

/-- Conjugate the generic comparison using the integer model on the source
and the given ground field form on the target. -/
def conjugateGroupIso (e : SplitPinning.Iso P₀ P.pinning) :
    (M₁).groupOver (algebraBaseMap (M₁).ring K) ≅ (baseChange (algebraBaseMap k K)).obj G :=
  Descent.conjugateTowerComparison (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
    f₀ g₀ (M.over_integers R K z σ) e.groupIso

private theorem kernel_projection (x : Additive (lieKernel (baseChanged k K G) K)) :
    (Lie.kernelBaseChangeLinearEquiv k K G K x).toMul.val.left =
      x.toMul.val.left ≫ pullback.fst G.X.hom (algebraBaseMap k K) :=
  Lie.affineBaseChangeEquiv_left k K G (DualNumber K) x.toMul.val

private theorem vector_galois_of_projection
    (x y : Additive (lieKernel (baseChanged k K G) K))
    (h : y.toMul.val.left ≫ pullback.fst G.X.hom (algebraBaseMap k K) =
      dspec σ.toRingHom ≫ x.toMul.val.left ≫ pullback.fst G.X.hom (algebraBaseMap k K)) :
    y = Lie.baseChangeGaloisEquiv k K G σ x := by
  apply (Lie.kernelBaseChangeLinearEquiv k K G K).injective
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change _ = dspec σ.toRingHom ≫ (Lie.kernelBaseChangeLinearEquiv k K G K x).toMul.val.left
  rw [kernel_projection, kernel_projection, h]

theorem conjugateGroupIso_vector (e : SplitPinning.Iso P₀ P.pinning) (s : (P₀).base.support) :
    Lie.targetMapLinear (M.conjugateGroupIso R K z σ P e).hom (CommRingCat.of K)
        ((P₀).pinning.rootVector s) =
      P.pinning.pinning.rootVector
        (P.action σ ⟨e.indexEquiv s, (e.simple_iff s).mp s.property⟩) := by
  refine Eq.trans ?_ (P.rootVectors_compatible σ
    ⟨e.indexEquiv s, (e.simple_iff s).mp s.property⟩)
  refine Eq.trans ?_ (congrArg (Lie.baseChangeGaloisEquiv k K G σ) (e.rootVector_eq s))
  apply vector_galois_of_projection K σ (G := G)
  simp only [lieKernelHomLinear_val, Over.comp_left, Category.assoc]
  let x := (P₀).pinning.rootVector s
  exact Descent.conjugateTowerComparison_point (galoisBaseMap k K σ)
    (X := Over.mk (algebraBaseMap K (DualNumber K)))
    (Y := Over.mk (algebraBaseMap K (DualNumber K)))
    (H := M.group) (G := G)
    (galoisBaseMap_over k K σ) f₀ g₀ (M.over_integers R K z σ) e.groupIso
    (dspec σ.toRingHom) (dspec_over σ.toRingHom) x.toMul.val x.toMul.val
    (M.fieldPinning_projected_fixed R K z σ s)

private def towerTorusIso :
    (baseChange g₀).obj ((baseChange f₀).obj (splitTorus M.base M.coordinates)) ≅
      (P₀).torus.toGrp :=
  (baseChange g₀).mapIso (splitTorus.baseChangeIso f₀ M.coordinates) ≪≫
    splitTorus.baseChangeIso g₀ M.coordinates

private theorem towerTorusIso_inclusion :
    (M.towerTorusIso R K).hom ≫ (P₀).inclusion =
      (baseChange g₀).map ((baseChange f₀).map M.inclusion) := by
  change ((baseChange g₀).map (splitTorus.baseChangeIso f₀ M.coordinates).hom ≫
      (splitTorus.baseChangeIso g₀ M.coordinates).hom) ≫
      (splitTorus.baseChangeIso g₀ M.coordinates).inv ≫
      (baseChange g₀).map ((splitTorus.baseChangeIso f₀ M.coordinates).inv ≫
        (baseChange f₀).map M.inclusion) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]

private theorem square_of_tower (u : (baseChange g₀).obj (M₁).group ≅ baseChanged k K G)
    (t : (baseChange g₀).obj ((baseChange f₀).obj (splitTorus M.base M.coordinates)) ≅
      (baseChange (algebraBaseMap k K)).obj P.torus.toGrp)
    (h : (baseChange g₀).map ((baseChange f₀).map M.inclusion) ≫ u.hom =
      t.hom ≫ (baseChange (algebraBaseMap k K)).map P.inclusion) :
    ∃ τ : (P₀).torus ≅ P.pinning.torus, (P₀).inclusion ≫ u.hom =
      CommGroupScheme.groupHom τ.hom ≫ P.pinning.inclusion := by
  let r := M.towerTorusIso R K
  let w := CommGroupScheme.groupIso P.torusIso
  refine ⟨CommGroupScheme.isoOfGroupIso (r.symm ≪≫ t ≪≫ w.symm), ?_⟩
  have hp : P.pinning.inclusion = w.hom ≫ (baseChange (algebraBaseMap k K)).map P.inclusion :=
    P.inclusion_eq
  change (P₀).inclusion ≫ u.hom = (r.inv ≫ t.hom ≫ w.inv) ≫ P.pinning.inclusion
  rw [hp, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← h,
    ← M.towerTorusIso_inclusion R K, Category.assoc, Iso.inv_hom_id_assoc]

theorem conjugateGroupIso_square (e : SplitPinning.Iso P₀ P.pinning) :
    ∃ τ : (P₀).torus ≅ P.pinning.torus,
      (P₀).inclusion ≫ (M.conjugateGroupIso R K z σ P e).hom =
        CommGroupScheme.groupHom τ.hom ≫ P.pinning.inclusion := by
  let t : (baseChange g₀).obj ((baseChange f₀).obj (splitTorus M.base M.coordinates)) ≅
      (baseChange (algebraBaseMap k K)).obj P.torus.toGrp :=
    M.towerTorusIso R K ≪≫ CommGroupScheme.groupIso e.torusIso ≪≫
      CommGroupScheme.groupIso P.torusIso
  have h : (baseChange g₀).map ((baseChange f₀).map M.inclusion) ≫ e.groupIso.hom =
      t.hom ≫ (baseChange (algebraBaseMap k K)).map P.inclusion := by
    rw [← M.towerTorusIso_inclusion R K, Category.assoc, e.square, P.inclusion_eq]
    simp only [t, Iso.trans_hom, Category.assoc]
    rfl
  exact M.square_of_tower R K P _ _
    (Descent.conjugateTowerComparison_square (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) f₀ g₀ (M.over_integers R K z σ) M.inclusion
      P.inclusion e.groupIso t h)

omit [IsAffineHom G.X.hom] in
private theorem conjugateTower_point {S T : Scheme.{u}} (H : GroupScheme S)
    (f : T ⟶ S) (g : Spec (CommRingCat.of K) ⟶ T)
    (hfg : galoisBaseMap k K σ ≫ g ≫ f = g ≫ f)
    (u : (baseChange g).obj ((baseChange f).obj H) ≅ baseChanged k K G)
    (v : (baseChange g).obj ((baseChange f).obj H) ≅ (baseChange g).obj ((baseChange f).obj H))
    (hv : v.hom ≫ u.hom =
      (Descent.conjugateTowerComparison (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) f g hfg u).hom)
    (x y : rationalPoints ((baseChange g).obj ((baseChange f).obj H)))
    (h : y.left ≫ pullback.fst ((baseChange f).obj H).X.hom g ≫ pullback.fst H.X.hom f =
      galoisBaseMap k K σ ≫ x.left ≫ pullback.fst ((baseChange f).obj H).X.hom g ≫
        pullback.fst H.X.hom f) :
    rationalConjugate k K G σ (rationalPoints.map u.hom x) =
      rationalPoints.map u.hom (rationalPoints.map v.hom y) := by
  apply rationalConjugate_eq_of_fst k K G σ
  change ((y ≫ v.hom.hom.hom) ≫ u.hom.hom.hom).left ≫
      pullback.fst G.X.hom (algebraBaseMap k K) =
    galoisBaseMap k K σ ≫ (x ≫ u.hom.hom.hom).left ≫
      pullback.fst G.X.hom (algebraBaseMap k K)
  rw [Category.assoc, ← Grp.comp_hom_hom, hv, Over.comp_left, Over.comp_left,
    Category.assoc, Category.assoc]
  exact Descent.conjugateTowerComparison_point (galoisBaseMap k K σ)
    (X := Over.mk (𝟙 _)) (Y := Over.mk (𝟙 _)) (H := H) (G := G)
    (galoisBaseMap_over k K σ) f g hfg u (galoisBaseMap k K σ) (by simp) x y h

set_option maxHeartbeats 125000 in
private theorem exists_pinned_difference (e : SplitPinning.Iso P₀ P.pinning) :
    ∃ a : SplitPinning.Iso P₀ P₀, a.groupIso.hom ≫ e.groupIso.hom =
      (M.conjugateGroupIso R K z σ P e).hom := by
  exact (M.conjugateGroupIso_square R K z σ P e).elim fun t ht =>
    e.pinnedDifference (M.conjugateGroupIso R K z σ P e) t ht
      (P.action σ) (M.conjugateGroupIso_vector R K z σ P e)

include z in
/-- In the coordinates of the integral pinning, coefficient conjugation
differs from conjugation on the form by a pinned automorphism. -/
theorem exists_pinned_conjugation (e : SplitPinning.Iso P₀ P.pinning) :
    ∃ a : SplitPinning.Iso P₀ P₀,
      ∀ x y : rationalPoints ((baseChange g₀).obj (M₁).group),
        y.left ≫ pullback.fst (M₁).group.X.hom g₀ ≫ pullback.fst M.group.X.hom f₀ =
          galoisBaseMap k K σ ≫ x.left ≫ pullback.fst (M₁).group.X.hom g₀ ≫
            pullback.fst M.group.X.hom f₀ →
        rationalConjugate k K G σ (rationalPoints.map e.groupIso.hom x) =
          rationalPoints.map e.groupIso.hom (rationalPoints.map a.groupIso.hom y) := by
  obtain ⟨a, ha⟩ := M.exists_pinned_difference R K z σ P e
  exact ⟨a, conjugateTower_point K σ (G := G) M.group f₀ g₀ (M.over_integers R K z σ)
    e.groupIso a.groupIso ha⟩

end AffinePinnedModel

namespace GaloisCompatiblePinningData

open Langlands.LocalGalois.Separable IntegralModel
open scoped ValuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

local notation "E" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F

private local instance : IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (baseMap F E)))

/-- The generic comparison of every integral realization of a
Galois-compatible pinning has compatible action. -/
theorem compatibleAction (P : GaloisCompatiblePinningData F E G)
    (D : P.pinning.IntegralRealization R) (σ : E ≃ₐ[F] E) :
    D.CompatibleAction (G := G) σ := by
  let := D.scalar
  exact D.integral.exists_pinned_conjugation R E D.integerRing σ P D.iso

end GaloisCompatiblePinningData

end Langlands.GroupScheme
