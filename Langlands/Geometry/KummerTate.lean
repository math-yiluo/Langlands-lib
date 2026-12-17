import WeilConjectures.WeilSheaf.SmoothPurityRootKernelPullback
import WeilConjectures.WeilSheaf.SmoothPurityFreeCoefficientPull
import WeilConjectures.TateTwist.TateModuleUpperStar

/-! # Compatible roots and the first condensed Tate line -/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

namespace KummerTate

variable (X : Scheme.{u})

/-- The canonical inclusion of the sheafified roots into the sheaf of units. -/
def inc (N : ℕ) : rootsOfUnitySheaf X N ⟶ Scheme.ProEt.gmSheaf X :=
  (rootsOfUnitySheafIsoKernel X N).hom ≫ kernel.ι _

private lemma presheaf_inc (N : ℕ) (V : X.ProEtᵒᵖ)
    (x : (rootsOfUnityPresheafSheaf X N).obj.obj V) :
    ((purityRootsPresheafKernelIso X N).hom ≫ kernel.ι (N • 𝟙 (Scheme.ProEt.gmSheaf X))).hom.app V x =
      ULift.up (Additive.ofMul (x.down.toMul.val : Γ(V.unop.left, ⊤)ˣ)) := by
  apply ULift.ext
  apply Additive.toMul.injective
  have h := purityRootsPresheafKernelIso_sections X N V x
  rw [purity_proEtaleRootsOfUnitySections_eq] at h
  exact (Scheme.ProEt.rootsOfUnitySheafSectionsEquiv_apply X N V.unop _).symm.trans
    (congrArg (fun z : Additive (rootsOfUnity N Γ(V.unop.left, ⊤)) =>
      (z.toMul : Γ(V.unop.left, ⊤)ˣ)) h)

lemma inc_pow (N m : ℕ) : rootsOfUnitySheafPow X N m ≫ inc X N =
    inc X (m * N) ≫ (m • 𝟙 (Scheme.ProEt.gmSheaf X)) := by
  have he (n : ℕ) : inc X n = (rootsOfUnitySheafIso X n).hom ≫
      (purityRootsPresheafKernelIso X n).hom ≫ kernel.ι (n • 𝟙 (Scheme.ProEt.gmSheaf X)) :=
    Category.assoc _ _ _
  rw [he, he, rootsOfUnitySheafPow_comp_rootsOfUnitySheafIso_hom_assoc,
    Category.assoc]
  apply congrArg ((rootsOfUnitySheafIso X (m * N)).hom ≫ ·)
  ext V x
  change ((purityRootsPresheafKernelIso X N).hom ≫ kernel.ι _).hom.app V
      ((rootsOfUnityPresheafPow X N m).app V x) =
    (m • 𝟙 (Scheme.ProEt.gmSheaf X)).hom.app V
      (((purityRootsPresheafKernelIso X (m * N)).hom ≫ kernel.ι _).hom.app V x)
  refine (presheaf_inc X N V ((rootsOfUnityPresheafPow X N m).app V x)).trans ?_
  exact congrArg (fun z => (m • 𝟙 (Scheme.ProEt.gmSheaf X)).hom.app V z)
    (presheaf_inc X (m * N) V x).symm

variable (ℓ : ℕ)

/-- The inverse limit of roots computed as kernels on the pro-étale site. -/
abbrev roots := limit (Scheme.ProEt.rootsOfUnityTower X ℓ)

/-- Projection to the sheafified roots at a finite level. -/
def pr (n : ℕ) : roots X ℓ ⟶ rootsOfUnitySheaf X (ℓ ^ n) :=
  limit.π (Scheme.ProEt.rootsOfUnityTower X ℓ) (op n) ≫
    (rootsOfUnitySheafIsoKernel X (ℓ ^ n)).inv

def transition (n : ℕ) : rootsOfUnitySheaf X (ℓ ^ (n + 1)) ⟶ rootsOfUnitySheaf X (ℓ ^ n) :=
  eqToHom (congrArg (rootsOfUnitySheaf X) (pow_succ' ℓ n)) ≫ rootsOfUnitySheafPow X (ℓ ^ n) ℓ

private lemma transport {M N : ℕ} (h : M = N) :
    eqToHom (congrArg (rootsOfUnitySheaf X) h) ≫ inc X N = inc X M := by
  subst N
  exact Category.id_comp _

lemma transition_inc (n : ℕ) : transition X ℓ n ≫ inc X (ℓ ^ n) =
    inc X (ℓ ^ (n + 1)) ≫ (ℓ • 𝟙 (Scheme.ProEt.gmSheaf X)) := by
  rw [transition, Category.assoc, inc_pow, ← Category.assoc, transport X (pow_succ' ℓ n)]

lemma pr_inc (n : ℕ) : pr X ℓ n ≫ inc X (ℓ ^ n) =
    limit.π (Scheme.ProEt.rootsOfUnityTower X ℓ) (op n) ≫
      kernel.ι ((ℓ ^ n) • 𝟙 (Scheme.ProEt.gmSheaf X)) := by
  exact (Category.assoc _ _ _).trans (congrArg (limit.π (Scheme.ProEt.rootsOfUnityTower X ℓ)
    (op n) ≫ ·) ((rootsOfUnitySheafIsoKernel X (ℓ ^ n)).inv_hom_id_assoc (kernel.ι _)))

lemma pr_transition (n : ℕ) : pr X ℓ (n + 1) ≫ transition X ℓ n = pr X ℓ n := by
  have : Mono (inc X (ℓ ^ n)) := by
    refine ⟨fun a b h => ?_⟩
    apply (cancel_mono (rootsOfUnitySheafIsoKernel X (ℓ ^ n)).hom).mp
    apply (cancel_mono (kernel.ι ((ℓ ^ n) • 𝟙 (Scheme.ProEt.gmSheaf X)))).mp
    exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  apply (cancel_mono (inc X (ℓ ^ n))).mp
  rw [Category.assoc, transition_inc, ← Category.assoc, pr_inc, pr_inc]
  have h := limit.w (Scheme.ProEt.rootsOfUnityTower X ℓ) (homOfLE (Nat.le_succ n)).op
  rw [Scheme.ProEt.rootsOfUnityTower_map] at h
  exact (Category.assoc _ _ _).trans ((congrArg (limit.π (Scheme.ProEt.rootsOfUnityTower X ℓ)
    (op (n + 1)) ≫ ·) (Scheme.ProEt.rootsOfUnityTransition_ι X (ℓ ^ n) ℓ).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ kernel.ι ((ℓ ^ n) • 𝟙 (Scheme.ProEt.gmSheaf X))) h)))

variable [Fact ℓ.Prime]

abbrev freeInt := Mod.freeFunctor (condensedRingObj (Profinite.continuousMapRingObj ℤ_[ℓ]) X)

abbrev freeRat := Mod.freeFunctor (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)

abbrev extend := Mod.extendScalars (coefficientMap (Profinite.padicIntRingObjToPadicAlgCl ℓ) X)

/-- The cone of integral linearizations of the maps to finite roots. -/
def integralCone : Cone (tateModuleSystem X ℓ) where
  pt := (freeInt X ℓ).obj (roots X ℓ)
  π := NatTrans.ofOpSequence (G := tateModuleSystem X ℓ) (fun n => (freeInt X ℓ).map (pr X ℓ n)) (by
    intro n
    have h : (tateModuleSystem X ℓ).map (homOfLE (Nat.le_succ n)).op =
        (freeInt X ℓ).map (transition X ℓ n) :=
      Functor.ofOpSequence_map_homOfLE_succ (tateModuleTransition X ℓ) n
    rw [h]
    refine (Category.id_comp _).trans ?_
    exact (congrArg (freeInt X ℓ).map (pr_transition X ℓ n).symm).trans (Functor.map_comp _ _ _))

/-- The ℤℓ-linear map to the integral Tate module. -/
def integral : (freeInt X ℓ).obj (roots X ℓ) ⟶ tateModule X ℓ :=
  limit.lift _ (integralCone X ℓ)

/-- Extend coefficients only after mapping to the integral inverse limit. -/
def rational : (freeRat X ℓ).obj (roots X ℓ) ⟶ tateTwistOne X ℓ :=
  (Mod.freeFunctorCompExtendScalarsIso
    (coefficientMap (Profinite.padicIntRingObjToPadicAlgCl ℓ) X)).inv.app _ ≫
  (extend X ℓ).map (integral X ℓ)

end KummerTate

open KummerTate

/-- Finite-level normalization, unique pullback of the system of roots and
compatibility of the rational map with the canonical Tate line comparison. -/
def KummerTateStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (X : Scheme.{u}) (n : ℕ), integral X ℓ ≫ limit.π (tateModuleSystem X ℓ) (op n) =
      (freeInt X ℓ).map (pr X ℓ n)) ∧
    ∀ (k : Type u) [Field k] [NeZero (ℓ : k)] (X Y : Scheme.{u}) (g : X ⟶ Y)
      (f : Y ⟶ Spec (.of k)),
      ∃ a : (upperStar Ab.{u+1} g).obj (roots Y ℓ) ⟶ roots X ℓ,
        (∀ n, a ≫ pr X ℓ n = (upperStar Ab.{u+1} g).map (pr Y ℓ n) ≫
          upperStarRootsOfUnitySheafHom g (ℓ ^ n)) ∧
        (∀ b : (upperStar Ab.{u+1} g).obj (roots Y ℓ) ⟶ roots X ℓ,
          (∀ n, b ≫ pr X ℓ n = (upperStar Ab.{u+1} g).map (pr Y ℓ n) ≫
            upperStarRootsOfUnitySheafHom g (ℓ ^ n)) → b = a) ∧
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g).map (rational Y ℓ) ≫
            (upperStarTateTwistOneIso ℓ g f).hom =
          (CondensedRing.freeFunctorCompUpperStarIso (Profinite.padicAlgClRingObj ℓ) g).hom.app
            (roots Y ℓ) ≫ (freeRat X ℓ).map a ≫ rational X ℓ

end Langlands.Geometry
