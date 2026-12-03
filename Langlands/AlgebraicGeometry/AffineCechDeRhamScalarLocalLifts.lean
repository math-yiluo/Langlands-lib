import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarCorrectedPullback

/-! # Scalar pullback of local lifts for the corrected de Rham map -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_apply)
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (appLE_congr_hom)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  (T : Type u) [CommRing T] [Algebra R T]

/-- A lift defined on a thicker open subscheme induces a lift on the
inverse-image open under scalar extension. -/
def scalarLiftOnOpen (W : X.Opens) (W' : (scalarScheme f T).Opens)
    (hW : W' ≤ scalarProjection f T ⁻¹ᵁ W) (l : W.toScheme ⟶ Y) (hl : l ≫ g = W.ι ≫ f) :
    W'.toScheme ⟶ scalarScheme g T :=
  pullback.lift ((scalarProjection f T).resLE W W' hW ≫ l) (W'.ι ≫ scalarStructure f T) (by
    simp only [Category.assoc, hl, Scheme.Hom.resLE_comp_ι_assoc]
    exact congrArg (fun x => W'.ι ≫ x) (pullback.condition (f := f) (g := scalarBaseMap T)))

@[reassoc (attr := simp)]
theorem scalarLiftOnOpen_projection (W : X.Opens) (W' : (scalarScheme f T).Opens)
    (hW : W' ≤ scalarProjection f T ⁻¹ᵁ W) (l : W.toScheme ⟶ Y) (hl : l ≫ g = W.ι ≫ f) :
    scalarLiftOnOpen T W W' hW l hl ≫ scalarProjection g T =
      (scalarProjection f T).resLE W W' hW ≫ l := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem scalarLiftOnOpen_structure (W : X.Opens) (W' : (scalarScheme f T).Opens)
    (hW : W' ≤ scalarProjection f T ⁻¹ᵁ W) (l : W.toScheme ⟶ Y) (hl : l ≫ g = W.ι ≫ f) :
    scalarLiftOnOpen T W W' hW l hl ≫ scalarStructure g T = W'.ι ≫ scalarStructure f T :=
  pullback.lift_snd _ _ _

variable {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (I : Ideal R) (J : Ideal T) (hI : I * I = ⊥) (hJ : J * J = ⊥)
  (m : quotientReduction f I ⟶ Y) (hm : m ≫ g = quotientReductionMap f I ≫ f)
  (m' : quotientReduction (scalarStructure f T) J ⟶ scalarScheme g T)
  (hm' : m' ≫ scalarStructure g T = quotientReductionMap (scalarStructure f T) J ≫ scalarStructure f T)
  (c : quotientReduction (scalarStructure f T) J ⟶ quotientReduction f I)
  (hc : quotientReductionMap (scalarStructure f T) J ≫ scalarProjection f T = c ≫ quotientReductionMap f I)
  (hmc : m' ≫ scalarProjection g T = c ≫ m)
  (β : U.I₀ → V.I₀)
  (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ m ⁻¹ᵁ coverOpens V (β i))
  (hβ' : ∀ i, quotientReductionMap (scalarStructure f T) J ⁻¹ᵁ coverOpens (scalarAffineCover f T U) i ≤
    m' ⁻¹ᵁ coverOpens (scalarAffineCover g T V) (β i))

local notation "f'" => scalarStructure f T
local notation "g'" => scalarStructure g T
local notation "U'" => scalarAffineCover f T U
local notation "V'" => scalarAffineCover g T V
local notation "r" => quotientReductionMap f I
set_option quotPrecheck false in
local notation "r'" => quotientReductionMap (scalarStructure f T) J

include hc hmc hm' in
private theorem scalarLiftOnOpen_reduces (W : X.Opens) (W' : (scalarScheme f T).Opens)
    (hW : W' ≤ scalarProjection f T ⁻¹ᵁ W) (l : W.toScheme ⟶ Y) (hl : l ≫ g = W.ι ≫ f)
    (hred : (r).resLE W (r ⁻¹ᵁ W) le_rfl ≫ l = (r ⁻¹ᵁ W).ι ≫ m) :
    (r').resLE W' (r' ⁻¹ᵁ W') le_rfl ≫ scalarLiftOnOpen T W W' hW l hl = (r' ⁻¹ᵁ W').ι ≫ m' := by
  have hpre : r' ⁻¹ᵁ W' ≤ c ⁻¹ᵁ (r ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← hc, Scheme.Hom.comp_preimage]
    exact (r').preimage_mono hW
  have hs : (r').resLE W' (r' ⁻¹ᵁ W') le_rfl ≫ (scalarProjection f T).resLE W W' hW =
      c.resLE (r ⁻¹ᵁ W) (r' ⁻¹ᵁ W') hpre ≫ (r).resLE W (r ⁻¹ᵁ W) le_rfl := by
    apply (cancel_mono W.ι).mp
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, hc]
  apply pullback.hom_ext
  · simp only [Category.assoc, scalarLiftOnOpen_projection, hmc]
    rw [← Category.assoc ((r').resLE W' (r' ⁻¹ᵁ W') le_rfl), hs, Category.assoc, hred,
      Scheme.Hom.resLE_comp_ι_assoc]
  · simp only [Category.assoc, scalarLiftOnOpen_structure, Scheme.Hom.resLE_comp_ι_assoc, hm']

private theorem chart_sections_commute {W : X.Opens} {W' : (scalarScheme f T).Opens}
    {Z : Y.Opens} {Z' : (scalarScheme g T).Opens}
    (hW : W' ≤ scalarProjection f T ⁻¹ᵁ W) (hZ : Z' ≤ scalarProjection g T ⁻¹ᵁ Z)
    (l : W.toScheme ⟶ Y) (l' : W'.toScheme ⟶ scalarScheme g T)
    (hl : l ≫ g = W.ι ≫ f) (hl' : l' ≫ g' = W'.ι ≫ f')
    (hlZ : ⊤ ≤ l ⁻¹ᵁ Z) (hlZ' : ⊤ ≤ l' ⁻¹ᵁ Z')
    (h : l' ≫ scalarProjection g T = (scalarProjection f T).resLE W W' hW ≫ l) :
    (pullbackSectionsFromOpen l' hl' hlZ').toRingHom.comp (scalarSectionMap g T Z Z' hZ) =
      (scalarSectionMap f T W W' hW).comp (pullbackSectionsFromOpen l hl hlZ).toRingHom := by
  let s := (scalarProjection f T).resLE W W' hW
  have hs : s.appTop ≫ W'.topIso.hom = W.topIso.hom ≫ (scalarProjection f T).appLE W W' hW :=
    (arrowResLEAppIso (scalarProjection f T) W W' hW).hom.w.symm
  have hs' : s.appTop = s.appLE ⊤ ⊤ le_top := s.app_eq_appLE
  ext a
  change (((scalarProjection g T).appLE Z Z' hZ) ≫ l'.appLE Z' ⊤ hlZ' ≫ W'.topIso.hom).hom a =
    (l.appLE Z ⊤ hlZ ≫ W.topIso.hom ≫ (scalarProjection f T).appLE W W' hW).hom a
  rw [← hs, hs', ← Category.assoc, Scheme.Hom.appLE_comp_appLE,
    ← Category.assoc, Scheme.Hom.appLE_comp_appLE,
    appLE_congr_hom h Z ⊤]

variable [Smooth f] [Smooth g] [IsSeparated f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀]

include hc hmc hm' in
/-- On compatible affine covers, scalar extension of the chosen local lifts
computes the corrected comparison for the scalar-extended reduced map. -/
theorem scalarPullbackH1_reductionPullbackH1_across (z : H1 g V) :
    scalarPullbackH1 f T U (reductionPullbackH1 (U := U) (V := V) f I hI m hm β hβ z) =
      reductionPullbackH1 (U := U') (V := V') f' J hJ m' hm' β hβ' (scalarPullbackH1 g T V z) := by
  classical
  choose l hl hred using fun i : U.I₀ => exists_lift_on_affineOpen f I hI m hm (coverOpens U i)
    (isAffineOpen_opensRange (U.f i))
  let l' (i : U.I₀) := scalarLiftOnOpen T (coverOpens U i) (coverOpens U' i)
    (coverOpens_scalarAffineCover f T U i).le (l i) (hl i)
  have hl' (i : U.I₀) : l' i ≫ g' = (coverOpens U' i).ι ≫ f' := scalarLiftOnOpen_structure T _ _ _ _ _
  have hred' (i : U.I₀) : (r').resLE (coverOpens U' i) (r' ⁻¹ᵁ coverOpens U' i) le_rfl ≫ l' i =
      (r' ⁻¹ᵁ coverOpens U' i).ι ≫ m' :=
    scalarLiftOnOpen_reduces T I J m m' hm' c hc hmc _ _ _ (l i) (hl i) (hred i)
  let := quotientReductionMap_surjective f I hI
  let := quotientReductionMap_surjective f' J hJ
  let L := LocalPullbacks.ofLocalMorphisms (f := f) (g := g) (U := U) (V := V) r m β
    l hl hred hβ I (fun W hW => (quotientReductionMap_appLE f I W hW).2)
  let M := LocalPullbacks.ofLocalMorphisms (f := f') (g := g') (U := U') (V := V') r' m' β
    l' hl' hred' hβ' J (fun W hW => (quotientReductionMap_appLE f' J W hW).2)
  have hLM : L.ScalarCompatible M := by
    intro p σ i
    let W := inter (coverOpens U) σ
    let W' := inter (coverOpens U') σ
    let v := X.homOfLE (inter_le_apply σ i) ≫ l (σ i)
    let v' := (scalarScheme f T).homOfLE (inter_le_apply σ i) ≫ l' (σ i)
    have he : v' ≫ scalarProjection g T =
        (scalarProjection f T).resLE W W' (inter_scalarAffineCover f T U σ).le ≫ v := by
      have hinc : (scalarScheme f T).homOfLE (inter_le_apply (U := coverOpens U') σ i) ≫
          (scalarProjection f T).resLE (coverOpens U (σ i)) (coverOpens U' (σ i))
            (coverOpens_scalarAffineCover f T U (σ i)).le =
          (scalarProjection f T).resLE W W' (inter_scalarAffineCover f T U σ).le ≫
            X.homOfLE (inter_le_apply (U := coverOpens U) σ i) := by
        apply (cancel_mono (coverOpens U (σ i)).ι).mp
        simp [W, W']
      change (_ ≫ l' (σ i)) ≫ scalarProjection g T = _ ≫ (_ ≫ l (σ i))
      rw [Category.assoc, show l' (σ i) ≫ scalarProjection g T = _ from
        scalarLiftOnOpen_projection T _ _ _ _ _, ← Category.assoc, hinc, Category.assoc]
    have hv : v ≫ g = W.ι ≫ f := by
      dsimp only [v, W]
      rw [Category.assoc, hl, ← Category.assoc, Scheme.homOfLE_ι]
    have hv' : v' ≫ g' = W'.ι ≫ f' := by
      dsimp only [v', W']
      rw [Category.assoc, hl', ← Category.assoc, Scheme.homOfLE_ι]
    exact chart_sections_commute T _ _ v v' hv hv' _ _ he
  have hL : reductionPullbackH1 (U := U) (V := V) f I hI m hm β hβ = L.pullbackH1 hI :=
    reductionPullbackH1_eq_of_localMorphisms (U := U) (V := V) f I hI m hm β hβ l hl hred
  have hM : reductionPullbackH1 (U := U') (V := V') f' J hJ m' hm' β hβ' = M.pullbackH1 hJ :=
    reductionPullbackH1_eq_of_localMorphisms (U := U') (V := V') f' J hJ m' hm' β hβ' l' hl' hred'
  exact (congrArg (scalarPullbackH1 f T U) (LinearMap.congr_fun hL z)).trans
    ((LocalPullbacks.scalarPullbackH1_pullbackH1 L M hI hJ hLM z).trans
      (LinearMap.congr_fun hM (scalarPullbackH1 g T V z)).symm)

end Langlands.AlgebraicGeometry.AffineCechDeRham
