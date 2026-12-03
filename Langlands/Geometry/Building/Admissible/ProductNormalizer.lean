import Langlands.Geometry.Building.Admissible.ProductRootData
import Langlands.Geometry.Building.RootDatumValuation
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.GroupScheme.Rational.TorusCoverNormalizer
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly

/-! # Normalizer and cocharacter projections for product tori -/

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ H}

local notation "P" => CommGroupScheme.prod T U
local notation "p₁" => CommGroupScheme.prodFst T U
local notation "p₂" => CommGroupScheme.prodSnd T U
local notation "u₁" => CommGroupScheme.prodInl T U
local notation "u₂" => CommGroupScheme.prodInr T U
local notation "I" => productTorusInclusion (T := T) (U := U) (G := G) (H := H) i j

/-- The scheme projection from a product with a smooth first torus is smooth. -/
theorem smooth_prodSnd (hT : IsSplitTorus T.toGrp) :
    Smooth (CommGroupScheme.groupHom p₂).hom.hom.left := by
  let : Smooth T.X.hom := hT.smooth
  change Smooth (Limits.pullback.snd T.X.hom U.X.hom)
  infer_instance

/-- The torus projection is surjective, by its section. -/
theorem surjective_prodSnd : Surjective (CommGroupScheme.groupHom p₂).hom.hom.left := by
  refine ⟨fun y => ⟨(CommGroupScheme.groupHom u₂).hom.hom.left y, ?_⟩⟩
  have he := congrArg (fun x : U ⟶ U => (CommGroupScheme.groupHom x).hom.hom.left)
    (CommGroupScheme.prodInr_snd T U)
  change (CommGroupScheme.groupHom u₂).hom.hom.left ≫
    (CommGroupScheme.groupHom p₂).hom.hom.left = 𝟙 _ at he
  exact congrArg (fun f : U.X.left ⟶ U.X.left => f y) he

variable [Mono j.hom.hom.left]

/-- The second projection of normalizer points for a product torus. -/
def productNormalizerSnd (hT : IsSplitTorus T.toGrp) :
    normalizerPoints (T := P) I →* normalizerPoints j :=
  let : Smooth (CommGroupScheme.groupHom p₂).hom.hom.left := smooth_prodSnd (U := U) hT
  let : Surjective (CommGroupScheme.groupHom p₂).hom.hom.left := surjective_prodSnd (T := T) (U := U)
  TorusCoverTransport.normalizerPointsMap (i := I) (j := j) (snd G H) p₂
    (productTorusInclusion_snd (i := i) (j := j))

@[simp] theorem productNormalizerSnd_val (hT : IsSplitTorus T.toGrp) (n : normalizerPoints I) :
    (productNormalizerSnd hT n).val = rationalPoints.map (snd G H) n.val := rfl

/-- Conjugation on the product torus and on the second torus commute with the projection. -/
theorem normalizingAut_productNormalizerSnd (hT : IsSplitTorus T.toGrp) (n : normalizerPoints I) :
    (normalizingAut I n).hom ≫ p₂ = p₂ ≫ (normalizingAut j (productNormalizerSnd hT n)).hom := by
  let : Smooth (CommGroupScheme.groupHom p₂).hom.hom.left := smooth_prodSnd (U := U) hT
  let : Surjective (CommGroupScheme.groupHom p₂).hom.hom.left := surjective_prodSnd (T := T) (U := U)
  exact TorusCoverTransport.normalizingAut_comp (snd G H) p₂
    (productTorusInclusion_snd (i := i) (j := j)) n

private def prodRightIso (σ : U ≅ U) : P ≅ P :=
  CommGroupScheme.isoOfGroupIso (Iso.refl T.toGrp ⊗ᵢ
    { hom := CommGroupScheme.groupHom σ.hom
      inv := CommGroupScheme.groupHom σ.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom σ.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom σ.inv_hom_id })

@[simp] theorem map_prodInr_fst (G H : GroupScheme (Spec (CommRingCat.of k))) (n : rationalPoints H) :
    rationalPoints.map (fst G H) (rationalPoints.map (prodInr G H) n) = 1 := by
  change (n ≫ (prodInr G H).hom.hom) ≫ fst G.X H.X = 1
  rw [prodInr, comp_homOfPoints, ← productPointsEquiv_fst]
  simp [inrPoints]

@[simp] theorem map_prodInr_snd (G H : GroupScheme (Spec (CommRingCat.of k))) (n : rationalPoints H) :
    rationalPoints.map (snd G H) (rationalPoints.map (prodInr G H) n) = n := by
  change (n ≫ (prodInr G H).hom.hom) ≫ snd G.X H.X = n
  rw [prodInr, comp_homOfPoints, ← productPointsEquiv_snd]
  simp [inrPoints]

omit [Mono j.hom.hom.left] in
private theorem isNormalizingPoint_prodRightIso (n : normalizerPoints j) :
    IsNormalizingPoint (T := P) I (rationalPoints.map (prodInr G H) n.val)
      (prodRightIso (T := T) (normalizingAut j n)) := by
  let σ := normalizingAut j n
  change I ≫ ((G ⊗ H).innerIso (rationalPoints.map (prodInr G H) n.val)).hom =
    CommGroupScheme.groupHom (prodRightIso (T := T) σ).hom ≫ I
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, innerIso_hom_comp, ← Category.assoc I,
      productTorusInclusion_fst]
    change (CommGroupScheme.groupHom p₁ ≫ i) ≫
      (G.innerIso (rationalPoints.map (fst G H) (rationalPoints.map (prodInr G H) n.val))).hom = _
    rw [map_prodInr_fst, innerIso_one_hom, Category.comp_id, ← Category.assoc]
    change _ = ((𝟙 T.toGrp ⊗ₘ CommGroupScheme.groupHom σ.hom) ≫
      fst T.toGrp U.toGrp) ≫ i
    rw [tensorHom_fst, Category.comp_id]
    rfl
  · rw [Category.assoc, Category.assoc, innerIso_hom_comp, ← Category.assoc I,
      productTorusInclusion_snd]
    change (CommGroupScheme.groupHom p₂ ≫ j) ≫
      (H.innerIso (rationalPoints.map (snd G H) (rationalPoints.map (prodInr G H) n.val))).hom = _
    rw [map_prodInr_snd, Category.assoc, isNormalizingPoint_normalizingAut j n,
      ← Category.assoc, ← Category.assoc]
    change (CommGroupScheme.groupHom p₂ ≫ CommGroupScheme.groupHom σ.hom) ≫ j =
      ((𝟙 T.toGrp ⊗ₘ CommGroupScheme.groupHom σ.hom) ≫ snd T.toGrp U.toGrp) ≫ j
    rw [tensorHom_snd]
    rfl

omit [Mono j.hom.hom.left] in
/-- The inclusion of the second factor takes normalizer points into product normalizer points. -/
def productNormalizerInr (n : normalizerPoints j) : normalizerPoints (T := P) I :=
  ⟨_, ⟨_, isNormalizingPoint_prodRightIso (i := i) n⟩⟩

omit [Mono j.hom.hom.left] in
@[simp] theorem productNormalizerInr_val (n : normalizerPoints j) :
    (productNormalizerInr (i := i) n).val = rationalPoints.map (prodInr G H) n.val := rfl

/-- A centralizer point of the second factor centralizes the product torus after inclusion. -/
theorem map_prodInr_mem_centralizerPoints {z : rationalPoints H} (hz : z ∈ centralizerPoints j) :
    rationalPoints.map (prodInr G H) z ∈ centralizerPoints I := by
  let n : normalizerPoints j := ⟨z, centralizerPoints_le_normalizerPoints j hz⟩
  have hσ := (isNormalizingPoint_normalizingAut j n).unique j
    (show IsNormalizingPoint j z (Iso.refl U) from hz)
  have hn := isNormalizingPoint_prodRightIso (i := i) n
  rw [hσ] at hn
  rw [mem_centralizerPoints]
  change I ≫ ((G ⊗ H).innerIso (rationalPoints.map (prodInr G H) z)).hom =
    (𝟙 T.toGrp ⊗ₘ 𝟙 U.toGrp) ≫ I at hn
  simpa only [id_tensorHom_id, Category.id_comp] using hn

@[simp] theorem productNormalizerSnd_inr (hT : IsSplitTorus T.toGrp) (n : normalizerPoints j) :
    productNormalizerSnd hT (productNormalizerInr (i := i) n) = n := by
  apply Subtype.ext
  exact map_prodInr_snd G H n.val

variable [hI : Mono (productTorusInclusion (T := T) (U := U) i j).hom.hom.left]

/-- The Weyl action on a character pulled back from the second factor is the pullback of
that factor's Weyl action. -/
theorem weylAction_productNormalizerSnd (hT : IsSplitTorus T.toGrp) (n : normalizerPoints (T := P) I)
    (a : characterLattice U) :
    @weylAction (Spec (CommRingCat.of k)) P (G ⊗ H) I hI n (p₂ ≫ a) =
      p₂ ≫ weylAction j (productNormalizerSnd hT n) a := by
  have h := normalizingAut_productNormalizerSnd hT n
  have hinv : (normalizingAut I n).inv ≫ p₂ =
      p₂ ≫ (normalizingAut j (productNormalizerSnd hT n)).inv := by
    apply (cancel_mono (normalizingAut j (productNormalizerSnd hT n)).hom).mp
    rw [Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  simp only [weylAction_apply, ← Category.assoc, hinv]

/-- Projection on real cocharacters intertwines the normalizer actions. -/
theorem cocharacterMapReal_productNormalizerSnd (hT : IsSplitTorus T.toGrp)
    (n : normalizerPoints (T := P) I) (v : V P) :
    cocharacterMapReal p₂ (@normalizerAction k _ P (G ⊗ H) I hI n v) =
      normalizerAction j (productNormalizerSnd hT n) (cocharacterMapReal p₂ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul r c =>
    rw [normalizerAction_tmul, cocharacterMapReal_tmul, cocharacterMapReal_tmul,
      normalizerAction_tmul, Category.assoc, normalizingAut_productNormalizerSnd hT n,
      ← Category.assoc]
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]

omit [Mono j.hom.hom.left] in
private theorem cocharacterMapReal_inr_fst (n : normalizerPoints j) (v : V P) :
    cocharacterMapReal p₁ (@normalizerAction k _ P (G ⊗ H) I hI
      (productNormalizerInr (i := i) n) v) = cocharacterMapReal p₁ v := by
  have hσ := (isNormalizingPoint_normalizingAut I (productNormalizerInr (i := i) n)).unique I
    (isNormalizingPoint_prodRightIso (i := i) n)
  have hfst : (normalizingAut I (productNormalizerInr (i := i) n)).hom ≫ p₁ = p₁ := by
    rw [hσ]
    apply Additive.toMul.injective
    change (𝟙 T.toGrp ⊗ₘ CommGroupScheme.groupHom (normalizingAut j n).hom) ≫
      fst T.toGrp U.toGrp = fst T.toGrp U.toGrp
    rw [tensorHom_fst, Category.comp_id]
  induction v using TensorProduct.inductionOn with
  | tmul r c =>
    rw [normalizerAction_tmul, cocharacterMapReal_tmul, cocharacterMapReal_tmul,
      Category.assoc, hfst]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]

omit [Mono j.hom.hom.left] hI in
/-- The real cocharacter of a product is the sum of its two included coordinates. -/
theorem cocharacterMapReal_prod_decomposition (v : V P) :
    cocharacterMapReal u₁ (cocharacterMapReal p₁ v) +
      cocharacterMapReal u₂ (cocharacterMapReal p₂ v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul r c =>
    simp only [cocharacterMapReal_tmul, ← TensorProduct.tmul_add, Category.assoc,
      ← Preadditive.comp_add, CommGroupScheme.prod_decomposition, Category.comp_id]
  | add v w hv hw =>
    simp only [map_add]
    rw [add_add_add_comm, hv, hw]

omit [Mono j.hom.hom.left] hI in
/-- Every real cocharacter in the second factor lifts through the product projection. -/
theorem cocharacterMapReal_prodSnd_surjective : Function.Surjective (cocharacterMapReal p₂) := by
  intro v
  refine ⟨cocharacterMapReal u₂ v, ?_⟩
  induction v using TensorProduct.inductionOn with
  | tmul r c =>
    simp only [cocharacterMapReal_tmul, Category.assoc, CommGroupScheme.prodInr_snd, Category.comp_id]
  | add v w hv hw => rw [map_add, map_add, hv, hw]

open Langlands.Geometry.Building in
/-- A reflection in the second torus acts as the corresponding reflection on the
product torus. -/
theorem realizesReflection_productNormalizerInr
    (hT : IsSplitTorus T.toGrp) {a : characterLattice U} {n : normalizerPoints j}
    (hn : RealizesReflection j a n) :
    @RealizesReflection k _ P (G ⊗ H) I hI
      (p₂ ≫ a) (productNormalizerInr (i := i) n) := by
  refine ⟨?_, ?_⟩
  · rw [weylAction_productNormalizerSnd hT, productNormalizerSnd_inr, hn.1, Preadditive.comp_neg]
  · intro v hv
    let m := productNormalizerInr (i := i) n
    change @normalizerAction k _ P (G ⊗ H) I hI m v = v
    have hright := cocharacterMapReal_productNormalizerSnd hT m v
    rw [show productNormalizerSnd hT m = n from productNormalizerSnd_inr hT n] at hright
    have hv' : eval U a (cocharacterMapReal p₂ v) = 0 := by
      rwa [eval_cocharacterMapReal]
    rw [show normalizerAction j n (cocharacterMapReal p₂ v) = _ from hn.2 _ hv'] at hright
    rw [← cocharacterMapReal_prod_decomposition
        (@normalizerAction k _ P (G ⊗ H) I hI m v),
      cocharacterMapReal_inr_fst n, hright, cocharacterMapReal_prod_decomposition]

end Langlands.GroupScheme
