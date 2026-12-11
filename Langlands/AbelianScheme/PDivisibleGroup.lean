import Langlands.AbelianScheme.Basic
import Langlands.AbelianScheme.MultiplicationIsogenyProof
import Langlands.AlgebraicGeometry.AffineClosedFactorizationLocus
import Langlands.Geometry.FormalGroup.PDivisibleGroupSchemeTower
import Langlands.GroupScheme.FactoredKernel
import Langlands.GroupScheme.HomScheme.AdicTorsionRestriction
import Langlands.GroupScheme.SmoothTorsionEtale

/-! # The p-divisible group of an abelian scheme over an affine base -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.AbelianScheme

open GroupScheme CommGroupScheme

variable {R : CommRingCat.{u}} (A : AbelianScheme (Spec R)) (p : ℕ) [Fact p.Prime]

local notation "G" => A.toGrp
local notation "pn" n:max => ((p ^ n : ℕ) : ℤ)
local notation "iₙ" n:max => torsionι G (pn n)
local notation "mult" n:max => GroupScheme.multiplication G (pn n)

private theorem multiplication_pow_isogeny (n : ℕ) :
    GroupScheme.IsIsogeny (mult n) :=
  GroupScheme.multiplicationIsogeny _ G inferInstance inferInstance inferInstance _
    (by exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero)

private abbrev torsionPowerInclusions : ℕ ⥤ CommGroupScheme (Spec R) where
  obj n := { toGrp := torsion G (pn n) }
  map i := Additive.ofMul (torsionInclusionOfDvd (H := G) (pow_dvd_pow p (leOfHom i)))
  map_id n := by
    change Additive.ofMul _ = Additive.ofMul (𝟙 (torsion G (pn n)))
    congr 1
    apply torsion_hom_ext
    simp only [torsionInclusionOfDvd_ι, Category.id_comp]
  map_comp i j := by
    change Additive.ofMul _ = Additive.ofMul (_ ≫ _)
    congr 1
    apply torsion_hom_ext
    simp only [toMul_ofMul, Category.assoc, torsionInclusionOfDvd_ι]

omit [Fact p.Prime] in
private theorem torsionPowerFactor {m n : ℕ} (hmn : m ≤ n) :
    mult (n - m) ≫ mult m = mult n := by
  rw [← multiplication_mul, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hmn]

private def torsionPowerTransfer {m n : ℕ} (i : m ⟶ n) :
    (torsionPowerInclusions A p).obj n ⟶ (torsionPowerInclusions A p).obj m :=
  Additive.ofMul <| FactoredKernel.map (mult n) (mult (n - m)) (mult m)
    (torsionPowerFactor A p (leOfHom i))

omit [Fact p.Prime] in
@[reassoc]
private theorem transfer_ι {m n : ℕ} (i : m ⟶ n) :
    (torsionPowerTransfer A p i).toMul ≫ iₙ m = iₙ n ≫ mult (n - m) :=
  FactoredKernel.map_comp _ _ _ (torsionPowerFactor A p (leOfHom i))

omit [Fact p.Prime] in
@[reassoc]
private theorem inclusion_ι {m n : ℕ} (i : m ⟶ n) :
    ((torsionPowerInclusions A p).map i).toMul ≫ iₙ n = iₙ m :=
  torsionInclusionOfDvd_ι (pow_dvd_pow p (leOfHom i))

private theorem transfer_isogeny {m n : ℕ} (i : m ⟶ n) :
    GroupScheme.IsIsogeny (torsionPowerTransfer A p i).toMul := by
  have h := multiplication_pow_isogeny A p (n - m)
  have hpb := FactoredKernel.isPullback_scheme (mult n) (mult (n - m)) (mult m)
    (torsionPowerFactor A p (leOfHom i))
  exact ⟨MorphismProperty.of_isPullback hpb h.1,
    MorphismProperty.of_isPullback hpb h.2.1, MorphismProperty.of_isPullback hpb h.2.2⟩

private theorem transfer_fppf {m n : ℕ} (i : m ⟶ n) (B : CommAlgCat.{u} R)
    (y : affineTest B ⟶ ((torsionPowerInclusions A p).obj m).X) :
    ∃ (C : CommAlgCat.{u} R) (φ : B ⟶ C),
      φ.hom.toRingHom.FaithfullyFlat ∧ φ.hom.FinitePresentation ∧
        ∃ x : affineTest C ⟶ ((torsionPowerInclusions A p).obj n).X,
          x ≫ (torsionPowerTransfer A p i).toMul.hom.hom = (algSpec R).map φ.op ≫ y := by
  let q := (torsionPowerTransfer A p i).toMul.hom.hom
  let hq := transfer_isogeny A p i
  let Y := pullback q y
  let f : Y ⟶ affineTest B := pullback.snd q y
  let g : Y ⟶ ((torsionPowerInclusions A p).obj n).X := pullback.fst q y
  have hf : g ≫ q = f ≫ y := pullback.condition
  have hpb := (IsPullback.of_hasPullback q y).map (Over.forget (Spec R))
  have : IsFinite f.left := MorphismProperty.of_isPullback hpb hq.1
  have : Flat f.left := MorphismProperty.of_isPullback hpb hq.2.1
  have : Surjective f.left := MorphismProperty.of_isPullback hpb hq.2.2
  have hqLfp : LocallyOfFinitePresentation q.left := by
    change LocallyOfFinitePresentation (torsionPowerTransfer A p i).toMul.hom.hom.left
    have hmul : LocallyOfFinitePresentation (mult (n - m)).hom.hom.left := by
      have : LocallyOfFinitePresentation ((mult (n - m)).hom.hom.left ≫ A.X.hom) := by
        rw [Over.w]
        infer_instance
      exact Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_comp _ A.X.hom
    exact MorphismProperty.of_isPullback
      (FactoredKernel.isPullback_scheme (mult n) (mult (n - m)) (mult m)
        (torsionPowerFactor A p (leOfHom i))) hmul
  have : LocallyOfFinitePresentation f.left := MorphismProperty.of_isPullback hpb hqLfp
  have : IsAffine (affineTest B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have : IsAffine Y.left := isAffine_of_isAffineHom f.left
  let C := ((algΓ R).obj Y).unop
  let e : Y ≅ affineTest C :=
    Langlands.AlgebraicGeometry.AffineClosedFactorizationLocus.coordinateIso R Y
  let φ : B ⟶ C := ((algSpec.fullyFaithful (R := R)).preimage (e.inv ≫ f)).unop
  have hφ : (algSpec R).map φ.op = e.inv ≫ f :=
    (algSpec.fullyFaithful (R := R)).map_preimage _
  have hφ' : Spec.map (CommRingCat.ofHom φ.hom.toRingHom) = e.inv.left ≫ f.left :=
    congrArg (fun k => k.left) hφ
  refine ⟨C, φ, (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ.hom.toRingHom)).mp ⟨?_, ?_⟩,
    (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom φ.hom.toRingHom)).mp ?_,
    e.inv ≫ g, ?_⟩
  · rw [hφ']
    infer_instance
  · rw [hφ']
    infer_instance
  · rw [hφ']
    infer_instance
  · rw [hφ, Category.assoc, hf, Category.assoc]

private theorem torsionPowerShortExact (m n : ℕ) :
    AffineFppfShortExact
      ((torsionPowerInclusions A p).map (homOfLE (Nat.le_add_left n m)))
      (torsionPowerTransfer A p (homOfLE (Nat.le_add_right m n))) := by
  let i := (torsionPowerInclusions A p).map (homOfLE (Nat.le_add_left n m))
  let q := torsionPowerTransfer A p (homOfLE (Nat.le_add_right m n))
  have hi := congrArg (fun k => k.hom.hom)
    (inclusion_ι A p (homOfLE (Nat.le_add_left n m)))
  have hq := congrArg (fun k => k.hom.hom)
    (transfer_ι A p (homOfLE (Nat.le_add_right m n)))
  change i.toMul.hom.hom ≫ (iₙ (m + n)).hom.hom = (iₙ n).hom.hom at hi
  change q.toMul.hom.hom ≫ (iₙ m).hom.hom =
    (iₙ (m + n)).hom.hom ≫ (mult (m + n - m)).hom.hom at hq
  rw [Nat.add_sub_cancel_left] at hq
  refine ⟨?_, ?_, transfer_fppf A p _⟩
  · intro B x y h
    change x ≫ i.toMul.hom.hom = y ≫ i.toMul.hom.hom at h
    apply (cancel_mono (iₙ n).hom.hom).mp
    simpa only [Category.assoc, hi] using congrArg (fun z => z ≫ (iₙ (m + n)).hom.hom) h
  · intro B x
    change x ≫ q.toMul.hom.hom = 1 ↔ ∃ y, y ≫ i.toMul.hom.hom = x
    rw [← cancel_mono (iₙ m).hom.hom, Category.assoc, hq, MonObj.one_comp,
      ← Category.assoc, GroupScheme.points_multiplication G (pn n) (affineTest B)]
    constructor
    · intro hx
      obtain ⟨y, hy, _⟩ := (existsUnique_torsion_lift_iff G (pn n) (affineTest B)
        (x ≫ (iₙ (m + n)).hom.hom)).mpr hx
      refine ⟨y, (cancel_mono (iₙ (m + n)).hom.hom).mp ?_⟩
      simpa only [Category.assoc, hi] using hy
    · rintro ⟨y, rfl⟩
      rw [Category.assoc, hi]
      exact (mem_torsionPoints G (pn n) _ _).mp (torsionPointsEquiv G (pn n) _ y).property

/-- The actual p-power kernel tower of an abelian scheme over an affine base. -/
def pDivisibleGroup : PDivisibleGroup R p where
  inclusions := torsionPowerInclusions A p
  transfer := torsionPowerTransfer A p
  transfer_id n := by
    change Additive.ofMul (torsionPowerTransfer A p (𝟙 n)).toMul =
      Additive.ofMul (𝟙 (torsion G (pn n)))
    congr 1
    apply torsion_hom_ext (pn n)
    change (torsionPowerTransfer A p (𝟙 n)).toMul ≫ iₙ n = 𝟙 _ ≫ iₙ n
    rw [transfer_ι, Nat.sub_self, pow_zero, Nat.cast_one, multiplication_one,
      Category.comp_id, Category.id_comp]
  transfer_comp i j := by
    rename_i l m n
    change Additive.ofMul (torsionPowerTransfer A p (i ≫ j)).toMul =
      Additive.ofMul ((torsionPowerTransfer A p j).toMul ≫ (torsionPowerTransfer A p i).toMul)
    congr 1
    apply torsion_hom_ext (pn l)
    change (torsionPowerTransfer A p (i ≫ j)).toMul ≫ iₙ l =
      ((torsionPowerTransfer A p j).toMul ≫ (torsionPowerTransfer A p i).toMul) ≫ iₙ l
    rw [transfer_ι, Category.assoc, transfer_ι, ← Category.assoc, transfer_ι,
      Category.assoc, ← multiplication_mul, ← Nat.cast_mul, ← pow_add]
    have hlm := leOfHom i
    have hmn := leOfHom j
    rw [show n - m + (m - l) = n - l by omega]
  finiteLocallyFree n := by
    have h := multiplication_pow_isogeny A p n
    exact ⟨MorphismProperty.of_isPullback (torsion_isPullback_scheme G (pn n)) h.1,
      MorphismProperty.of_isPullback (torsion_isPullback_scheme G (pn n)) h.2.1,
      torsion_locallyOfFinitePresentation_of_smooth G (p ^ n)⟩
  multiplication i := by
    rename_i m n
    change Additive.ofMul ((torsionPowerTransfer A p i).toMul ≫
      ((torsionPowerInclusions A p).map i).toMul) =
        Additive.ofMul ((𝟙 (torsion G (pn n))) ^ (p ^ (n - m)))
    congr 1
    apply torsion_hom_ext (pn n)
    change ((torsionPowerTransfer A p i).toMul ≫ ((torsionPowerInclusions A p).map i).toMul) ≫
      iₙ n = ((𝟙 (torsion G (pn n))) ^ (p ^ (n - m))) ≫ iₙ n
    rw [Category.assoc, inclusion_ι, transfer_ι]
    simp only [MonObj.pow_comp, GroupScheme.multiplication, zpow_natCast, MonObj.comp_pow,
      Category.id_comp, Category.comp_id]
  shortExact := torsionPowerShortExact A p

end Langlands.AbelianScheme
