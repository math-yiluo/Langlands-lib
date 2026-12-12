import Langlands.LinearAlgebra.CrystallographicWeightDatum
import Langlands.LinearAlgebra.SimpleReflectionWords

noncomputable section

open Function Module Set Submodule

namespace Langlands.LinearAlgebra

variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) (b : P.Base)

local notation "Q" => crystallographicWeightDatum P
local notation "W" => Dual ℤ (P.corootSpan ℤ)

private def simpleCorootLatticeBasis : Basis b.support ℤ (P.corootSpan ℤ) :=
  b.flip.toWeightBasisInt

private theorem simpleCorootLatticeBasis_apply (i : b.support) :
    simpleCorootLatticeBasis P b i = P.corootSpanMem ℤ i :=
  Subtype.ext (b.flip.coe_toWeightBasisInt_apply i)

private def weightCoordinates : W →+ (b.support → K) where
  toFun w i := algebraMap ℤ K (w (P.corootSpanMem ℤ i))
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

variable [P.IsRootSystem]

/-- Realize an integral weight in the original root space by evaluating it
    on the simple coroot basis. -/
def crystallographicWeightRealization : W →ₗ[ℤ] M :=
  (P.toPerfPair.symm.toLinearMap.restrictScalars ℤ).comp
    ((b.toCoweightBasis.constr ℤ).toLinearMap.comp (weightCoordinates P b).toIntLinearMap)

omit [CharZero K] in
private theorem pairing_crystallographicWeightRealization_simple (w : W) (i : b.support) :
    P.toLinearMap (crystallographicWeightRealization P b w) (P.coroot i) =
      algebraMap ℤ K (w (P.corootSpanMem ℤ i)) := by
  let l := b.toCoweightBasis.constr ℤ (weightCoordinates P b w)
  change P.toPerfPair (P.toPerfPair.symm l) (P.coroot i) = _
  rw [P.toPerfPair.apply_symm_apply, ← b.toCoweightBasis_apply i]
  exact b.toCoweightBasis.constr_basis ℤ (weightCoordinates P b w) i

/-- The realization recovers the integral evaluation on the whole
    coroot lattice. -/
theorem pairing_crystallographicWeightRealization (w : W) (y : P.corootSpan ℤ) :
    P.toLinearMap (crystallographicWeightRealization P b w) y.val =
      algebraMap ℤ K (w y) := by
  let l := (P.toLinearMap (crystallographicWeightRealization P b w)).restrictScalars ℤ
  have h : l.comp (P.corootSpan ℤ).subtype = (Algebra.linearMap ℤ K).comp w := by
    apply (simpleCorootLatticeBasis P b).ext
    intro i
    rw [simpleCorootLatticeBasis_apply]
    exact pairing_crystallographicWeightRealization_simple P b w i
  exact LinearMap.congr_fun h y

theorem crystallographicWeightRealization_injective :
    Injective (crystallographicWeightRealization P b) := by
  intro u v huv
  ext y
  apply (FaithfulSMul.algebraMap_injective ℤ K)
  rw [← pairing_crystallographicWeightRealization P b u,
    ← pairing_crystallographicWeightRealization P b v, huv]

variable [P.IsCrystallographic] [Finite ι]

@[simp]
theorem crystallographicWeightRealization_root (i : ι) :
    crystallographicWeightRealization P b ((Q).root i) = P.root i := by
  apply P.toPerfPair.injective
  apply b.toCoweightBasis.ext
  intro j
  rw [b.toCoweightBasis_apply]
  change P.toLinearMap (crystallographicWeightRealization P b ((Q).root i)) (P.coroot j) =
    P.toLinearMap (P.root i) (P.coroot j)
  exact (pairing_crystallographicWeightRealization_simple P b ((Q).root i) j).trans
    (algebraMap_crystallographicWeightDatum_pairing P i j)

/-- The integral weight realization intertwines the root reflections. -/
theorem crystallographicWeightRealization_reflection (i : ι) (w : W) :
    crystallographicWeightRealization P b ((Q).reflection i w) =
      P.reflection i (crystallographicWeightRealization P b w) := by
  rw [(Q).reflection_apply, P.reflection_apply, map_sub, map_smul, crystallographicWeightRealization_root,
    ← Int.cast_smul_eq_zsmul K]
  have h := pairing_crystallographicWeightRealization P b w (P.corootSpanMem ℤ i)
  change P.toLinearMap (crystallographicWeightRealization P b w) (P.coroot i) =
    ((Q).toLinearMap w ((Q).coroot i) : K) at h
  change crystallographicWeightRealization P b w - ((Q).toLinearMap w ((Q).coroot i) : K) • P.root i =
    crystallographicWeightRealization P b w -
      P.toLinearMap (crystallographicWeightRealization P b w) (P.coroot i) • P.root i
  rw [h]

private theorem mem_closure_image_iff_of_injective {A B : Type*} [AddMonoid A] [AddMonoid B]
    (f : A →+ B) (hf : Injective f) {x : A} {t : Set A} :
    x ∈ AddSubmonoid.closure t ↔ f x ∈ AddSubmonoid.closure (f '' t) := by
  rw [← AddMonoidHom.map_mclosure]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact hf hyx ▸ hy

theorem crystallographicWeightDatum_mem_rootClosure_iff (x : W) (s : Set ι) :
    x ∈ AddSubmonoid.closure ((Q).root '' s) ↔
      crystallographicWeightRealization P b x ∈ AddSubmonoid.closure (P.root '' s) := by
  have h := mem_closure_image_iff_of_injective (crystallographicWeightRealization P b).toAddMonoidHom
    (crystallographicWeightRealization_injective P b) (x := x) (t := (Q).root '' s)
  have hs : (crystallographicWeightRealization P b) '' ((Q).root '' s) = P.root '' s := by
    rw [← Set.image_comp]
    exact congrArg (fun f : ι → M => f '' s) (funext (crystallographicWeightRealization_root P b))
  exact hs ▸ h

/-- The integral weight datum inherits the original simple indices and
    positive-root cone. -/
def crystallographicWeightDatumBase : (Q).Base where
  support := b.support
  linearIndepOn_root := by
    apply LinearIndependent.of_comp (crystallographicWeightRealization P b)
    convert b.linearIndepOn_root.restrict_scalars' ℤ using 1
    funext i
    exact crystallographicWeightRealization_root P b i
  linearIndepOn_coroot := by
    apply LinearIndependent.of_comp (P.corootSpan ℤ).subtype
    exact b.linearIndepOn_coroot.restrict_scalars' ℤ
  root_mem_or_neg_mem i := by
    rw [crystallographicWeightDatum_mem_rootClosure_iff P b, crystallographicWeightDatum_mem_rootClosure_iff P b]
    simpa only [crystallographicWeightRealization_root, map_neg] using b.root_mem_or_neg_mem i
  coroot_mem_or_neg_mem i := by
    let f := (P.corootSpan ℤ).subtype.toAddMonoidHom
    have h (x : P.corootSpan ℤ) :
        x ∈ AddSubmonoid.closure ((Q).coroot '' (b.support : Set ι)) ↔
          x.val ∈ AddSubmonoid.closure (P.coroot '' (b.support : Set ι)) := by
      have h := mem_closure_image_iff_of_injective f Subtype.val_injective
        (x := x) (t := (Q).coroot '' (b.support : Set ι))
      rwa [← Set.image_comp] at h
    rw [h, h]
    exact b.coroot_mem_or_neg_mem i

/-- The integral Weyl vector is the functional taking value one on
    each of the simple coroots. -/
def crystallographicWeylVector : W :=
  (simpleCorootLatticeBasis P b).constr ℤ (fun _ => 1)

theorem crystallographicWeylVector_pairing_simple (i : (crystallographicWeightDatumBase P b).support) :
    (Q).toLinearMap (crystallographicWeylVector P b) ((Q).coroot i) = 1 := by
  let j : b.support := i
  change crystallographicWeylVector P b (P.corootSpanMem ℤ j) = 1
  rw [← simpleCorootLatticeBasis_apply P b j, crystallographicWeylVector]
  exact (simpleCorootLatticeBasis P b).constr_basis ℤ _ j

open WeylCharacter DominantTriangular in
/-- The integral Weyl vector is half the sum of the positive roots. -/
theorem twice_crystallographicWeylVector [P.IsReduced] :
    2 • crystallographicWeylVector P b =
      ∑ᶠ (i : ι) (_ : (Q).root i ∈ positiveCone (Q) (crystallographicWeightDatumBase P b)),
        (Q).root i := by
  apply (simpleCorootLatticeBasis P b).ext
  intro i
  rw [simpleCorootLatticeBasis_apply]
  let j : (crystallographicWeightDatumBase P b).support := i
  change 2 • (Q).toLinearMap (crystallographicWeylVector P b) ((Q).coroot j) =
    (Q).toLinearMap _ ((Q).coroot j)
  rw [crystallographicWeylVector_pairing_simple P b j,
    pairing_sum_positiveRoots_eq_two (crystallographicWeightDatumBase P b) j]
  rfl

end Langlands.LinearAlgebra
