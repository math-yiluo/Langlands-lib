import Langlands.Geometry.Perverse.SimpleStratum
import Langlands.Geometry.Perverse.SimpleSupportProof
import Langlands.Geometry.Perverse.ClosedHeartProof
import Langlands.Geometry.Perverse.LisseHeartProof
import Langlands.Geometry.Perverse.GenericLissityProof

/-! # Restricting a simple perverse sheaf to the smooth part of its support -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Z : Scheme.{u}}

private theorem reducedSupport (K : Db ℓ X) :
    ∃ (Z : Scheme.{u}) (_ : AlgebraicGeometry.IsReduced Z) (i : Z ⟶ X) (_ : IsClosedImmersion i),
      Set.range i.base = closedSupport ℓ K := by
  let T : TopologicalSpace.Closeds X := ⟨closedSupport ℓ K, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal T
  refine ⟨I.subscheme, inferInstance, I.subschemeι, inferInstance, ?_⟩
  rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- The nonzero locus of the pullback to the closed support is dense there. -/
theorem dense_nonzeroLocus_pull (K : Db ℓ X) (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : Set.range i.base = closedSupport ℓ K) :
    Dense (nonzeroLocus ℓ ((pull ℓ i).obj K)) := by
  have hs : nonzeroLocus ℓ K ⊆ Set.range i.base := hi.symm ▸ subset_closure
  rw [nonzeroLocus_pull]
  intro z
  rw [i.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_preimage_eq_of_subset hs]
  exact show i z ∈ closedSupport ℓ K from hi ▸ Set.mem_range_self (f := i.base) z

private theorem nonzero_on_support (K : Heart ℓ X) (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : Set.range i.base = closedSupport ℓ K.obj) (r : PushStable ℓ i) (b : ClosedBounds ℓ i r)
    (L : Heart ℓ Z) (e : (pushHeart ℓ i r b).obj L ≅ K)
    (U : Z.Opens) [TopologicalSpace.NoetherianSpace U.toScheme] (hu : (U : Set Z).Nonempty)
    (h : PreservesHeart ℓ U.ι) : ¬ IsZero ((restrictHeart ℓ U.ι h).obj L) := by
  have : IsIso (pullPush ℓ i r).counit := isIso_pullPush_counit ℓ i r (Or.inr inferInstance)
  let c : (pull ℓ i).obj ((push ℓ i r).obj L.obj) ≅ L.obj :=
    (asIso (pullPush ℓ i r).counit).app L.obj
  let g : (pull ℓ i).obj K.obj ≅ L.obj :=
    (pull ℓ i).mapIso ((heart ℓ X).ι.mapIso e.symm) ≪≫ c
  have hn := (dense_nonzeroLocus_pull ℓ K.obj i hi).inter_open_nonempty _ U.isOpen hu
  rw [Set.inter_comm] at hn
  have hr : Set.range U.ι.base = (U : Set Z) := U.range_ι
  have hz := (nonzeroLocus_meets_iff ℓ U.ι ((pull ℓ i).obj K.obj)).mp (hr.symm ▸ hn)
  intro hzero
  exact hz (((isZero_heart_iff ℓ _).mp hzero).of_iso ((pull ℓ U.ι).mapIso g))

set_option maxHeartbeats 1200000 in
theorem simpleStratum : SimpleStratumStatement.{u} := by
  intro F _ hF ℓ _ hne X a _ _ K _
  have : PerfectField F := by
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · infer_instance
    · have : IsAlgClosed F := halg.1
      infer_instance
  obtain ⟨Z, _, i, _, hi⟩ := reducedSupport ℓ K.obj
  have hZ : IrreducibleSpace Z := by
    rw [i.isClosedEmbedding.toIsEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace, hi]
    exact (simpleSupport F hF ℓ hne X a K).2 inferInstance
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ a)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (i ≫ a)
  have : IsNoetherian Z := ⟨⟩
  obtain ⟨r, b, _, _, he, hs⟩ := closedHeart F hF ℓ hne X Z a i
  obtain ⟨L, ⟨e⟩⟩ := (he K).mp hi.ge
  have hL := (hs L).mp (Simple.of_iso e)
  obtain ⟨U, d, ha, hu, hd, hl⟩ := genericLissity F ℓ Z (i ≫ a) L.obj
  have : IsAffine U.toScheme := ha
  have : IrreducibleSpace U.toScheme := hu
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact U.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hn := (isIrreducible_iff_irreducibleSpace.mpr hu).nonempty
  obtain ⟨h, I, hI⟩ := openIntermediate F hF ℓ hne Z U.toScheme (i ≫ a) U.ι
  let A := (restrictHeart ℓ U.ι h).obj L
  obtain ⟨_, _, _, _, extend, _, simple_iff⟩ := hI.1
  obtain ⟨hb, hA⟩ := (simple_iff L).mp
    ⟨hL, nonzero_on_support ℓ K i hi r b L e U hn h⟩
  obtain ⟨f⟩ := extend L hb
  obtain ⟨M, hM, g, hm⟩ := (lisseHeart F hF ℓ hne U.toScheme (U.ι ≫ i ≫ a) d).2 A hl
  exact ⟨Z, i, inferInstance, r, b, inferInstance, hZ, hi, U, d, U.isOpen.dense hn, ha, hu,
    hd, h, I, A, M, hM, hI, hA, hm hA, g, ⟨e.symm ≪≫ (pushHeart ℓ i r b).mapIso f⟩⟩

end Langlands.Geometry.Perverse
