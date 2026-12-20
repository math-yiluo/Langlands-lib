import Langlands.Geometry.Perverse.LisseBoundary
import Langlands.Geometry.Perverse.LisseHeartProof
import Langlands.Geometry.Perverse.ClosedImageProof
import Langlands.Geometry.Perverse.LisseVerdierDualProof
import Langlands.Geometry.Perverse.DualizingVanishingProof
import Langlands.Geometry.Perverse.OrdinaryBoundsProof
import WeilConjectures.ConstructibleSheaf.LisseLocus

/-! # Vanishing at the boundary of a smooth lisse stratum -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CategoryTheory.Limits
open scoped CategoryTheory.Obj ZeroObject
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [PerfectField F]
  [Fact (ringChar F).Prime] [Fact (ringChar F ≠ ℓ)] {X U : Over (Spec (.of F))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  (j : U ⟶ X) [IsOpenImmersion j.left]

omit [PerfectField F] [Fact (ringChar F).Prime] [Fact (ringChar F ≠ ℓ)]
    [IsSeparated X.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom] in
private lemma dimBoundary [IrreducibleSpace X.left] [Nonempty U.left]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [Nonempty (overClosedComplementObj j).left] :
    ∃ e : ℕ, e < d ∧ topologicalKrullDim (overClosedComplementObj j).left ≤ (e : ℕ∞) := by
  let Z := overClosedComplementObj j
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom d
  have h := topologicalKrullDim_compl_lt_of_dense (topologicalKrullDim_ne_top_of_compactSpace X.hom)
    (j.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _))
    j.left.isOpenEmbedding.isOpen_range
  have hZ : topologicalKrullDim Z.left < (d : ℕ∞) := by
    rw [(overClosedComplement j).left.isClosedEmbedding.isEmbedding.topologicalKrullDim_eq_range,
      range_overClosedComplement]
    exact h.trans_eq hd
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1
    (ne_bot_of_le_ne_bot (by simp) (topologicalKrullDim_nonneg (X := Z.left)))
  obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.1 (show a ≠ ⊤ by
    rintro rfl
    exact topologicalKrullDim_ne_top_of_compactSpace Z.hom ha.symm)
  have he : topologicalKrullDim Z.left = (e : ℕ∞) := ha.symm
  rw [he] at hZ
  exact ⟨e, Nat.cast_lt.mp hZ, he.le⟩

set_option maxHeartbeats 1600000 in
private lemma boundaryPairing (e d : ℕ) (hed : e < d)
    (he : topologicalKrullDim (overClosedComplementObj j).left ≤ (e : ℕ∞))
    (B A : Db ℓ X.left) (hB : B.obj.IsLE (-(2 * d : ℤ))) (hA : le ℓ X.left d A)
    (h0 : IsZero ((pull ℓ j.left).obj A)) (f : B ⊗ A ⟶ dualizingComplex ℓ X) : f = 0 := by
  let i := overClosedComplement j
  let P := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j
  have hBA : IsZero ((pull ℓ j.left).obj (B ⊗ A)) := by
    have := (boundedConstructibleTensorIhomAdjunction (X := U) (P.obj B)).isLeftAdjoint
    exact (((curriedTensor (Db ℓ U.left)).obj (P.obj B)).map_isZero h0).of_iso
      (Functor.Monoidal.μIso P B A).symm
  have hc : Set.range j.left.base = (Set.range i.left.base)ᶜ := by
    rw [range_overClosedComplement, compl_compl]
  let r : PushStable ℓ i.left := boundedConstructible_rightDerivedLowerStar_obj_of_ringChar_ne ℓ i
  have := (closedSupport_subset_iff_isIso ℓ i.left r _).mp
    ((closedSupport_subset_iff ℓ i.left j.left hc _).mpr hBA)
  let u := asIso ((pullPush ℓ i.left r).unit.app (B ⊗ A))
  let v := (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ i).app
    ((pull ℓ i.left).obj (B ⊗ A))
  let w := v ≪≫ u.symm
  rw [← cancel_epi w.hom, comp_zero]
  let Q := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ i
  let E := ((boundedConstructibleUpperShriekAdjunction ℓ i).homEquiv (Q.obj (B ⊗ A))
    (dualizingComplex ℓ X)).trans (Iso.homCongr (Functor.Monoidal.μIso Q B A).symm
      (upperShriekDualizingComplexIso ℓ i))
  have h := dualizingVanishing F ℓ (overClosedComplementObj j) e he (-(2 * d : ℤ)) d
    (by omega) _ _ (isLE_pull ℓ i.left B _ hB) (le_pull ℓ i.left A _ hA)
  exact E.injective ((h (E _)).trans (h (E 0)).symm)

set_option maxHeartbeats 1800000 in
private lemma boundaryToLisse (e d : ℕ) (hed : e < d)
    (he : topologicalKrullDim (overClosedComplementObj j).left ≤ (e : ℕ∞))
    [SmoothOfRelativeDimension d X.hom] (M : Modules ℓ X.left)
    (hM : ProEtale.IsLocallyFree (coeff ℓ X.left) M)
    (A : Heart ℓ X.left) (h0 : IsZero ((pull ℓ j.left).obj A.obj))
    (f : A.obj ⟶ shiftedLisse ℓ d M hM) : f = 0 := by
  let B := lisseSingle ℓ M hM
  let D := verdierDual ℓ (X := X) B
  obtain ⟨⟨N, ⟨i⟩⟩, h⟩ := lisseVerdierDual F ℓ X d M hM
  have hD : D.obj.IsLE (-(2 * d : ℤ)) := DerivedCategory.TStructure.t.isLE_of_iso i.symm _
  let T := A.obj⟦-(d : ℤ)⟧
  have hT := le_shift ℓ X.left 0 (-(d : ℤ)) d (by omega) A.obj A.property.1
  let P := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j
  have h0' : IsZero ((pull ℓ j.left).obj T) :=
    ((shiftFunctor _ (-(d : ℤ))).map_isZero h0).of_iso ((P.commShiftIso (-(d : ℤ))).app A.obj)
  have hv := boundaryPairing ℓ j e d hed he D T hD hT h0'
  obtain ⟨E⟩ := h T
  have hz (g : T ⟶ B) : g = 0 := E.injective ((hv (E g)).trans (hv (E 0)).symm)
  let s := ((DerivedCategory.singleFunctors (Modules ℓ X.left)).shiftIso (-(d : ℤ)) 0
    (-(d : ℤ)) (by omega)).app M
  let t : (shiftedLisse ℓ d M hM) ⟦-(d : ℤ)⟧ ≅ B := ObjectProperty.isoMk _
    (((ProEtale.boundedConstructible (coeff ℓ X.left)).ι.commShiftIso (-(d : ℤ))).app
      (shiftedLisse ℓ d M hM) ≪≫ s)
  apply (shiftFunctor _ (-(d : ℤ))).map_eq_zero_iff.mp
  rw [← cancel_mono t.hom, zero_comp]
  exact hz _

set_option maxHeartbeats 1400000 in
omit [PerfectField F] [Fact (ringChar F).Prime] [IsSeparated X.hom] [IsSeparated U.hom] in
private lemma lisseToBoundary (e d : ℕ) (hed : e < d)
    (he : topologicalKrullDim (overClosedComplementObj j).left ≤ (e : ℕ∞))
    (K : Db ℓ X.left) (hK : K.obj.IsLE (-(d : ℤ)))
    (A : Heart ℓ X.left) (h0 : IsZero ((pull ℓ j.left).obj A.obj)) (f : K ⟶ A.obj) : f = 0 := by
  let i := overClosedComplement j
  have hc : Set.range j.left.base = (Set.range i.left.base)ᶜ := by
    rw [range_overClosedComplement, compl_compl]
  obtain ⟨r, _, b, hs⟩ := closedImage F ℓ Fact.out X.left _ X.hom i.left
  have := (hs _).mp ((closedSupport_subset_iff ℓ i.left j.left hc _).mpr h0)
  let u := asIso ((pullPush ℓ i.left r).unit.app A.obj)
  have hg := (b ((pull ℓ i.left).obj A.obj) 0).2.mp
    ((ge ℓ X.left 0).prop_of_iso u A.property.2)
  have := isLE_pull ℓ i.left K _ hK
  have hle := le_of_ordinary ℓ ((pull ℓ i.left).obj K) (0 - 1) e he
    (DerivedCategory.TStructure.t.isLE_of_le _ (-(d : ℤ)) (0 - 1 - e) (by omega))
  let E := (pullPush ℓ i.left r).homEquiv K ((pull ℓ i.left).obj A.obj)
  rw [← cancel_mono u.hom, zero_comp]
  exact E.symm.injective ((hg _ hle _).trans (hg _ hle _).symm)

set_option maxHeartbeats 2200000 in
/-- A shifted lisse sheaf satisfies the boundary criterion for every nonempty open. -/
theorem lisseBoundary : LisseBoundaryStatement.{u} := by
  intro F _ hF ℓ _ hne X _ _ a _ _ d _ K hK U _ j _ hj A h0
  by_cases hz : IsZero A
  · exact ⟨fun _ ↦ hz.eq_of_src _ _, fun _ ↦ hz.eq_of_tgt _ _⟩
  have : PerfectField F := by
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · infer_instance
    · have : IsAlgClosed F := halg.1
      infer_instance
  have : Fact (ringChar F).Prime := by
    constructor
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · exact CharP.prime_ringChar F
    · rw [← Algebra.ringChar_eq k F]
      exact CharP.prime_ringChar k
  have : Fact (ringChar F ≠ ℓ) := ⟨hne⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let Y := Over.mk a
  let V := Over.mk (j ≫ a)
  let p : V ⟶ Y := Over.homMk j
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType a)
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact a)
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated a)
  have : IrreducibleSpace Y.left := inferInstanceAs (IrreducibleSpace X)
  have : SmoothOfRelativeDimension d Y.hom := inferInstanceAs (SmoothOfRelativeDimension d a)
  have : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (j ≫ a))
  have : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (j ≫ a))
  have : IsSeparated V.hom := inferInstanceAs (IsSeparated (j ≫ a))
  have : Nonempty V.left := inferInstanceAs (Nonempty U)
  have : IsOpenImmersion p.left := inferInstanceAs (IsOpenImmersion j)
  let i := overClosedComplement p
  have hc : Set.range j.base = (Set.range i.left.base)ᶜ := by
    rw [range_overClosedComplement, compl_compl]; rfl
  have h0' : IsZero ((pull ℓ j).obj A.obj) := (isZero_heart_iff ℓ _).mp h0
  have : Nonempty (overClosedComplementObj p).left := by
    obtain ⟨x, hx⟩ := (nonzeroLocus_nonempty_iff ℓ A.obj).mpr
      (fun h ↦ hz ((isZero_heart_iff ℓ A).mpr h))
    obtain ⟨z, _⟩ := (closedSupport_subset_iff ℓ i.left j hc A.obj).mpr h0' (subset_closure hx)
    exact ⟨z⟩
  obtain ⟨e, he, hd⟩ := dimBoundary p d
  obtain ⟨M, hM, ⟨t⟩, _⟩ := (lisseHeart F hF ℓ hne X a d).2 K hK
  constructor
  · intro f
    apply ObjectProperty.hom_ext
    change f.hom = 0
    rw [← cancel_mono t.hom, zero_comp]
    exact boundaryToLisse ℓ p e d he hd M hM A h0' _
  · intro f
    apply ObjectProperty.hom_ext
    change f.hom = 0
    rw [← cancel_epi t.inv, comp_zero]
    exact lisseToBoundary ℓ p e d he hd (shiftedLisse ℓ d M hM)
      (inferInstanceAs (((DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M).IsLE (-(d : ℤ))))
      A h0' _

end Langlands.Geometry.Perverse
