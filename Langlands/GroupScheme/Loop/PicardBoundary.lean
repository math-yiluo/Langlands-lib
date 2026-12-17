import Langlands.GroupScheme.Loop.ValuationLattice
import Langlands.GroupScheme.Loop.PicardExtension
import Langlands.GroupScheme.Loop.IntegralityProof
import Langlands.GroupScheme.Loop.LocalRepresentative

/-! # The boundary map for two integral models of the same group -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {K : Type u} [Field K]
  {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  (f : J ⟶ H)
  (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
  (A : CommAlgCat.{u} K)

local notation "κ" => CommRingCat.of K

/-- The map on integral points, before passage to the punctured disc. -/
def positiveMap : (positive (k := κ) J).obj A →* (positive (k := κ) H).obj A :=
  J.affinePointsTarget f ((disc κ).obj A)

/-- Transport of loops under the isomorphism over the generic point. -/
def genericLoopEquiv (hf : IsIso
    ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f)) :
    (loop (k := κ) J).obj A ≃* (loop (k := κ) H).obj A :=
  MulEquiv.ofBijective (J.affinePointsTarget f ((punctured κ).obj A)) (bijective_loops f hf A)

theorem genericLoopEquiv_integral (x : (positive (k := κ) J).obj A) :
    genericLoopEquiv f A hf ((inclusion (k := κ) J).app A x) =
      (inclusion (k := κ) H).app A (positiveMap f A x) :=
  DFunLike.congr_fun (J.affinePointsTarget_naturality f ((restrict κ).app A)).symm x

variable [IsCommMonObj J.X] [IsAffineHom J.X.hom] [Smooth J.X.hom]

/-- The class of a loop with values in the Picard functor. -/
abbrev picardClass (J : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsCommMonObj J.X] [IsAffineHom J.X.hom] [Smooth J.X.hom] :
    (loop (k := κ) J).obj A →* (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).obj A :=
  loopClassHom (picardLaw (k := κ) J) A

theorem picardClass_ker :
    (picardClass A J).ker = integral (k := κ) J A :=
  loopClassHom_ker (picardLaw (k := κ) J) A

/-- Restrict an integral point of the second model, transport its loop
back to the first model and take its framed class. -/
def picardBoundary :
    (positive (k := κ) H).obj A →* (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).obj A :=
  (picardClass A J).comp
    ((genericLoopEquiv f A hf).symm.toMonoidHom.comp ((inclusion (k := κ) H).app A).hom)

variable [IsAffineHom H.X.hom]

include hf in
omit [IsCommMonObj J.X] [Smooth J.X.hom] [IsAffineHom H.X.hom] in
theorem positiveMap_injective : Function.Injective (positiveMap f A) := by
  intro x y h
  apply (integrality (k := κ) J A).1
  apply (genericLoopEquiv f A hf).injective
  rw [genericLoopEquiv_integral, genericLoopEquiv_integral, h]

theorem picardBoundary_ker : (picardBoundary f hf A).ker = (positiveMap f A).range := by
  ext y
  let e := genericLoopEquiv f A hf
  let i := (inclusion (k := κ) H).app A
  let j := (inclusion (k := κ) J).app A
  change e.symm (i y) ∈ (picardClass A J).ker ↔ _
  rw [picardClass_ker]
  constructor
  · rintro ⟨x, hx⟩
    change j x = e.symm (i y) at hx
    exact ⟨x, (integrality (k := κ) H A).1
      ((genericLoopEquiv_integral f hf A x).symm.trans (e.eq_symm_apply.mp hx))⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, e.eq_symm_apply.mpr (genericLoopEquiv_integral f hf A x)⟩

variable [IsCommMonObj H.X] [Smooth H.X.hom]

/-- The homomorphism of local Picard groups induced by the integral morphism. -/
abbrev picardMap :=
  ((picardExtension (k := κ) twistedTorsorStatement f).app A).hom

theorem picardMap_loopClass (g : (loop (k := κ) J).obj A) :
    picardMap f A (picardClass A J g) =
      picardClass A H (genericLoopEquiv f A hf g) :=
  isLoopMap_mapGroupOfTwists f A g

theorem picardBoundary_mem (y : (positive (k := κ) H).obj A) :
    picardBoundary f hf A y ∈ (picardMap f A).ker := by
  let e := genericLoopEquiv f A hf
  let i := (inclusion (k := κ) H).app A
  change picardMap f A (picardClass A J (e.symm (i y))) = 1
  rw [picardMap_loopClass f hf, show genericLoopEquiv f A hf (e.symm (i y)) = i y from
    e.apply_symm_apply _]
  change i y ∈ (picardClass A H).ker
  rw [picardClass_ker]
  exact ⟨y, rfl⟩

theorem picardBoundary_of_loop (g : (loop (k := κ) J).obj A)
    (hx : picardClass A J g ∈ (picardMap f A).ker) :
    picardClass A J g ∈ (picardBoundary f hf A).range := by
  let e := genericLoopEquiv f A hf
  let i := (inclusion (k := κ) H).app A
  rw [MonoidHom.mem_ker, picardMap_loopClass f hf] at hx
  change e g ∈ (picardClass A H).ker at hx
  rw [picardClass_ker] at hx
  obtain ⟨y, hy⟩ := hx
  change i y = e g at hy
  refine ⟨y, ?_⟩
  change picardClass A J (e.symm (i y)) = picardClass A J g
  rw [hy, e.symm_apply_apply]

theorem picardBoundary_range (hc : Function.Surjective (ofCoset (k := κ) J A)) :
    (picardBoundary f hf A).range = (picardMap f A).ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact picardBoundary_mem f hf A y
  · intro hx
    have hs : Function.Surjective (picardClass A J) :=
      loopClassHom_surjective (picardLaw (k := κ) J) A hc
    obtain ⟨g, rfl⟩ := hs x
    exact picardBoundary_of_loop f hf A g hx

omit [IsCommMonObj H.X] [Smooth H.X.hom] in
include hf in
theorem positiveMap_normal : (positiveMap f A).range.Normal := by
  rw [← picardBoundary_ker f hf A]
  infer_instance

/-- Integral points of the second model modulo those of the first, on
tests where the first model admits loop representatives. -/
def picardBoundaryEquiv (hc : Function.Surjective (ofCoset (k := κ) J A)) :
    letI := positiveMap_normal f hf A
    (positive (k := κ) H).obj A ⧸ (positiveMap f A).range ≃* (picardMap f A).ker := by
  letI := positiveMap_normal f hf A
  exact (QuotientGroup.quotientMulEquivOfEq (picardBoundary_ker f hf A).symm).trans
    ((QuotientGroup.quotientKerEquivRange (picardBoundary f hf A)).trans
      (MulEquiv.subgroupCongr (picardBoundary_range f hf A hc)))

theorem picardBoundaryEquiv_mk (hc : Function.Surjective (ofCoset (k := κ) J A))
    (y : (positive (k := κ) H).obj A) :
    (picardBoundaryEquiv f hf A hc (QuotientGroup.mk y)).val = picardBoundary f hf A y := rfl

omit [IsCommMonObj H.X] [Smooth H.X.hom] [IsAffineHom H.X.hom] in
theorem picardBoundary_natural {B : CommAlgCat.{u} K} (i : A ⟶ B)
    (y : (positive (k := κ) H).obj A) :
    (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).map i (picardBoundary f hf A y) =
      picardBoundary f hf B ((positive (k := κ) H).map i y) := by
  let x := (genericLoopEquiv f A hf).symm ((inclusion (k := κ) H).app A y)
  refine (ofCoset_natural (k := κ) J i (QuotientGroup.mk x)).trans ?_
  change picardClass B J ((loop (k := κ) J).map i x) =
    picardClass B J ((genericLoopEquiv f B hf).symm
      ((inclusion (k := κ) H).app B ((positive (k := κ) H).map i y)))
  apply congrArg (picardClass B J)
  apply (genericLoopEquiv f B hf).eq_symm_apply.mpr
  have h : genericLoopEquiv f B hf ((loop (k := κ) J).map i x) =
      (loop (k := κ) H).map i (genericLoopEquiv f A hf x) :=
    DFunLike.congr_fun (J.affinePointsTarget_naturality f ((punctured κ).map i)).symm x
  rw [h, show genericLoopEquiv f A hf x = (inclusion (k := κ) H).app A y from
    MulEquiv.apply_symm_apply _ _]
  exact (ConcreteCategory.congr_hom ((inclusion (k := κ) H).naturality i) y).symm

include hf in
theorem picardMap_surjective (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] :
    Function.Surjective (picardMap f (CommAlgCat.of K L)) :=
  (isLoopMap_mapGroupOfTwists f).surjective hf fieldCosetComparison L

include hf in
theorem picardMap_locally_surjective (hl : LocalRepresentativeStatement.{u})
    (x : (Picard.functorOfTwists (k := κ) twistedTorsorStatement H).obj A) :
    ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
      (Picard.functorOfTwists (k := κ) twistedTorsorStatement H).map i x ∈
        Set.range (picardMap f B) := by
  obtain ⟨B, i, hi, g, hg⟩ := hl (k := κ) H (A := A) x
  refine ⟨B, i, hi, picardClass B J ((genericLoopEquiv f B hf).symm g), ?_⟩
  rw [picardMap_loopClass f hf, MulEquiv.apply_symm_apply]
  exact hg.symm

theorem picardBoundary_locally_exact (hl : LocalRepresentativeStatement.{u})
    (x : (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).obj A)
    (hx : x ∈ (picardMap f A).ker) :
    ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
      (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).map i x ∈
        (picardBoundary f hf B).range := by
  obtain ⟨B, i, hi, g, hg⟩ := hl (k := κ) J (A := A) x
  change (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).map i x =
    picardClass B J g at hg
  refine ⟨B, i, hi, hg.symm ▸ picardBoundary_of_loop f hf B g ?_⟩
  rw [← hg, MonoidHom.mem_ker]
  have hn := ConcreteCategory.congr_hom
    ((picardExtension (k := κ) twistedTorsorStatement f).naturality i) x
  refine hn.trans ?_
  change (Picard.functorOfTwists (k := κ) twistedTorsorStatement H).map i (picardMap f A x) = 1
  rw [MonoidHom.mem_ker.mp hx, map_one]

end Langlands.GroupScheme.Loop
