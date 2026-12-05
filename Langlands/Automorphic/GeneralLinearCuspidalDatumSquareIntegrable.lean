import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Automorphic.CuspidalJointAdmissibility
import Langlands.Global.AdelicBlockScalarModulus
import Langlands.Global.AdelicSquareIntegrablePresentationTransport
import Langlands.Global.GeneralLinearStandardFamilyCompact

/-! # Sections of a cuspidal datum of `GL_n` are square-integrable induced forms

A section of a cuspidal datum of `GL_n` (`IsCuspidalDatumSection`) whose cuspidal realizations
are trivial on the positive split centre is, on the points of the group scheme `GL_n`, a
square-integrable induced form (Lapid's space `A²_P`) for the block parabolic of the datum. The
same holds for the standard parabolic of the block shape in the standard parabolic family
`GeneralLinearStandardFamily.family F n`. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  AdelicBlockEisensteinGeometry Langlands.Automorphic.GroupSchemeFunctions
open Langlands.GeneralLinear (BlockShape)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "𝕜" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin n) 𝕜
local notation "wt" => blockShapeWeight B
local notation "P" => blockParabolicScheme (Fin n) 𝕜 wt
local notation "M" => blockLeviScheme (Fin n) 𝕜 wt
local notation "p" => blockParabolicHom (Fin n) 𝕜 wt
local notation "l" => blockLeviInclusion F B
local notation "iU" => blockUnipotentInclusion F B
local notation "K" => standardCompactPoints F n
local notation "I" => blockIndex F n B

private local instance datumSquareGLAffine : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) _
private local instance datumSquareGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance
private local instance datumSquareParabolicAffine : IsAffine (P).X.left := blockParabolic_isAffine F B
private local instance datumSquareParabolicFiniteType : LocallyOfFiniteType (P).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 wt)
private local instance datumSquareLeviAffine : IsAffine (M).X.left :=
  have := (blockLevi_isConnectedReductive F B).isAffineHom
  isAffine_of_isAffineHom (M).X.hom
private local instance datumSquareLeviFiniteType : LocallyOfFiniteType (M).X.hom :=
  have := (blockLevi_isConnectedReductive F B).smooth
  inferInstance

/-- **Change of presentation.** A square-integrable induced form for the block parabolic of a
block shape is a square-integrable induced form for the standard parabolic of the same block
shape in the standard parabolic family of `GL_n`. -/
theorem isSquareIntegrableInducedForm_blockIndex {N e : ℕ} (rho : MatrixRepresentation GLG (Fin N))
    (hsmooth : SmoothOfRelativeDimension e (GLG).X.hom)
    (hcalc : AdelicDifferentialCommutator F GLG hsmooth) (φ : AdelicGroupPoints F GLG → ℂ)
    (hφ : IsSquareIntegrableInducedForm K (isIwasawaCompact_blockParabolic F B).isCompact rho
      hsmooth hcalc p iU l φ) :
    IsSquareIntegrableInducedForm K (isIwasawaCompact_blockParabolic F B).isCompact rho
      hsmooth hcalc ((family F n).p I) ((family F n).iU I) ((family F n).l I) φ := by
  let fam := family F n
  have hPI := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hP := isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 wt
  have hPrange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p := by
    rw [range_p_blockIndex, (isRepresentedBy_blockParabolic (n := Fin n) (R := 𝕜) (e := wt)).2,
      blockParabolic_blockShapeWeight]
  let eP : fam.P I ≅ P := hPI.sourceIsoOfRangeEq hP hPrange
  have heP : eP.hom ≫ p = fam.p I := hPI.sourceIsoOfRangeEq_hom_comp hP hPrange
  have hM : IsClosedSubgroup (l ≫ p) := by
    rw [blockLeviInclusion_comp]
    exact isClosedSubgroup_blockLeviHom (Fin n) 𝕜 wt
  have hMI := (fam.isCompatible I).levi.isClosedSubgroup.comp hPI
  have hMrange : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p) := by
    rw [range_l_comp_p_blockIndex, blockLeviInclusion_comp,
      (isRepresentedBy_blockLevi (n := Fin n) (R := 𝕜) (e := wt)).2, blockLevi_blockShapeWeight]
  let eM : fam.M I ≅ M := hMI.sourceIsoOfRangeEq hM hMrange
  have heM : eM.hom ≫ l ≫ p = fam.l I ≫ fam.p I := hMI.sourceIsoOfRangeEq_hom_comp hM hMrange
  have hmono : Mono (p).hom.hom := (isRepresentedBy_blockParabolic (n := Fin n) (R := 𝕜) (e := wt)).1
  let : Mono p := (Grp.forget _).mono_of_mono_map (f := p) hmono
  have hLevi : fam.l I ≫ eP.hom = eM.hom ≫ l := by
    apply (cancel_mono p).mp
    rw [Category.assoc, heP, Category.assoc, heM]
  have hUrange : SubgroupFunctor.range (fam.iU I ≫ fam.p I) = SubgroupFunctor.range (iU ≫ p) := by
    rw [range_iU_comp_p_blockIndex, blockUnipotentInclusion_comp,
      (isRepresentedBy_blockUnipotent (n := Fin n) (R := 𝕜) (e := wt)).2,
      blockUnipotent_blockShapeWeight]
  exact squareIntegrablePresentationTransport p (fam.p I) iU (fam.iU I) l (fam.l I) eP eM
    heP.symm hLevi hUrange K _ rho hsmooth hcalc φ hφ

end Langlands.Global.GeneralLinearStandardFamily

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Automorphic Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open AdelicGroupPoints AdelicBlockEisensteinGeometry AdelicBlockScalarSections AdelicBlockParabolic
  GeneralLinearGroupPoints Langlands.Automorphic.GroupSchemeFunctions PrimitiveAdelicHeight

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n)

local notation "B" => cuspidalDatumShape d hd
local notation "𝕜" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin n) 𝕜
local notation "wt" => blockShapeWeight B
local notation "p" => blockParabolicHom (Fin n) 𝕜 wt
local notation "l" => blockLeviInclusion F B
local notation "iU" => blockUnipotentInclusion F B
local notation "K" => standardCompactPoints F n
local notation "fam" => GeneralLinearStandardFamily.family F n
local notation "I" => GeneralLinearStandardFamily.blockIndex F n B

private local instance datumSectionGLAffine : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) _
private local instance datumSectionGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance
private local instance datumSectionParabolicAffine :
    IsAffine (blockParabolicScheme (Fin n) 𝕜 wt).X.left := blockParabolic_isAffine F B
private local instance datumSectionParabolicFiniteType :
    LocallyOfFiniteType (blockParabolicScheme (Fin n) 𝕜 wt).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 wt)
private local instance datumSectionLeviAffine : IsAffine (blockLeviScheme (Fin n) 𝕜 wt).X.left :=
  have := (blockLevi_isConnectedReductive F B).isAffineHom
  isAffine_of_isAffineHom (blockLeviScheme (Fin n) 𝕜 wt).X.hom
private local instance datumSectionLeviFiniteType :
    LocallyOfFiniteType (blockLeviScheme (Fin n) 𝕜 wt).X.hom :=
  have := (blockLevi_isConnectedReductive F B).smooth
  inferInstance

/-- The block realizations of a cuspidal datum, indexed by the blocks of its shape. -/
def datumRealizations (S : ∀ j, CuspidalOperatorRealization F (d j)) :
    ∀ i : Fin (B).length, OperatorRealization F ((B).size i) :=
  fun j => (S j).realization

variable {d hd} {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F n → ℂ}

/-- A section of a cuspidal datum lies in the realized scalar sections of its block
realizations. -/
theorem IsCuspidalDatumSection.mem_realizedSections (hφ : IsCuspidalDatumSection d hd S φ) :
    φ ∈ RealizedSections F B (datumRealizations d hd S) :=
  ⟨fun u g => hφ.2.2.2.1 ⟨u.val.val, Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩ g,
    fun k => hφ.2.2.2.2 k⟩

/-- The finite-smooth realized section of a section of a cuspidal datum. -/
def IsCuspidalDatumSection.finiteSmoothSection (hφ : IsCuspidalDatumSection d hd S φ) :
    FiniteSmoothRealizedSections F B (datumRealizations d hd S) :=
  ⟨⟨φ, hφ.mem_realizedSections⟩, by
    obtain ⟨-, ⟨J, hJ⟩, -⟩ := hφ
    refine ⟨J, fun j => ?_⟩
    apply Subtype.ext
    funext g
    exact hJ ⟨j.val, j.property⟩ g⟩

local instance datumRealizedAddGroup :
    AddCommGroup (FiniteSmoothRealizedSections F B (datumRealizations d hd S)) :=
  Submodule.addCommGroup _

/-- The finite-smooth realized section of a section of a cuspidal datum is a finite vector for
right translation by the archimedean standard compact subgroup. -/
theorem IsCuspidalDatumSection.finiteSmoothSection_isFiniteVector
    (hφ : IsCuspidalDatumSection d hd S φ) :
    FiniteVectors.IsFiniteVector (finiteSmoothCompactAction F B (datumRealizations d hd S))
      hφ.finiteSmoothSection := by
  have hfin := hφ.2.2.1
  let incl : FiniteSmoothRealizedSections F B (datumRealizations d hd S) →ₗ[ℂ]
      (AdelicGL F n → ℂ) :=
    (RealizedSections F B (datumRealizations d hd S)).subtype.comp
      (FiniteSmoothRealizedSections F B (datumRealizations d hd S)).subtype
  have hincl : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  have hle : (FiniteVectors.orbitSpan (finiteSmoothCompactAction F B (datumRealizations d hd S))
      hφ.finiteSmoothSection).map incl ≤
      Submodule.span ℂ (Set.range (fun k : standardCompact F n => fun g => φ (g * k.val))) := by
    rw [FiniteVectors.orbitSpan, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨AdelicGL.ofInfinite F n k.val,
      (mem_standardCompact_iff F n _).mpr ⟨?_, ?_⟩⟩, rfl⟩
    · rw [AdelicGL.infinite_ofInfinite]
      exact k.property
    · rw [AdelicGL.finite_ofInfinite]
      exact one_mem _
  have : FiniteDimensional ℂ ((FiniteVectors.orbitSpan
      (finiteSmoothCompactAction F B (datumRealizations d hd S))
      hφ.finiteSmoothSection).map incl) := Submodule.finiteDimensional_of_le hle
  exact Module.Finite.equiv (Submodule.equivMapOfInjective incl hincl _).symm

/-- A section of a cuspidal datum as a smooth compact-finite block section. -/
def IsCuspidalDatumSection.smoothSection (hφ : IsCuspidalDatumSection d hd S φ) :
    smoothCompactFiniteSections F B (datumRealizations d hd S) :=
  ⟨hφ.finiteSmoothSection,
    (mem_smoothCompactFiniteSections F B (datumRealizations d hd S) _).mpr
      ⟨hφ.finiteSmoothSection_isFiniteVector, fun b => hφ.1 b⟩⟩

/-- The scheme section of `hφ.smoothSection` is `φ` read through `adelicHomeomorph F n`. -/
theorem IsCuspidalDatumSection.smoothSectionOnScheme_smoothSection
    (hφ : IsCuspidalDatumSection d hd S φ) :
    smoothSectionOnScheme F B (datumRealizations d hd S) hφ.smoothSection =
      φ ∘ adelicHomeomorph F n :=
  rfl

/-- **Square integrability in the block presentation.** If every realization of the datum is
trivial on the positive split centre, a section of the datum, read on the points of the group
scheme `GL_n`, is a square-integrable induced form for the block parabolic of the datum. -/
theorem IsCuspidalDatumSection.isSquareIntegrableInducedForm (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) {e : ℕ}
    (hsmooth : SmoothOfRelativeDimension e (GLG).X.hom)
    (hcalc : AdelicDifferentialCommutator F GLG hsmooth) :
    IsSquareIntegrableInducedForm K (isIwasawaCompact_blockParabolic F B).isCompact
      (MatrixRepresentation.standard (Fin n) 𝕜) hsmooth hcalc p iU l (φ ∘ adelicHomeomorph F n) := by
  rw [← hφ.smoothSectionOnScheme_smoothSection]
  exact AdelicBlockScalarModulus.isSquareIntegrableInducedForm hn (datumRealizations d hd S)
    (fun j => (S j).cuspidal) (fun j => (S j).isJointlyAdmissible)
    (fun j z v x => hS j _ (CuspidalPairPoles.isPositiveArchimedeanScalar_positiveRealIdeles z)
      v x) hsmooth hcalc hφ.smoothSection

/-- **Square integrability in the standard family.** Under the same hypotheses, a section of the
datum is a square-integrable induced form for the standard parabolic of the block shape of the
datum in `GeneralLinearStandardFamily.family F n`. -/
theorem IsCuspidalDatumSection.isSquareIntegrableInducedForm_family (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) {e : ℕ}
    (hsmooth : SmoothOfRelativeDimension e (GLG).X.hom)
    (hcalc : AdelicDifferentialCommutator F GLG hsmooth) :
    IsSquareIntegrableInducedForm K (GeneralLinearStandardFamily.isIwasawaCompact_p F n I).isCompact
      (MatrixRepresentation.standard (Fin n) 𝕜) hsmooth hcalc ((fam).p I) ((fam).iU I) ((fam).l I)
      (φ ∘ adelicHomeomorph F n) :=
  GeneralLinearStandardFamily.isSquareIntegrableInducedForm_blockIndex B _ hsmooth hcalc _
    (hφ.isSquareIntegrableInducedForm hn hS hsmooth hcalc)

end Langlands.Automorphic.DiscreteHeckeIsolation
