import Langlands.Stabilization.Ordinary.HeightTransfer
import Langlands.Stabilization.Ordinary.RealizedTarget

/-! # Ordinary transfer on the realized geometric Hecke spaces -/

noncomputable section

open CategoryTheory
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.RealizedTests
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.HeightRows

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  (T : TransferSetup R ζ) {V : Finset (Place F)} (harch : ∀ w, Sum.inl w ∈ V)

/-- The source evaluation on the product of blocks equals restriction to the height domain. -/
theorem geometric_source :
    (LocalLabels.source T).geometric harch Z = sourceRealize T V harch := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  funext x
  simp only [LinearMap.compMultilinearMap_apply, LocalLabels.geometric_tprod, sourceRealize_tprod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rcases b with ⟨_ | p, hp⟩ <;> rfl

/-- Hecke realization data at the specified compact subgroups. -/
structure HeckeModel {G : GlobalKGroup F} (Y : GlobalCentralTorus G) (χ : Y.Character)
    (L : TransferLevels G) (V : Finset (Place F)) (harch : ∀ w, Sum.inl w ∈ V) where
  center : ∀ j z, Y.embedAt V j z ∈ Y.domain V j
  K : GeometricTests.ArchCompact Y V
  compatible : LocalLabels.ArchCompatible harch L K
  smooth : SmoothStatement F G Y χ L V
  compact : CompactSupportStatement F G Y χ L V

namespace HeckeModel

variable {T harch}
  (X : HeckeModel Z ζ T.sourceLevels V harch)
  (Y : HeckeModel T.central.torus T.targetCharacter T.targetLevels V harch)

abbrev tests {G : GlobalKGroup F} {W : GlobalCentralTorus G} {χ : W.Character}
    {L : TransferLevels G} (M : HeckeModel W χ L V harch) :=
  GeometricTests.hecke χ V harch M.center M.K

def source (T : TransferSetup R ζ) (X : HeckeModel Z ζ T.sourceLevels V harch) :
    T.source.At V →ₗ[ℂ] X.tests.space :=
  toHecke X.smooth X.compact harch X.center X.K X.compatible

def target (T : TransferSetup R ζ)
    (Y : HeckeModel T.central.torus T.targetCharacter T.targetLevels V harch) :
    T.target.At V →ₗ[ℂ] Y.tests.space :=
  TargetLevels.toHecke T harch Y.smooth Y.compact Y.center Y.K Y.compatible

theorem source_apply (f : T.source.At V) :
    (source T X f).val = sourceRealize T V harch f :=
  LinearMap.congr_fun (geometric_source T harch) f

theorem target_apply (g : T.target.At V) :
    (target T Y g).val = targetRealize T V harch g :=
  TargetLevels.toHecke_apply T harch Y.smooth Y.compact Y.center Y.K Y.compatible g

theorem source_surjective (hl : LiftStatement F S.G Z ζ T.sourceLevels V) :
    Function.Surjective (source T X) :=
  toHecke_surjective X.smooth X.compact hl harch X.center X.K X.compatible

theorem mem_range_target
    (hl : LiftStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels V)
    (φ : Y.tests.space) : φ ∈ LinearMap.range (target T Y) ↔ OnTarget T V φ.val :=
  TargetLevels.mem_range_toHecke_iff T harch Y.smooth Y.compact Y.center Y.K Y.compatible hl φ

theorem target_surjective [Subsingleton T.aux.H.Index]
    (hl : LiftStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels V) :
    Function.Surjective (target T Y) :=
  TargetLevels.toHecke_surjective T harch Y.smooth Y.compact Y.center Y.K Y.compatible hl

/-- Compatibility for every stable evaluation of the realized Hecke tests. -/
theorem compatible_evaluation (D : TransferData T) (hS : SourceRowStatement)
    (hT : TargetRowStatement) (hD : StableDetectionStatement)
    {B : DistributionBasis T.targetCharacter V Y.tests} (N : B.RegularNormalization)
    (hell : d.datum.IsElliptic) (hc : ImageCompatible T) (hd : ∀ v : V, TorusDensity T v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (D.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (D.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (D.stable.atPlace v.val).measures)
    (hN : StableNormalization T V D.stable N)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (e : Y.tests.space →ₗ[ℂ] E)
    (he : B.stablyNull ≤ LinearMap.ker e) :
    Compatible (relevant D V) (source T X) (e.comp (target T Y)) :=
  compatible_of_le D V harch hS hT hD N hell hc hd hσs hσt htorus hN
    (source T X) (source_apply X) (target T Y) (target_apply Y) e he

/-- Construct the realized transfer using the Hecke realizations on both sides. -/
def transfer {c : ProperClass S V} (rep : S.RealizedRepresentative c.val.toEell)
    (setup : TransferSetup rep.realization ζ)
    (qs : IsQuasiSplit (setup.aux.H.component setup.aux.index).G)
    (data : TransferData setup) (good : data.exceptional ⊆ V)
    (X : HeckeModel Z ζ setup.sourceLevels V harch)
    (Y : HeckeModel setup.central.torus setup.targetCharacter setup.targetLevels V harch)
    (Db : DistributionBasis ζ V X.tests)
    (basis : DistributionBasis setup.targetCharacter V Y.tests) (image : ↥basis.Δ → Option Db.ΔE)
    (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hD : StableDetectionStatement) (N : basis.RegularNormalization) (hc : ImageCompatible setup)
    (hd : ∀ v : V, TorusDensity setup v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (data.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (data.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (data.stable.atPlace v.val).measures)
    (hN : StableNormalization setup V data.stable N) : RealizedTransfer Db c :=
  heightTransfer rep setup qs data good Y.tests basis image harch hS hT hD N hc hd hσs hσt htorus
    hN (source setup X) (source_apply X) (target setup Y) (target_apply Y)

end HeckeModel

end Langlands.Stabilization.Ordinary.HeightRows
