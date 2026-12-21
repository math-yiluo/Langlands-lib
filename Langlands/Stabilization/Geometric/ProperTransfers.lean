import Langlands.Stabilization.Geometric.AdmissibleTests
import Langlands.Endoscopy.Data.LocalizationOut
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # Proper elliptic transfer inputs for the geometric recursion -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.Endoscopy.Data Langlands.Endoscopy.Generic

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

/-- Dimension of the Lie algebra of the derived subgroup of a component. -/
def Component.derivedDimension (C : Component F) : ℕ :=
  letI := C.reductive.isAffineHom
  letI := C.derived.1.isAffineHom
  Langlands.GroupScheme.Lie.dimension C.der

/-- The induction order on groups used for the proper terms. The auxiliary
quasi-split form may have equal derived dimension for a non-quasi-split source. -/
def GlobalKGroup.Smaller (H G : GlobalKGroup F) : Prop :=
  ∀ (i : H.Index) (j : G.Index),
    (H.component i).derivedDimension < (G.component j).derivedDimension ∨
    ((H.component i).derivedDimension = (G.component j).derivedDimension ∧
      H.toMultipleGroup.IsQuasiSplit ∧ ¬ G.toMultipleGroup.IsQuasiSplit)

/-- Global ordinary dual data with fixed localization maps for a finite
list of inequivalent elliptic representatives. -/
structure EllipticRepresentatives (F : Type u) [Field F] [NumberField F] where
  W : Type v
  [group : Group W]
  [topology : TopologicalSpace W]
  localW : Place F → Type w
  [localGroup : ∀ v, Group (localW v)]
  [localTopology : ∀ v, TopologicalSpace (localW v)]
  localization : ∀ v, localW v →ₜ* W
  L : MatrixLGroup W
  Index : Type r
  finite : Finite Index
  datum : Index → GlobalStandardEndoscopicDatum L localization
  elliptic : ∀ e, (datum e).datum.IsElliptic
  distinct : ∀ e e', (datum e).Equivalent (datum e') → e = e'

/-- Auxiliary central extension and transfer data for one proper term.
The image is absent for an irrelevant pair. -/
structure AuxiliaryTransfer (D : DistributionBasis ζ V T) where
  base : GlobalKGroup F
  quasiSplitBase : base.toMultipleGroup.IsQuasiSplit
  H : GlobalKGroup F
  quasiSplit : H.toMultipleGroup.IsQuasiSplit
  extension : GlobalCentralExtension H base
  smaller : H.Smaller G
  innerAtEquality : ∀ i j, (H.component i).derivedDimension = (G.component j).derivedDimension →
    ∃ (t : GlobalQuasiSplitTwist G) (k : base.Index), Nonempty (t.star.G ≅ (base.component k).G)
  center : GlobalCentralTorus H
  character : center.Character
  tests : GeometricTests character V
  basis : DistributionBasis character V tests
  weight : ℚ
  image : ↥basis.Δ → Option D.ΔE
  Match : T.space → tests.space → Prop

namespace AuxiliaryTransfer

variable {D : DistributionBasis ζ V T} (E : AuxiliaryTransfer D)

/-- Existence of matching representatives, including the admissible subspace. -/
def HasTransfer : Prop :=
  (∀ f, ∃ f', E.Match f f') ∧
  ∀ f ∈ T.adm, ∃ f' ∈ E.tests.adm, E.Match f f'

/-- Transfer of the stable linear forms, including zero for irrelevant pairs. -/
def MatchesBasis : Prop :=
  ∀ f f', E.Match f f' → ∀ d : ↥E.basis.Δ,
    E.basis.endoscopic d.val f' =
      match E.image d with
      | none => 0
      | some δ => D.endoscopic δ f

end AuxiliaryTransfer

/-- A simultaneous choice of auxiliaries for the proper representatives
of the source at the indicated set of places. -/
structure ProperTransfers (D : DistributionBasis ζ V T) where
  reps : EllipticRepresentatives.{u,v,w,r} F
  aux : reps.Index → AuxiliaryTransfer D

namespace ProperTransfers

variable {D : DistributionBasis ζ V T} (P : ProperTransfers D)

/-- Each pair consists of a proper representative and a stable auxiliary index. -/
abbrev Pair := Σ e, ↥(P.aux e).basis.Δ

/-- All pairs with image in a fixed semisimple part, retaining the target index. -/
abbrev Fibre (p : ζ.Part V) :=
  {x : P.Pair × D.delta p // (P.aux x.1.1).image x.1.2 = some ⟨p, x.2⟩}

/-- The transfer hypotheses on the entire family. -/
def Matches : Prop := ∀ e, (P.aux e).HasTransfer ∧ (P.aux e).MatchesBasis

end ProperTransfers

end Langlands.Stabilization.Geometric
