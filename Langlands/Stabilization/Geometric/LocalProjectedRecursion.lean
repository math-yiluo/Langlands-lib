import Langlands.Stabilization.Geometric.LocalCompactTranslation
import Langlands.Stabilization.Geometric.LocalProjectedSupport

/-! # Projecting the compact recursions to tests with central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre.Inclusion

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u v w r k x t n

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {G : SourceCentre X} {C : SourceCentre M} {L : SourceLevi X M}
  (e : Inclusion G C L) (H : SourceHeight M)

/-- Central shift on the common regular domain. -/
def regularShift (z : C.Z) (p : L.L.regular) : L.L.regular :=
  ⟨C.shift z p.val, e.shift_mem z p.val p.property⟩

/-- A compact-input family with its formula on the height slice of a test
with central character. The support field is for a single compact input. -/
structure CompactRow (A : Submodule ℂ G.compactTests) (c : A → L.L.regular → ℂ) where
  row : L.L.regular → Dist X.tests
  translates : e.Translates row
  fixed : SupportedOnCompact C.Z (locus H L) fun p x => row p x
  computes : ∀ f p, c f p = row p (G.inputAt L p.val f.val)

namespace CompactRow

variable {e H} {A : Submodule ℂ G.compactTests} {c : A → L.L.regular → ℂ}

theorem bounded (b : e.CompactRow H A c) (hZ : Function.Surjective e.lift) :
    SupportedOnCompact C.Z (locus H L) fun p f => c f p :=
  e.restricted_support H hZ b.translates b.fixed A c b.computes

variable {Λ : Type w} [PartialOrder Λ] [Fintype Λ] {B D : Λ → Tests.{u,v}}
  {W : Type k} [Group W] [TopologicalSpace W]
  {cI : L.L.regular → CompactSystem.Row B ℂ}
  (b : CompactRows C.Z (locus H L) B cI)
  (τ : ∀ z, b.Translation (e.regularShift z))
  (j : Λ) (q : X.tests.Q →ₗ[ℂ] (B j).Q)
  (hq : ∀ z x, (τ z).pull j (q x) = q (CentralTranslation.invariantMap (G.measures (e.lift z)) x))

/-- Ordinary compact modification from the triangular recursion. -/
def ordinary (he : ∀ f p, c f p = cI p j (q (G.inputAt L p.val f.val))) :
    e.CompactRow H A c where
  row p := (cI p j).comp q
  translates := by
    intro z p x
    exact ((τ z).ordinary p j (q x)).trans (congrArg (cI p j) (hq z x))
  fixed := b.ordinary j q fun _ _ => rfl
  computes := he

/-- Principal stable modification. Descent is only required at lower terms. -/
def principal (S : StableSystem.{u,v,w,r,k} B D W) (lower : ∀ z, (τ z).Lower S)
    (he : ∀ f p, c f p = S.stableIntegral (cI p) j (q (G.inputAt L p.val f.val))) :
    e.CompactRow H A c where
  row p := (S.stableIntegral (cI p) j).comp q
  translates := by
    intro z p x
    exact ((τ z).principal S (lower z) p j (q x)).trans
      (congrArg (S.stableIntegral (cI p) j) (hq z x))
  fixed := b.principal S j q fun _ _ => rfl
  computes := he

/-- Sum over Levi transfers. Support uses one presentation per point,
and the translated presentation may depend on the shift. -/
def endoscopic {κ : Type x} [Fintype κ]
    (R : κ → WeightedTransfer M.tests W) (U : ∀ j, Submodule ℂ (Dist (R j).target))
    (I : ∀ j, Dist (R j).target →ₗ[ℂ] Dist X.tests)
    (E : Dist M.tests →ₗ[ℂ] Dist X.tests) (hg : Computes R U I E)
    (d : L.L.regular → ∀ j, U j) (hd : ∀ p, leviTransferSum R U (d p) = M.tests.eval p.val)
    {Y : κ → Type t} [∀ j, TopologicalSpace (Y j)]
    (Z : κ → Type n) [∀ j, Group (Z j)] [∀ j, MulAction (Z j) (Y j)]
    (s : ∀ j, L.L.regular → Set (Y j))
    (matching : ∀ j, ∀ K : Set (Y j), IsCompact K → ∃ V : Set (rationalPoints M.G),
      IsCompact V ∧ ∀ p, ¬Disjoint (s j p) (saturation (Z j) K) →
        ¬Disjoint (locus H L p) (saturation C.Z V))
    (hi : ∀ j, SupportedOnCompact (Z j) (s j) fun p x => I j (d p j) x)
    (shift : ∀ z p, ∃ d' : ∀ j, U j,
      leviTransferSum R U d' = M.tests.eval (e.regularShift z p).val ∧
      ∀ j x, I j (d' j) x =
        I j (d p j) (CentralTranslation.invariantMap (G.measures (e.lift z)) x))
    (he : ∀ f p, c f p = E (M.tests.eval p.val) (G.inputAt L p.val f.val)) :
    e.CompactRow H A c where
  row p := E (M.tests.eval p.val)
  translates := by
    intro z p x
    obtain ⟨d',hd',ht⟩ := shift z p
    exact endoscopic_translate R U I E hg (d p) d' (hd p) hd'
      (CentralTranslation.invariantMap (G.measures (e.lift z))) ht x
  fixed := endoscopic_support R U I E hg (fun p : L.L.regular => M.tests.eval p.val)
    d hd Z s matching hi id fun _ _ => rfl
  computes := he

end CompactRow
end Langlands.Stabilization.Geometric.SourceCentre.Inclusion
