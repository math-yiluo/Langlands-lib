import Langlands.Endoscopy.Global.InfinitesimalCentre
import Langlands.Endoscopy.Global.InfinityTransfer

/-! # Ordinary transfer of infinitesimal characters -/

noncomputable section

open Langlands.Global Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global.TransferData

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  {T : TransferSetup R ζ} {v : NumberField.InfinitePlace F}

/-- Local actions in the Harish-Chandra models, on the full joint smooth tests.
The descent conditions express preservation of the respective orbital kernels. -/
structure CentreActions (D : TransferData T) (C : T.aux.ArchChart v) where
  source : C.sourceCentre →ₐ[ℂ] Module.End ℂ (D.ordinary.family.Local none)
  target : C.auxiliaryCentre →ₐ[ℂ] Module.End ℂ (D.stable.family.Local none)
  ordinary : ∀ p, (D.ordinary.family.atPlace none).kernel ≤
    LinearMap.ker ((D.ordinary.family.atPlace none).classOf.comp (source p))
  stable : ∀ p, (D.stable.family.atPlace none).kernel ≤
    LinearMap.ker ((D.stable.family.atPlace none).classOf.comp (target p))

namespace CentreActions

variable {D : TransferData T} {C : T.aux.ArchChart v} (L : D.CentreActions C)

def sourceOp (p : C.sourceCentre) : D.SourceInfinity := ⟨L.source p, L.ordinary p⟩

def targetOp (p : C.auxiliaryCentre) : D.TargetInfinity := ⟨L.target p, L.stable p⟩

/-- The local compatibility of MW IV.2.1 in classical orbital coordinates. -/
def LocalInfinitesimalCompatibility (h : C.WeylComparison) : Prop :=
  ∀ p : C.sourceCentre, ∀ f g, D.matrix.JointMatch f g →
    D.matrix.JointMatch (L.source p f) (L.target (C.centreMap h p) g)

/-- The eigenvalue equations for an auxiliary infinitesimal parameter on stable classes. -/
def HasParameter (y : C.Fibre) (s : D.stable.family.Q D.indices →ₗ[ℂ] ℂ) : Prop :=
  ∀ (q : C.auxiliaryCentre) u,
    s ((L.targetOp q).extend.adelicQ D.indices D.indices u) = q.val y * s u

def HasSourceParameter (x : Realization.Auxiliary.Cartan C.n)
    (t : D.ordinary.family.Q D.indices →ₗ[ℂ] ℂ) : Prop :=
  ∀ (p : C.sourceCentre) u,
    t ((L.sourceOp p).extend.adelicQ D.indices D.indices u) = p.val x * t u

namespace LocalInfinitesimalCompatibility

variable {L} {h : C.WeylComparison} (e : L.LocalInfinitesimalCompatibility h)
  (H : D.Hypotheses) {V : Finset (Place F)}

include e

theorem compatible (p : C.sourceCentre) :
    D.LocalCompatibility (L.sourceOp p).extend (L.targetOp (C.centreMap h p)).extend :=
  InfinityCompatibility.extend (u := L.sourceOp p) (w := L.targetOp (C.centreMap h p)) (e p)

include H

theorem atPlaces (p : C.sourceCentre) {f : T.source.At V} {g : T.target.At V}
    (m : IsTransferAt D V f g) :
    IsTransferAt D V ((L.sourceOp p).extend.finite (blocks V) f)
      ((L.targetOp (C.centreMap h p)).extend.finite (blocks V) g) :=
  (e.compatible p).atPlaces H m

theorem adelic (p : C.sourceCentre) {f : T.source.Test D.exceptional}
    {g : T.target.Test D.exceptional} (m : IsTransfer D f g) :
    IsTransfer D ((L.sourceOp p).extend.adelic D.indices D.indices f)
      ((L.targetOp (C.centreMap h p)).extend.adelic D.indices D.indices g) :=
  (e.compatible p).adelic H m

theorem transpose (p : C.sourceCentre) (s : D.stable.family.Q D.indices →ₗ[ℂ] ℂ)
    (x : D.ordinary.family.Q D.indices) :
    D.pullback H s ((L.sourceOp p).extend.adelicQ D.indices D.indices x) =
      s ((L.targetOp (C.centreMap h p)).extend.adelicQ D.indices D.indices (D.transfer H x)) :=
  (e.compatible p).transpose H s x

/-- The parameter on the pulled back distribution is obtained by adding `b` upstairs
and inverting the Cartan inclusion on its image. -/
theorem pullback_parameter {y : C.Fibre} {s : D.stable.family.Q D.indices →ₗ[ℂ] ℂ}
    (hs : L.HasParameter y s) : L.HasSourceParameter (C.toSource y) (D.pullback H s) :=
  fun p => (e.compatible p).eigen H s (p.val (C.toSource y)) (hs (C.centreMap h p))

theorem pullback_parameterAt (y : C.Fibre) (s : D.stable.family.AtQ (blocks V) →ₗ[ℂ] ℂ)
    (hs : ∀ (q : C.auxiliaryCentre) u, s ((L.targetOp q).extend.finiteQ (blocks V) u) =
      q.val y * s u) (p : C.sourceCentre) (x : D.ordinary.family.AtQ (blocks V)) :
    D.pullbackAt H V s ((L.sourceOp p).extend.finiteQ (blocks V) x) =
      p.val (C.toSource y) * D.pullbackAt H V s x :=
  (e.compatible p).eigenAt H s (p.val (C.toSource y)) (hs (C.centreMap h p)) x

theorem pullback_parameter_of_comparison (x : Realization.Auxiliary.Cartan C.n)
    {y : C.Fibre} {s : D.stable.family.Q D.indices →ₗ[ℂ] ℂ}
    (hc : C.quotientCoord (-y.val, x) = C.b) (hs : L.HasParameter y s) :
    L.HasSourceParameter x (D.pullback H s) :=
  (C.comparison x y).mp hc ▸ e.pullback_parameter H hs

end LocalInfinitesimalCompatibility
end CentreActions
end Langlands.Endoscopy.Global.TransferData
