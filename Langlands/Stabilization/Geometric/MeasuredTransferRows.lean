import Langlands.Stabilization.Geometric.UnipotentIdentityBasis
import Langlands.Stabilization.Geometric.UnipotentExtensionClasses

/-! # Recovery of the transfer factors on the added finite Hecke space -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open CoefficientCase PlaceProjection

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    {M : UnramifiedLeviSplitting.{u,u,u}} {W : Finset M.Place}

namespace UnramifiedLeviSplitting

def transferVector (M : UnramifiedLeviSplitting.{u,u,u}) {W : Finset M.Place}
    (l : M.endoClasses W) : M.classes W →₀ ℂ :=
  Finsupp.ofSupportFinite _ (M.transferFactor_finite W l)

end UnramifiedLeviSplitting

namespace CoefficientCase.Enlargement

variable (Y : A.Enlargement S)

def finiteOrbitals (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests)
    (k : A.Z.unramifiedClasses A.V S) : finiteHecke A.ζ (S \ A.V) →ₗ[ℂ] ℂ :=
  (Y.P.orbital k).comp (Submodule.inclusion ht)

/-- Equality of the two distributions on spanning tests in the measured
normalization of each bounded class. -/
structure MeasuredTransfer (d : Y.I.Stable) (l : M.endoClasses W)
    (e : M.classes W ≃ A.Z.unramifiedClasses A.V S) where
  inclusion : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests
  measured : ∀ k, MeasuredClass k (Y.finiteOrbitals inclusion k)
  tests : Set (finiteHecke A.ζ (S \ A.V))
  span : Submodule.span ℂ tests = ⊤
  agrees : ∀ f ∈ tests, Y.I.stableOrbital d (Submodule.inclusion inclusion f) =
    Finsupp.linearCombination ℂ (fun k => Y.finiteOrbitals inclusion (e k)) (M.transferVector l) f

variable {Y} {d : Y.I.Stable} {l : M.endoClasses W}
    {e : M.classes W ≃ A.Z.unramifiedClasses A.V S}

theorem MeasuredTransfer.factor (D : Y.MeasuredTransfer d l e)
    (P : X.RawFamilies) (ha : A ∈ X.cases) (hc : ConjugacyMeasureStatement.{u})
    (k : M.classes W) : M.transferFactor W l k = Y.I.transferRow d (e k) := by
  have hi := (P.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer (le_refl (finiteHecke A.ζ (S \ A.V))) (Y.finiteOrbitals D.inclusion) D.measured
  have he : Y.I.transferRow d = (M.transferVector l).embDomain e.toEmbedding := by
    apply hi
    rw [Finsupp.linearCombination_embDomain]
    apply LinearMap.ext_on D.span
    intro f hf
    refine Eq.trans ?_ (D.agrees f hf)
    rw [Y.I.transfer_law, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      LinearMap.sum_apply]
    rfl
  rw [he]
  exact (Finsupp.embDomain_apply_self e.toEmbedding (M.transferVector l) k).symm

end CoefficientCase.Enlargement

namespace CoefficientCase.StableLevel

variable (R : StableLevel A p S)

/-- Use the measured comparison at the corresponding full group or Levi. -/
def MeasuredAt (l : M.endoClasses W) :
    ∀ x : R.SourceIndex, (M.classes W ≃ (R.indexRow x).classes) → Prop
  | .inl a, e => Nonempty
      (R.X.full.MeasuredTransfer (R.X.full.indexFactors a).2 l e)
  | .inr ⟨i,a⟩, e => Nonempty
      ((R.X.sub i).MeasuredTransfer ((R.X.sub i).indexFactors a).2 l e)

variable (P : X.RawFamilies) (ha : A ∈ X.cases)
    (hs : ∀ i, (R.L.levi i).M ∈ X.cases) (hc : ConjugacyMeasureStatement.{u})

include P ha hs hc in
theorem factor_at (l : M.endoClasses W) (x : R.SourceIndex)
    (e : M.classes W ≃ (R.indexRow x).classes) (h : R.MeasuredAt l x e) (k : M.classes W) :
    M.transferFactor W l k = (R.indexRow x).factor (e k) := by
  rcases x with a | ⟨i,a⟩
  · obtain ⟨D⟩ := h
    exact D.factor P ha hc k
  · obtain ⟨D⟩ := h
    exact D.factor P (hs i) hc k

def measuredReindex (P : X.RawFamilies) (ha : A ∈ X.cases)
    (hs : ∀ i, (R.L.levi i).M ∈ X.cases) (hc : ConjugacyMeasureStatement.{u})
    (L : M.Levi) (l : M.endoClasses W) (x : R.SourceIndex)
    (e : M.classes W ≃ (R.indexRow x).classes) (h : R.MeasuredAt l x e)
    (ho : ∀ k, M.weighted L W k = (R.indexRow x).orbital (e k)) :
    (M.boundedRow L W l).Reindex (R.indexRow x) :=
  R.classReindex x L l e (R.factor_at P ha hs hc l x e h) ho

end CoefficientCase.StableLevel
end Langlands.Stabilization.Geometric
