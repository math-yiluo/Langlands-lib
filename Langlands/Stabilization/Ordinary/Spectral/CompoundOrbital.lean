import Langlands.Stabilization.Ordinary.Spectral.CompoundResidual
import Langlands.Stabilization.Ordinary.Spectral.PrincipalRows
import Langlands.Stabilization.Ordinary.Spectral.OrbitalSlice
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! The residual on projected tests and the stable orbital quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 120000

open Finset Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedCharacters Langlands.Endoscopy.Global
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Site

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe w₀ u₀ v₀ u v w k r i a b c d e y n p q t x l
variable {F : Type} [Field F] [NumberField F] (X : Site.{w₀,u₀,v₀} F)

/-- One unitary compound row on a component of the ordinary tuple. -/
structure CompoundTerm where
  component : X.S.G.Index
  M : (X.formulas.levis component).Levi
  ops : (X.formulas.level component).CharacterData.{0,l}
  σ : Type p
  [finite : Fintype σ]
  A : Tests.{u,v}
  regular : Set (σ → ℂ)
  near : (0 : σ → ℂ) ∈ closure regular
  Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A regular
  unitary : Q.UnitaryCentre
  T : CompoundDescent ops M Q
  P : T.Partial

attribute [instance] CompoundTerm.finite

namespace CompoundTerm

variable {X} (C : X.CompoundTerm)

private def atTopLevi {S : LeviSystem F} {B : LeviInputs S} (L : B.Level)
    {K : S.Levi} (hk : K = S.ambient) : L.Tests S.ambient →ₗ[ℂ] L.Tests K := by
  subst K
  exact LinearMap.id

private theorem atTopLevi_apply {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
    (D : L.CharacterData.{0,l}) {K : S.Levi} (hk : K = S.ambient)
    (M : S.Levi) (π : L.Rep M) (f : L.Tests S.ambient) :
    invariantCharacterOn D K M π (atTopLevi L hk f) = invariantCharacter D M π f := by
  subst K
  rfl

def test : X.Test →ₗ[ℂ] (X.formulas.level C.component).Tests (C.T.index C.Q.g) :=
  (atTopLevi _ C.T.ambient).comp (X.formulas.test C.component)

def form : X.Test →ₗ[ℂ] ℂ := C.P.residual.comp C.test

theorem form_apply (f : X.Test) :
    C.form f = (∑ π ∈ C.T.delta.support, C.T.delta π *
      invariantCharacter C.ops C.M π (X.formulas.test C.component f)) - C.P.proper (C.test f) := by
  change C.T.row C.Q.g (C.test f) - _ = _
  rw [C.T.row_apply]
  exact congrArg (· - C.P.proper (C.test f)) (sum_congr rfl fun π _ =>
    congrArg (C.T.delta π * ·) (atTopLevi_apply C.ops C.T.ambient C.M π _))

theorem off (h : C.P.known = univ) : C.form = 0 := by
  rw [form, C.P.zero C.unitary C.near h, LinearMap.zero_comp]

def source : X.Test →ₗ[ℂ] C.Q.D.A.Q :=
  C.Q.tgt.toLinearMap.comp (C.T.input.comp C.test)

def orbital (δ : X.data.ζ.RegularStableClass X.level.V) : X.Test →ₗ[ℂ] ℂ :=
  (X.model.basis.regularStableSum δ).comp X.model.realize

/-- On spanning tests each matching row is a finite linear combination
of the stable orbital sums on the original level. -/
structure OrbitalMatch (j : ↥C.Q.D.P.S) where
  determines : (C.Q.D.rows j).Determines
  generators : Set X.Test
  span : Submodule.span ℂ generators = ⊤
  coeff : (C.Q.D.rows j).regular → X.data.ζ.RegularStableClass X.level.V →₀ ℂ
  matching : ∀ δ f, f ∈ generators → ∃ g : C.Q.D.A.Test, C.Q.D.A.classOf g = C.source f ∧
    (C.Q.D.rows j).row δ g = ∑ γ ∈ (coeff δ).support, coeff δ γ * orbital (X := X) γ f

variable {C} {j : ↥C.Q.D.P.S} (H : C.OrbitalMatch j)

theorem OrbitalMatch.evaluation (δ : (C.Q.D.rows j).regular) (f : X.Test) :
    (C.Q.D.B j).eval δ.val (C.T.transfer j (C.test f)) =
      ∑ γ ∈ (H.coeff δ).support, H.coeff δ γ * orbital (X := X) γ f := by
  let left := ((C.Q.D.B j).eval δ.val).comp ((C.Q.D.transfer j).comp C.source)
  let right := ∑ γ ∈ (H.coeff δ).support, H.coeff δ γ • orbital (X := X) γ
  have hr (a : X.Test) : right a =
      ∑ γ ∈ (H.coeff δ).support, H.coeff δ γ * orbital (X := X) γ a := by
    simp only [right, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← hr]
  have hf : f ∈ Submodule.span ℂ H.generators := by rw [H.span]; trivial
  refine LinearMap.eqOn_span (f := left) (g := right) ?_ hf
  intro a ha
  obtain ⟨g,hg,he⟩ := H.matching δ a ha
  change (C.Q.D.B j).eval δ.val (C.Q.D.transfer j (C.source a)) = right a
  rw [hr, ← hg, C.Q.D.isTransfer j g δ, he]

include H in
theorem OrbitalMatch.zero (hreg : X.model.basis.stablyNull = X.model.basis.regularStableKernel)
    {f : X.Test} (hf : f ∈ X.model.unstable) : C.T.transfer j (C.test f) = 0 := by
  apply H.determines.eq_of_eval_eq
  intro δ
  rw [H.evaluation, map_zero]
  exact sum_eq_zero fun γ _ =>
    mul_eq_zero_of_right _ ((X.model.mem_unstable hreg f).mp hf γ)

variable (C)

theorem stable (hreg : X.model.basis.stablyNull = X.model.basis.regularStableKernel)
    (h : ∀ j ∉ C.P.known, Nonempty (C.OrbitalMatch j)) :
    X.model.unstable ≤ LinearMap.ker C.form := by
  intro f hf
  apply LinearMap.mem_ker.mpr
  exact C.P.zero_of_transfers C.unitary C.near fun j hj => (h j hj).some.zero hreg hf

theorem descends (hreg : X.model.basis.stablyNull = X.model.basis.regularStableKernel)
    (h : ∀ j ∉ C.P.known, Nonempty (C.OrbitalMatch j)) :
    ∃! s : X.model.stableClass.range →ₗ[ℂ] ℂ, ∀ f, s (X.model.stableClass.rangeRestrict f) = C.form f := by
  let hs := C.stable hreg h
  exact ⟨X.model.descend C.form hs, X.model.descend_apply C.form hs,
    X.model.descend_unique C.form hs⟩

/-- Supply the principal spectral rows from the geometric matching of
the remaining translates, with all translates known off the principal datum. -/
def principalRows (Y : SpectralRows) (S : Setting F) (hq : S.G.toMultipleGroup.IsQuasiSplit)
    (label : Y.data.Datum ≃ S.EellOutside X.level.V)
    (rep : ∀ d, S.RealizedRepresentative (label d).toEell)
    (principal : Y.data.Datum) (self : (rep principal).datum.IsPrincipal)
    (weight : ∀ d, Y.data.weight d = (S.iota (label d).toEell : ℂ))
    (unit : ∀ e, DiscreteInduction.IsSelf S e → S.iota e = 1)
    (terms : ∀ d, Y.data.Index d → X.CompoundTerm)
    (hreg : X.model.basis.stablyNull = X.model.basis.regularStableKernel)
    (hall : ∀ d, ¬ (rep d).datum.IsPrincipal → ∀ φ, (terms d φ).P.known = univ)
    (hrows : ∀ d, (rep d).datum.IsPrincipal → ∀ φ j, j ∉ (terms d φ).P.known →
      Nonempty ((terms d φ).OrbitalMatch j)) : X.PrincipalRows Y where
  S := S
  quasi := hq
  label := label
  rep := rep
  principal := principal
  self := self
  weight := weight
  unit := unit
  form d φ := (terms d φ).form
  off d hd φ := (terms d φ).off (hall d hd φ)
  stable d hd φ := (terms d φ).stable hreg (hrows d hd φ)

end CompoundTerm
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Site
