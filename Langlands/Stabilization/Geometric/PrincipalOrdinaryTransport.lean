import Langlands.Stabilization.Geometric.PrincipalCosetTransport
import Langlands.Stabilization.Geometric.MeasuredAddedTransfers

/-! # Ordinary terms at principal data under changes of orbital normalization -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Geometric
open CoefficientCase PlaceProjection

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {q : FinitePlace F} {U : UnramifiedLeviSystem.{0,0,0}} {a b : U.StableEntry}
    {ha : U.QuasiSplit a.1} {hb : U.QuasiSplit b.1}
    {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}

namespace CoefficientCase.Enlargement.MeasuredTransfer

variable {A : CoefficientCase.{0,0,0,0} F} {S : Finset (Place F)} {Y : A.Enlargement S}
    {M : UnramifiedLeviSplitting.{0,0,0}} {W : Finset M.Place} {l : M.endoClasses W}
    {d : Y.I.Stable} {e : M.classes W ≃ A.Z.unramifiedClasses A.V S}
    (D : Y.MeasuredTransfer d l e)

abbrev orbitals (k : M.classes W) := Y.finiteOrbitals D.inclusion (e k)

theorem independent (P : X.RawFamilies) (ha : A ∈ X.cases) (hc : ConjugacyMeasureStatement.{0}) :
    LinearIndependent ℂ D.orbitals := by
  let m : Y.Measures := ⟨D.inclusion,D.measured⟩
  exact (m.independent P ha hc).comp e e.injective

theorem eval (f : finiteHecke A.ζ (S \ A.V)) :
    Finsupp.linearCombination ℂ D.orbitals (M.transferVector l) f =
      Y.I.stableOrbital d (Submodule.inclusion D.inclusion f) := by
  have h : Finsupp.linearCombination ℂ D.orbitals (M.transferVector l) =
      (Y.I.stableOrbital d).comp (Submodule.inclusion D.inclusion) := by
    apply LinearMap.ext_on D.span
    exact fun x hx => (D.agrees x hx).symm
  rw [h]
  rfl

end CoefficientCase.Enlargement.MeasuredTransfer

namespace UnramifiedLeviSystem.PrincipalModel

variable (P : PrincipalModel q a ha) (Q : PrincipalModel q b hb)

abbrev Classes := P.J.model.Y.classes P.J.places
abbrev delta (k : P.Classes) := P.J.model.Y.transferFactor P.J.places P.l k
abbrev integral (k : P.Classes) := P.J.model.Y.weighted P.J.model.top P.J.places k

/-- Compare ordinary weighted integrals and transfer factors before
restricting to the finite supports. -/
structure OrdinaryTransport where
  index : P.Classes ≃ Q.Classes
  scale : P.Classes → ℂˣ
  transfer : ∀ k, P.delta k = (scale k : ℂ) * Q.delta (index k)
  weighted : ∀ k, Q.integral (index k) = (scale k : ℂ) * P.integral k

namespace OrdinaryTransport

variable {P Q} (D : P.OrdinaryTransport Q)

theorem support_iff (k : P.Classes) : k ∈ P.support ↔ D.index k ∈ Q.support := by
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
  change P.delta k ≠ 0 ↔ Q.delta (D.index k) ≠ 0
  rw [D.transfer,mul_ne_zero_iff,and_iff_right (D.scale k).ne_zero]

def classes : ↥P.support ≃ ↥Q.support := D.index.subtypeEquiv D.support_iff

def change (T : P.CosetTransport Q) : P.Change Q where
  classes := D.classes
  scale k := D.scale k.val
  transfer k := D.transfer k.val
  weighted k := D.weighted k.val
  move := T.move
  principal := T.principal
  orders := T.orders

private def scaled {I : Type} (v : I →₀ ℂ) (r : I → ℂˣ) : I →₀ ℂ where
  support := v.support
  toFun i := (r i : ℂ) * v i
  mem_support_toFun i := by
    rw [Finsupp.mem_support_iff,mul_ne_zero_iff,and_iff_right (r i).ne_zero]

private theorem comparison {I J E H : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup H] [Module ℂ H] (u : I →₀ ℂ) (v : J →₀ ℂ)
    (L : I → E →ₗ[ℂ] ℂ) (K : J → H →ₗ[ℂ] ℂ) (hi : LinearIndependent ℂ L)
    (e : I ≃ J) (r : I → ℂˣ) (s : Set E) (hs : Submodule.span ℂ s = ⊤)
    (h : ∀ f ∈ s, ∃ g, (∀ i, K (e i) g = (r i : ℂ) * L i f) ∧
      Finsupp.linearCombination ℂ L u f = Finsupp.linearCombination ℂ K v g)
    (i : I) : u i = (r i : ℂ) * v (e i) := by
  let w := scaled v (r ∘ e.symm)
  have he : u = w.embDomain e.symm.toEmbedding := by
    apply hi
    rw [Finsupp.linearCombination_embDomain]
    apply LinearMap.ext_on hs
    intro f hf
    obtain ⟨g,hg,hm⟩ := h f hf
    rw [hm]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
    change (∑ j ∈ v.support, v j * K j g) =
      ∑ j ∈ v.support, ((r (e.symm j) : ℂ) * v j) * L (e.symm j) f
    apply Finset.sum_congr rfl
    intro j _
    have hj := hg (e.symm j)
    rw [e.apply_symm_apply] at hj
    rw [hj]
    ring
  rw [he]
  have hw := Finsupp.embDomain_apply_self e.symm.toEmbedding w (e i)
  change (w.embDomain e.symm.toEmbedding) (e.symm (e i)) =
    (r (e.symm (e i)) : ℂ) * v (e i) at hw
  rwa [e.symm_apply_apply] at hw

/-- Identify each factor by independence on a spanning family of source
tests. The corresponding target tests need not depend linearly on them. -/
def of_tests {S W : Finset (Place F)} {Y : P.B.Enlargement S} {Z : Q.B.Enlargement W}
    {d : Y.I.Stable} {c : Z.I.Stable}
    {p : P.Classes ≃ P.B.Z.unramifiedClasses P.B.V S}
    {t : Q.Classes ≃ Q.B.Z.unramifiedClasses Q.B.V W}
    (L : Y.MeasuredTransfer d P.l p) (K : Z.MeasuredTransfer c Q.l t)
    (R : X.RawFamilies) (hb : P.B ∈ X.cases) (hc : ConjugacyMeasureStatement.{0})
    (e : P.Classes ≃ Q.Classes) (r : P.Classes → ℂˣ)
    (s : Set (finiteHecke P.B.ζ (S \ P.B.V))) (hs : Submodule.span ℂ s = ⊤)
    (h : ∀ f ∈ s, ∃ g, (∀ k, K.orbitals (e k) g = (r k : ℂ) * L.orbitals k f) ∧
      Y.I.stableOrbital d (Submodule.inclusion L.inclusion f) =
        Z.I.stableOrbital c (Submodule.inclusion K.inclusion g))
    (hw : ∀ k, Q.integral (e k) = (r k : ℂ) * P.integral k) : P.OrdinaryTransport Q where
  index := e
  scale := r
  weighted := hw
  transfer := comparison (P.J.model.Y.transferVector P.l) (Q.J.model.Y.transferVector Q.l)
    L.orbitals K.orbitals (L.independent R hb hc) e r s hs (by
      intro f hf
      obtain ⟨g,hg,he⟩ := h f hf
      exact ⟨g,hg,(L.eval f).trans (he.trans (K.eval g).symm)⟩)

end OrdinaryTransport
end UnramifiedLeviSystem.PrincipalModel
end Langlands.Stabilization.Geometric
