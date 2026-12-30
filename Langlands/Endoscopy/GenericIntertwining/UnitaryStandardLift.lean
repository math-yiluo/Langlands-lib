import Langlands.Endoscopy.GenericIntertwining.ClassicalStandardLift
import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviParameter

/-! # Standard base change of a lower-degree tempered unitary parameter -/

noncomputable section
namespace Langlands.Endoscopy.QuasiSplitUnitary

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining
open Langlands.Correspondence Langlands.Weil.Local Langlands.Whittaker Langlands.GeneralLinear
open Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField

attribute [local instance] intermediateAlgebra

universe u u' uP uA v w i g r o a

/-- The representation in the principal transfer data, transported to the actual GL
of the quadratic extension. -/
abbrev standardLiftRep {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (E : PadicField.{u'} p)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    {q : Quadratic (localWeilGroup F)} (x : Key (some q))
    (e : GL (Fin x.G.degree) E.Carrier ≃ₜ* ((L.transfer (some q)).gl x).glGroup.X) :
    Representation ℂ (GL (Fin x.G.degree) E.Carrier)
      (((L.transfer (some q)).gl x).glGroup.model ((L.transfer (some q)).gl x).rep) :=
  (((L.transfer (some q)).gl x).glGroup.model ((L.transfer (some q)).gl x).rep).representation.comp
    e.toMulEquiv.toMonoidHom

/-- At each tempered key below `N`, the principal data on the quadratic table
realize standard base change. This uses the conjugate inverse transpose twist,
the trace character for its Whittaker extension, and the GL correspondence on
the restriction to the Weil group of the extension. -/
def TemperedStandardLiftBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (E : PadicField.{u'} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (E' : Extension F) (κ : E'.field ≃ₐ[Padic p] E.Carrier) (q : Quadratic (localWeilGroup F))
    (ψF : AddChar F.Carrier ℂ) (cGL : FullMap.{u',uP,uA} E)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (N : ℕ) : Prop :=
  (∀ t : F.Carrier, κ (algebraMap F.Carrier E'.field t) = algebraMap F.Carrier E.Carrier t) ∧
  q.val.ker = weilSubgroup F E' ∧
  ∀ x : Key (some q), x.G.degree < N → x.G.Tempered x.ψ →
    let D := (L.transfer (some q)).gl x
    let θ := glTwist (conjugation F E) x.G.degree (conjugation_sq F E)
    let ψE := ψF.compAddMonoidHom (Algebra.trace F.Carrier E.Carrier).toAddMonoidHom
    ∃ e : GL (Fin x.G.degree) E.Carrier ≃ₜ* D.glGroup.X,
      (∀ g, e (θ g) = D.twist (e g)) ∧
      (∃ (Ω : functionals (upperUnipotent x.G.degree E.Carrier)
            (entrywiseCharacter ψE x.G.degree) (standardLiftRep E L x e))
          (T : WhittakerTwist θ (standardLiftRep E L x e) Ω),
          ∀ v, D.extension v = T.op v) ∧
      ∃ φ : LRep .nonarchimedean x.G.Weil x.G.degree,
        RepresentsTemperedParameter x.G x.ψ φ ∧
        ∃ φ₀ : LRep .nonarchimedean (weilSubgroup F E') x.G.degree,
          (∀ (w : x.G.Weil) (hw : CoTempered.ground _ w ∈ weilSubgroup F E') (y : SL₂),
            φ.val (w, y) = φ₀.val (⟨CoTempered.ground _ w, hw⟩, y)) ∧
          ∀ hN : 0 < x.G.degree,
            IsGLParameterOf E cGL ⟨x.G.degree, hN⟩
              (intermediateWeilOf F E E' κ).toMulEquiv.toMonoidHom φ₀ (standardLiftRep E L x e)

end Langlands.Endoscopy.QuasiSplitUnitary
