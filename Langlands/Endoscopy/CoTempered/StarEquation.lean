import Langlands.Endoscopy.CoTempered.MaximalReduction
import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.Parameter.TensorParity
import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.LocalFactor.CommonClosureSpectral

/-! # The scalar equation of AGIKMS Corollary 6.5.2 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet Parameter Parameter.LocalKind Langlands.Endoscopy.Classification
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical

universe u g r i o

/-- An irreducible self-dual or conjugate-self-dual GL block in tensor coordinates,
the two residual parameters, and the local constants in a fixed closure. -/
structure StarFactors where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{u} p
  E : Extension F
  lift : Option (QuadraticWeilLift F E)
  base : lift = none → E = baseExtension F
  ψF : AdditiveCharacter F (baseExtension F)
  μ : HaarMeasure F E
  selfDual : CommonClosureSpectral.IsSelfDual F E (traceCharacter F (baseExtension F) E bot_le ψF) μ
  h : ℕ+
  a : ℕ+
  b : ℕ+
  ρ : weilSubgroup F E →* ComplexGL h
  simpleρ : (matrixObject ρ).IsIrreducible
  δ : LRep nonarchimedean (weilSubgroup F E) (h.val * a.val)
  deligne : ∀ w d (j k : Fin h) (l m : Fin a),
    (δ.val (w,d)).val (finProdFinEquiv (j,l)) (finProdFinEquiv (k,m)) =
      (ρ w).val j k * GlobalGL.arthurEntry a d l m
  gl : ARep nonarchimedean (weilSubgroup F E) (h.val * a.val * b.val)
  arthur : GlobalGL.TensorFormula (h * a) b δ gl.val
  simple : (matrixObject gl.val).IsIrreducible
  dual : IsConjugateSelfDual (match lift with
    | none => ConjugationData.untwisted _
    | some s => s.aData) gl.val
  n : ℕ
  ψ₀ : ARep nonarchimedean (weilSubgroup F E) n
  φπ₀ : LRep nonarchimedean (weilSubgroup F E) n

attribute [instance] StarFactors.prime

namespace StarFactors
variable (X : StarFactors.{u})

abbrev ψE := traceCharacter X.F (baseExtension X.F) X.E bot_le X.ψF

/-- Conjugation acts on the Weil variable of the GL factor alone. -/
def conjugateGL : ARep nonarchimedean (weilSubgroup X.F X.E) (X.h.val * X.a.val * X.b.val) :=
  match X.lift with
  | none => X.gl
  | some s => s.conjugateA X.gl

abbrev numerator := tensorL (associatedArtinRep X.conjugateGL) (associatedArtinRep X.ψ₀)
abbrev denominator := tensorL (associatedArtinRep X.conjugateGL) X.φπ₀

/-- A representative of the quotient on a punctured neighborhood of zero. -/
def ratio (z : ℂ) : ℂ :=
  normalizedGamma.{u,u} X.F X.E X.numerator X.ψE X.μ z /
    normalizedGamma.{u,u} X.F X.E X.denominator X.ψE X.μ z
end StarFactors

/-- A marked occurrence on a local group, using the full component quotient. -/
structure StarMember where
  group : LocalGroup.{g}
  J : Type i
  [finite : Fintype J]
  family : GoodFamily J
  packet : PairedPacket.{_,i,o} (LocalGroup.Irr.{g,r} group) family.Full
  occ : packet.Occ

attribute [instance] StarMember.finite

namespace StarMember
variable (x : StarMember.{g,r,i,o})

abbrev rep := x.group.model (x.packet.label x.occ)

/-- The reflection has trivial component when the block is of the other type. -/
def value (j : Option x.J) : ℂ :=
  x.packet.pairing x.occ (match j with | none => 0 | some k => x.family.gen k)
end StarMember

/-- The scalar test at a marked summand. The selected standard module and the
induction containing its head have separate parabolics. -/
structure StarData where
  factors : StarFactors.{u}
  ambient : StarMember.{g,r,i,o}
  inducing : StarMember.{g,r,i,o}
  residual : StarMember.{g,r,i,o}
  tempered : residual.group.Tempered (residual.packet.label residual.occ)
  nτ : ℕ
  φτ : LRep nonarchimedean (weilSubgroup factors.F factors.E) nτ
  su : Option ambient.J
  eτ : Option residual.J
  dim_su : ∀ j, su = some j → ambient.family.dim j = factors.h.val * factors.a.val * factors.b.val
  dim_eτ : ∀ j, eτ = some j → residual.family.dim j = factors.h.val * factors.a.val
  I : Inducing.{g,r} ambient.group.X
  std : Inducing.{g,r} ambient.group.X
  incl : ambient.rep.representation.IntertwiningMap I.act
  injective : Function.Injective incl
  retract : ∃ r : I.act.IntertwiningMap ambient.rep.representation, Function.LeftInverse r incl
  head : ∃ q : std.act.IntertwiningMap ambient.rep.representation, Function.Surjective q ∧
    ∀ (V : SmoothRep.{0,g,r} ℂ ambient.group.X), V.IsIrreducible →
      ∀ t : std.act.IntertwiningMap V.representation, Function.Surjective t →
        t.toLinearMap.ker = q.toLinearMap.ker

namespace StarData
variable (D : StarData.{u,g,r,i,o})

abbrev G := D.ambient.group.X
abbrev G₀ := D.inducing.group.X
abbrev π := D.ambient.rep
abbrev π₀ := D.inducing.rep
abbrev τ := D.residual.rep
abbrev b : ℕ := D.factors.b.val
abbrev ambientValue := D.ambient.value D.su
abbrev residualValue := D.residual.value D.eτ

/-- Equation (⋆), with division by the residual character only at odd Arthur length. -/
def Equation : Prop :=
  Langlands.Endoscopy.LocalFactor.ExtendsAtZero D.factors.ratio
    (if Even D.b then D.ambientValue else D.ambientValue / D.residualValue)
end StarData

/-- The full top induction can have two standard summands at odd Arthur length. -/
structure StarMaps (D : StarData.{u,g,r,i,o}) where
  P₂ : Inducing.{g,r} D.G
  into : D.std.act.IntertwiningMap P₂.act
  injective : Function.Injective into
  top : P₂.act.IntertwiningMap P₂.act
  vertical : P₂.act.IntertwiningMap D.I.act
  paired : D.I.act.IntertwiningMap D.I.act

namespace StarMaps
variable {D : StarData.{u,g,r,i,o}} (M : StarMaps D)

/-- Action of the paired reflection along the selected inclusion. -/
def Acts : Prop := ∀ v, M.paired (D.incl v) = D.ambientValue • D.incl v

/-- The image and the restricted top action of Lemma 6.4.3. -/
def Specialization : Prop :=
  Set.range (M.vertical ∘ M.into) = Set.range D.incl ∧
    ∀ v, M.top (M.into v) = (if Even D.b then (1 : ℂ) else D.residualValue) • M.into v
end StarMaps

end Langlands.Endoscopy.CoTempered
