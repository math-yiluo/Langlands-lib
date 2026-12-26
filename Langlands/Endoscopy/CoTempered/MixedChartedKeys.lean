import Langlands.Endoscopy.CoTempered.MixedKeyCharts
import Langlands.Endoscopy.CoTempered.MixedAmbientFamily

/-! # Key changes of row pairs from one normalized matching datum and charted GL rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
universe u uc l t v k i g r o a m w ul n

namespace MixedKeyRows

section Charted
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1) (ψW : AdditiveCharacter F E)
  (c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p)))
  {nn : ℕ} {d : Fin nn → ℕ}
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- A charted GL matching of a family `X` at a key `a`: every Arthur row of `X` is a GL
row of `a` whose identification of `GL_N(E)` with the GL group of `a`, composed with the
coordinate map `e₀`, is the chart `C`. -/
def ChartedGLMatching (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (a : Key K) {A : LocalGroup.{w}}
    {θ : MulAut A.X} (C : OrbitChart A (D.gl a).glGroup θ (D.gl a).twist)
    (e₀ : A.X → Langlands.GeneralLinear (∑ j, d j) E.field) : Prop :=
  ∀ src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X,
    ∃ R : MixedOperators.Row σ hσ src.rep src.action (D.gl a),
      letI := (fieldData F E).topology
      ∀ z, R.group (e₀ z) = C.e z

variable {σ hσ ψW c}

/-- A charted GL matching is a GL matching (`MixedAmbientFamily.GLMatching`). -/
theorem ChartedGLMatching.glMatching {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)} {a : Key K} {A : LocalGroup.{w}}
    {θ : MulAut A.X} {C : OrbitChart A (D.gl a).glGroup θ (D.gl a).twist}
    {e₀ : A.X → Langlands.GeneralLinear (∑ j, d j) E.field}
    (h : ChartedGLMatching σ hσ ψW c D X a C e₀) :
    MixedAmbientFamily.GLMatching σ hσ ψW c D X a :=
  fun src => (h src).elim fun R _ => ⟨R⟩

variable {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
  [IsNonarchimedeanLocalField L₀] [CharZero L₀]
  {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
  [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
  [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
  {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)} {S : Stable E₀}
  {N : NormData α (Iso.refl T₀)}

variable (σ hσ ψW c) in
/-- Charted keys of a family `X` for the keys `a` and `b` with a common normalized matching
datum `M`: charts `C, J` at `a` and `C', J'` at `b` in which `M` gives the principal
matching at both keys, the connected charts being identified along the equality `hg` of the
groups, and a common coordinate map `coord` from the rational points to `GL_N(E)` such that
every Arthur row of `X` is a GL row of `a` read in `C`, and every Arthur row of the swapped
family is a GL row of `b` read in `C'`, both through `coord`. -/
structure ChartedKeys (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (a b : Key K)
    (hg : (B.P a).group = (B.P b).group) (M : MatchingData N Q S)
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X] where
  C : OrbitChart (Rational.group Q.dg) (D.gl a).glGroup (rationalPoints.mapEquiv α)
    (D.gl a).twist
  J : OrbitChart (Rational.group S.dg) (connected (B.group a)) 1 1
  C' : OrbitChart (Rational.group Q.dg) (D.gl b).glGroup (rationalPoints.mapEquiv α)
    (D.gl b).twist
  J' : OrbitChart (Rational.group S.dg) (connected (B.group b)) 1 1
  uses : D.UsesMatchingData a M C J
  uses' : D.UsesMatchingData b M C' J'
  connects : ∀ z, connectedMap (B := B) hg (J.e z) = J'.e z
  coord : (Rational.group Q.dg).X → Langlands.GeneralLinear (∑ j, d j) E.field
  src : ChartedGLMatching σ hσ ψW c D X a C coord
  tgt : ChartedGLMatching σ hσ ψW c D (fun j => swapRep (X j)) b C' coord

section Twisted
variable {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)} {a b : Key K}
    {hg : (B.P a).group = (B.P b).group} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (Kc : ChartedKeys σ hσ ψW c D X a b hg M)

/-- The change of charts `C ∘ C'⁻¹` of charted keys, from the GL group of `b` to that
of `a`. -/
def ChartedKeys.change : (D.gl b).glGroup.X ≃ₜ* (D.gl a).glGroup.X :=
  Kc.C'.e.symm.trans Kc.C.e

/-- The twisted distribution at `a` of charted keys with the scalar `β`: `β` times the
twisted character at `b` of the test function pulled back along the change of charts
`ChartedKeys.change`. -/
def ChartedKeys.twisted (β : ℂ) : AubertFamily.Twisted D a :=
  fun (f : HarmonicAnalysis.SchwartzBruhat (D.gl a).glGroup.X) =>
    β * (D.L b).extendedTheta (Hecke.TestFunction.pullback Kc.change.toHomeomorph f)

end Twisted

end Charted

/-- The key change of a row pair from charted keys. Let `X` be a family of A-parameters of
the Weil group of `E`, `a, b` keys whose groups are equal by `hg`, `M` a normalized matching
datum and `Kc` charted keys of `X` for `a, b` with the common datum `M`. Then every row pair
`P` of `X` from `a` to `b` has a change of key with the sign `P.β` whose twisted
distribution at `a` is the chart-transported one, `Kc.twisted P.β`. -/
def ChartedKeyChangeStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    (hc : letI := (fieldData F E).topology; Continuous σ) {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {nn : ℕ} {d : Fin nn → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {a b : Key K} {hg : (B.P a).group = (B.P b).group}
    {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (Kc : ChartedKeys σ hσ ψW c D X a b hg M) (P : RowPair σ hσ hc ψW c X D a b),
    ∃ Y : KeyChange.{g,r,i,o,t,v,k,a,u,l} D (fieldData F E) a b P.β,
      ∀ f, Y.twisted f = Kc.twisted P.β f

end MixedKeyRows

namespace MixedAmbientFamily

section Inputs
open PacketTable MixedKeyRows

variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {x y : Key K} {p : B.Presentation x}
    {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {St : Stable E₀} {N : NormData α (Iso.refl T₀)}

namespace LocalInputs

variable (L : LocalInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (J := J) (c := c) (y := y) (p := p))

omit [DecidableEq W] in
/-- The positive factor of `y` at `s` and that of `x` at `move s` have the same group. -/
theorem posGroup (s : A (B.P y).I) :
    (B.P (J.choice y s).pos.key).group = (B.P (J.choice x (L.move s)).pos.key).group := by
  rw [(J.choice y s).pos.eq, (J.choice x (L.move s)).pos.eq]
  exact (L.hp s).symm

omit [DecidableEq W] in
/-- Key data at `s` for every row pair of a family `Z` from charted keys of `Z` for the
positive keys of `y` at `s` and of `x` at `move s`, given `β ^ 2 = 1` and the principal Aubert
identity for the chart-transported twisted distribution of the sign of every row pair. -/
theorem keyData_of_charted
    (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m}) (s : A (B.P y).I)
    {mm : ℕ} {d : Fin mm → ℕ}
    {Z : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d j)}
    {M : MatchingData N Q St}
    [SecondCountableTopology (J.gl (J.choice y s).pos.key).glGroup.X]
    [SecondCountableTopology (connected (B.group (J.choice y s).pos.key)).X]
    [SecondCountableTopology (J.gl (J.choice x (L.move s)).pos.key).glGroup.X]
    [SecondCountableTopology (connected (B.group (J.choice x (L.move s)).pos.key)).X]
    (Kc : ChartedKeys L.σ L.hσ L.ψW L.cor J Z (J.choice y s).pos.key
      (J.choice x (L.move s)).pos.key (L.posGroup s) M)
    (hsq : ∀ P : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key, P.β ^ 2 = 1)
    (hpr : ∀ P : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key,
      J.PrincipalAubert (J.choice y s).pos.key L.Jd
        (J.L (J.choice y s).pos.key).extendedTheta (Kc.twisted P.β)) :
    ∀ P : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key, L.KeyData s P := by
  intro P
  obtain ⟨Y, hY⟩ := hK L.continuous Kc P
  refine ⟨Y, hsq P, ?_⟩
  have h : Y.twisted = Kc.twisted P.β := funext hY
  rw [h]
  exact hpr P

omit [DecidableEq W] in
/-- Row data at `s` with the family `Z` from a row pair of `Z` and charted keys of `Z`
(`keyData_of_charted`). -/
theorem rowsAt_of_charted
    (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m}) (s : A (B.P y).I)
    {mm : ℕ} {d : Fin mm → ℕ}
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d j))
    {M : MatchingData N Q St}
    [SecondCountableTopology (J.gl (J.choice y s).pos.key).glGroup.X]
    [SecondCountableTopology (connected (B.group (J.choice y s).pos.key)).X]
    [SecondCountableTopology (J.gl (J.choice x (L.move s)).pos.key).glGroup.X]
    [SecondCountableTopology (connected (B.group (J.choice x (L.move s)).pos.key)).X]
    (Kc : ChartedKeys L.σ L.hσ L.ψW L.cor J Z (J.choice y s).pos.key
      (J.choice x (L.move s)).pos.key (L.posGroup s) M)
    (hsq : ∀ P : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key, P.β ^ 2 = 1)
    (hpr : ∀ P : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key,
      J.PrincipalAubert (J.choice y s).pos.key L.Jd
        (J.L (J.choice y s).pos.key).extendedTheta (Kc.twisted P.β))
    (hP : Nonempty (RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key)) :
    ∃ r : L.RowsAt s, HEq r.family Z ∧ ∀ {m' : ℕ} {d' : Fin m' → ℕ}
      (Z' : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d' j)),
      SameTrace Z Z' → SameTrace r.family Z' :=
  L.exists_rowsAt s Z hP (L.keyData_of_charted hK s Kc hsq hpr)

end LocalInputs

end Inputs

end MixedAmbientFamily

end Langlands.Endoscopy.CoTempered
