import Langlands.Endoscopy.Tempered.CriticalDegreeStatement
import Langlands.Endoscopy.Tempered.CriticalPairsStatement
import Langlands.Endoscopy.Classification.ComponentSystem

/-! # The restricted step at fixed standard degree -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification WeakGlobalization Simultaneous Real.RestrictedTrace
open Langlands.Stabilization.StandardModel

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n
universe M J Z T Q U₁ V₁

/-- Data through the distinguished localization in the projected comparison.
The representative lies in the identity component of the full group. -/
structure CriticalRow (P : TablePlace.{u,v,w,i,g,r,o,a}) where
  connected : (P.R.lift P.p P.z.toWeyl).rep ∈ P.H
  involutive : Function.Involutive P.c
  index : Type I
  [finite : Fintype index]
  L : LocalData index P.x.G.Weil
  row : P.StandardRow L
  setting : Setting.{K,B}
  [compact : CompactSpace (Global.AdeleQuotient setting.E)]
  simple : L.Simple setting.C
  places : WeakGlobalization.Places.{I,K,B,u,O} setting simple
  infinity : Infinity setting simple
  seed : setting.seed = simple.param
  rules : infinity.spectrum.ImageRules
  arch : ∀ p, setting.InFamily p → Finite (Subgroup.center (setting.centralizer p)) →
    Nonempty (infinity.spectrum.Coordinates p)
  A : L.signs.Presentation.{I,x}
  residual : L.signs.residual.Presentation.{I,S}
  localSigns : L.signs.Presentation.{I,U}
  regime : Regime
  [finX : Fintype (Signs.X A regime)]
  pattern : L.signs.Pattern regime
  plus : L.signs.special = true → P.p.component P.z ∈ (P.B.P P.x).family.plus
  reflects : regime = .regular → P.Reflects
  lifts : Lifts.{x,c} (Signs.X A regime)
  testSpace : Type f
  D : Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} lifts testSpace
  coords : Signs.Coordinates A localSigns regime D.distinguished.loc
  inputs : D.Inputs

attribute [instance] CriticalRow.finite CriticalRow.compact CriticalRow.finX

namespace CriticalRow
variable {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)

def Single : Prop := E.regime = .symplecticDouble ∧ Fintype.card E.index = 1

/-- Transport both lifts through the fixed coordinate map. -/
def Reads : Prop :=
  ∀ i : Signs.X E.A E.regime, ∀ t, E.A.project t = i.val →
    let loc := E.D.distinguished.loc
    E.coords.read (loc.fromN (loc.normalizer (E.lifts.u i))) = E.localSigns.project t ∧
    E.coords.read (loc.fromS (loc.semisimple (E.lifts.s i))) = E.localSigns.project t

/-- Inputs from the two earlier comparisons, including both separate products. -/
def Products : Prop :=
  (E.L.series = .arthur →
    Signs.ArthurPairs.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,0,0,M,J,0,0,Z,T,Q,U₁,V₁}
      E.A E.regime E.D) ∧
  (E.L.series = .mok →
    Signs.MokPairs.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,M,J,0,0,Z,T,Q,U₁,V₁}
      E.A E.regime E.D)

def Principal : Prop :=
  Signs.ArthurCase.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,0,0,M,J,0,0,Z,T,Q} E.A E.regime E.D ∨
  Signs.MokCase.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,M,J,0,0,Z,T,Q} E.A E.regime E.D

def Companion : Prop :=
  Signs.ArthurCompanion.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,0,0,M,J,0,0,Z,T,Q} E.A E.regime E.D ∨
  Signs.MokCompanion.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,M,J,0,0,Z,T,Q} E.A E.regime E.D

/-- Keep the original range and the enlarged implication separately. -/
def Restricted : Prop :=
  E.simple.Assembled → E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
    P.CriticalDegree E.setting E.simple ∧ E.Reads ∧
    (¬ E.Single → E.Principal.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q}) ∧
    (E.Single → E.Companion.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q}) ∧
    (E.Principal.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q} ∨
      E.Companion.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q})

end CriticalRow

/-- A choice of local data in the given system, with no change of packet
table, transfer data or operator normalizations. -/
structure CriticalSite {F : Type u} [Group F] [TopologicalSpace F]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} F) (H : Index (Quadratic F)) where
  ψ : H.Param
  p : (L.table H.extension).Presentation (H.key ψ)
  z : p.Word
  outer : residualGroup (L.table H.extension) (H.key ψ) ≃ₜ*
    residualGroup (L.table H.extension) (H.key ψ)

namespace CriticalSite
variable {F : Type u} [Group F] [TopologicalSpace F]
    {L : LocalSystem.{u,v,w,i,g,r,o,a} F} {H : Index (Quadratic F)} (P : CriticalSite L H)

abbrev place : TablePlace.{u,v,w,i,g,r,o,a} :=
  .mk F H.extension (L.table H.extension) (L.transfer H.extension) (L.ops H.extension)
    (H.key P.ψ) P.p P.z P.outer

-- Preserve the independent universes of the global and local data.
set_option linter.checkUnivs false in
abbrev Row := CriticalRow.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P.place

/-- The inputs at a strictly smaller group. -/
def Earlier (L : LocalSystem.{u,v,w,i,g,r,o,a} F) (spectral : Index (Quadratic F) → Prop)
    (Y : Index (Quadratic F)) : Prop :=
  (∀ φ, L.Relations Y φ) ∧ (∀ φ, (L.table Y.extension).UnitaryMembers (Y.key φ)) ∧ spectral Y

/-- The proper Levi always descends. The two ordered factors can be used
without further tests only when the component is noncentral. -/
structure Lower (spectral : Index (Quadratic F) → Prop) : Prop where
  smaller : ∀ Y, Y.Smaller H → Earlier L spectral Y
  residual : Earlier L spectral P.p.residual.G
  ordered : let u := P.p.component P.z
    let D := P.place.D.choice P.place.x u
    (0 < D.neg.key.G.degree → Earlier L spectral D.pos.key.G) ∧
    (0 < D.pos.key.G.degree → Earlier L spectral D.neg.key.G) ∧
    ((P.place.B.P P.place.x).family.centralRelations.mkQ u ≠ 0 →
      Earlier L spectral D.pos.key.G ∧ Earlier L spectral D.neg.key.G)

end CriticalSite

variable {F : Type u} [Group F] [TopologicalSpace F]

set_option linter.checkUnivs false in
/-- The domain of the comparison consists of rows matched to the intended
global construction. A use at a particular row must establish membership. -/
abbrev CriticalDomain (L : LocalSystem.{u,v,w,i,g,r,o,a} F) :=
  ∀ {H : Index (Quadratic F)} (P : CriticalSite L H),
    P.Row.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} → Prop

namespace CriticalDomain
variable {L : LocalSystem.{u,v,w,i,g,r,o,a} F}
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)

/-- Keep both later comparison predicates independent. -/
def comparisons (late spectral : Index (Quadratic F) → Prop) : Comparisons F where
  restricted H := ∀ (P : CriticalSite L H) (E : P.Row), 𝒜 P E →
    E.Restricted.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q}
  late := late
  spectral := spectral

/-- Exact boundary with the global comparison. Only the proper and
strictly smaller inputs are made available to the producer of the pairs. -/
def Sources (spectral : Index (Quadratic F) → Prop) (N : ℕ) : Prop :=
  ∀ (H : Index (Quadratic F)), H.degree = N →
  ∀ (P : CriticalSite L H) (E : P.Row), 𝒜 P E →
    E.simple.Assembled → E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
    P.place.CriticalDegree E.setting E.simple → P.Lower spectral →
    E.Products.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁}

end CriticalDomain

/-- Specialize the two global comparisons before the tempered stage, for
every group of the given degree in one local system. -/
def CriticalStepStatement : Prop :=
  CriticalPairsStatement.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,0,0,M,J,0,0,Z,T,Q,U₁,V₁} →
  CriticalLabelsStatement.{I} → CriticalReadoutStatement.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,U₁,V₁} →
  CriticalComponentsStatement.{U₁,V₁,I} → ComponentSignsStatement.{U₁,V₁,I} →
  TorusEllipticStatement.{I} → CriticalDegreeStatement.{u,v,w,i,g,r,o,a,I,K,B,O} →
  ∀ {F : Type u} [Group F] [TopologicalSpace F] (L : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)
    (late spectral : Index (Quadratic F) → Prop) (H₀ : Index (Quadratic F)),
    𝒜.Sources.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁}
      spectral H₀.degree →
    let C := 𝒜.comparisons.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q}
      late spectral
    ∀ H, H.degree = H₀.degree → (L.componentClaims C).Below H → C.restricted H

end Langlands.Endoscopy.Tempered
