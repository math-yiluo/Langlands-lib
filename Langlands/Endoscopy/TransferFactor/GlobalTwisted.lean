import Langlands.Endoscopy.TransferFactor.RootProductStatement
import Langlands.Endoscopy.TwistedTransferFactor.Absolute
import Langlands.Global.FiniteCompletionLocalField

/-! # Global twisted transfer factors and their cohomological data -/

noncomputable section
open Langlands.Global
namespace Langlands.Endoscopy.TransferFactor.Global.Twisted
open Principal SimultaneousTransfer TwistedTransferFactor

universe u w

/-- The three terms before choosing a sign convention, and the discriminant. -/
structure Values (X : Type u) where
  I : X → ℂˣ
  II : X → ℂˣ
  III : X → X → ℂˣ
  IV : X → ℂˣ

/-- Evaluate the corrected formula on ratios of the one-point terms. -/
def Values.relative {X : Type u} (r : Values X) (n : Convention) (x y : X) : ℂˣ :=
  n.product ⟨fun z => r.I z / r.I y, fun z => r.II z / r.II y, fun z => r.III z y⟩ x *
    (r.IV x / r.IV y)

variable (F : Type) [Field F] [NumberField F]

local instance completionVal (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v
local instance completionLocal (v : FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  FiniteCompletion.isNonarchimedeanLocalField v
local instance completionChar (v : FinitePlace F) : CharZero (FiniteCompletion F v) :=
  charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective

/-- `X` indexes adelic matches. The finite-place data are pulled back from each
local matching locus along the component map. -/
structure Family (X : Type u) where
  Y : FinitePlace F → Type w
  loc : ∀ v, X → Y v
  terms : ∀ v, RelativeTerms (FiniteCompletion F v) (Y v)
  disc : ∀ v, Y v → ℂˣ
  infinite : InfinitePlace F → Values X

variable {F} {X : Type u} (L : Family F X)

def Family.values : Places F → Values X
  | .inl v => L.infinite v
  | .inr v =>
    { I := fun x => ((L.terms v).splitting (L.loc v x)).value
      II := fun x => (L.terms v).II (L.loc v x)
      III := fun x y => (L.terms v).III (L.loc v x) (L.loc v y)
      IV := fun x => L.disc v (L.loc v x) }

/-- Raw relative factors, including the positive discriminant quotient. -/
def Family.ratio (n : Convention) (x y : X) : Places F → ℂˣ
  | .inl v => (L.infinite v).relative n x y
  | .inr v => (L.terms v).rawRelative n (L.disc v) (L.loc v x) (L.loc v y)

/-- Local absolute factors pulled back to the same matches. -/
def Family.Absolute (n : Convention) (Δ : Places F → X → ℂˣ) : Prop :=
  ∀ v x y, Δ v x / Δ v y = L.ratio n x y v

/-- One global orbit in the simplified expression of KS Lemma 4.3.A.
`component v` groups the places of the root field over `v`. -/
structure Orbit (F : Type) [Field F] [NumberField F] where
  K : Type
  [field : Field K]
  [number : NumberField K]
  [algebra : Algebra F K]
  typeTwo : Bool
  dualNorm : ℂˣ
  norm : Kˣ
  a : Kˣ
  regular : SimultaneousTransfer.rootArgument typeTwo dualNorm norm a ≠ 0
  χ : IdeleClasses K →ₜ* ℂˣ
  component : Places F → Ideles K →* ℂˣ
  decomposition : ∀ z, HasFiniteProduct (fun v => component v z) (χ (ideleClassMap K z))

attribute [instance] Orbit.field Orbit.number Orbit.algebra

def Orbit.argument (r : Orbit F) : r.Kˣ := Units.mk0 _ r.regular

def Orbit.value (r : Orbit F) (v : Places F) : ℂˣ :=
  r.component v (diagonalUnits r.K r.argument)

/-- Normalized absolute value of the ratio of the two determinant arguments. -/
def detAbs (d : Fˣ) : Places F → ℝ
  | .inl v => v (d : F) ^ v.mult
  | .inr v => NumberField.FinitePlace.equivHeightOneSpectrum.symm v (d : F)

/-- Two complexes and their pairing as in KS (C.2.2), or the local analogue. -/
structure Duality (Γ W : Type) [Group Γ] [Group W] where
  A : Type
  B : Type
  C : Type
  D : Type
  [gA : CommGroup A]
  [gB : CommGroup B]
  [gC : CommGroup C]
  [gD : CommGroup D]
  geom : TorusComplex Γ A B
  dual : TorusComplex W C D
  pairing : TorusComplex.Pairing geom dual

attribute [instance] Duality.gA Duality.gB Duality.gC Duality.gD

variable {Γ W : Type} [Group Γ] [Group W]

/-- A morphism and its dual, with adjointness on cycles. -/
structure Adjoint (P Q : Duality Γ W) where
  geo : P.geom.Map Q.geom
  alg : Q.dual.Map P.dual
  natural : TorusComplex.Natural geo alg P.pairing Q.pairing

/-- The two cycles to be paired, for example `obs(δ)` and `κ` in KS §§6.3, 7.2. -/
structure Classes (Γ W : Type) [Group Γ] [Group W] where
  P : Duality Γ W
  z : (Γ → P.A) × P.B
  k : (W → P.C) × P.D
  hz : P.geom.IsCycle z
  hk : P.dual.IsCycle k

def Classes.value (c : Classes Γ W) : ℂˣ := c.P.pairing.pair c.z c.k

/-- Restriction on both sides, allowing the local Galois and Weil groups and
the coefficient groups to differ from the global ones. -/
structure Restriction {U V : Type} [CommGroup U] [CommGroup V]
    (T : TorusComplex Γ U V) (P : Duality Γ W) where
  Γv : Type
  Wv : Type
  [gΓ : Group Γv]
  [gW : Group Wv]
  Q : Duality Γv Wv
  res : ((Γ → U) × V) →* ((Γv → Q.A) × Q.B)
  resDual : ((W → P.C) × P.D) →* ((Wv → Q.C) × Q.D)
  geometric : ∀ z, T.IsCycle z → Q.geom.IsCycle (res z)
  parameter : ∀ k, P.dual.IsCycle k → Q.dual.IsCycle (resDual k)

attribute [instance] Restriction.gΓ Restriction.gW

/-- Localize on adelic representatives before projecting modulo global points. -/
structure Localization (F : Type) [Field F] [NumberField F] (P : Duality Γ W) where
  U : Type
  V : Type
  [gU : CommGroup U]
  [gV : CommGroup V]
  adelic : TorusComplex Γ U V
  project : adelic.Map P.geom
  atPlace : Places F → Restriction adelic P

attribute [instance] Localization.gU Localization.gV

def Localization.localValue {P : Duality Γ W} (l : Localization F P) (v : Places F)
    (z : (Γ → l.U) × l.V) (k : (W → P.C) × P.D) : ℂˣ :=
  let t := l.atPlace v
  t.Q.pairing.pair (t.res z) (t.resDual k)

/-- Compatibility of global duality with localization on all cycles. -/
def Localization.Compatible {P : Duality Γ W} (l : Localization F P) : Prop :=
  ∀ z k, l.adelic.IsCycle z → P.dual.IsCycle k →
    HasFiniteProduct (fun v => l.localValue v z k) (P.pairing.pair (l.project.push z) k)

/-- A specified adelic lift of a cycle and the associated local evaluations. -/
structure Lift (c : Classes Γ W) (f : Places F → ℂˣ) where
  loc : Localization F c.P
  z : (Γ → loc.U) × loc.V
  hz : loc.adelic.IsCycle z
  projects : loc.project.push z = c.z
  components : ∀ v, f v = loc.localValue v z c.k

/-- The comparison of the maps (7.3.7) and (7.3.6). The two injections into
`middle` use the two separate factors in the source of (7.3.7). -/
structure Comparison (a b c : Classes Γ W) where
  middle : Duality Γ W
  left : Adjoint a.P middle
  right : Adjoint b.P middle
  quotient : Adjoint middle c.P
  cycle : middle.geom.IsCycle (left.geo.push a.z / right.geo.push b.z)
  geometric : ∃ u, c.z = quotient.geo.push (left.geo.push a.z / right.geo.push b.z) *
    c.P.geom.boundary u
  dualLeft : ∃ u, left.alg.push (quotient.alg.push c.k) = a.k * a.P.dual.boundary u
  dualRight : ∃ u, right.alg.push (quotient.alg.push c.k) = b.k * b.P.dual.boundary u

/-- A global norm match as in (7.3.1)–(7.3.2), with the toral data used for
its localizations. The splitting class is diagonal prior to projection. -/
structure Reference (L : Family F X) (W : Type) [Group W] where
  x : X
  obs : Classes (GaloisSide F) W
  splitting : Classes (GaloisSide F) W
  trivial : splitting.z = 1
  splitLift : Lift splitting (fun v => (L.values v).I x)
  Orbits : Type
  [finite : Fintype Orbits]
  orbit : Orbits → Orbit F
  roots : ∀ v, (L.values v).II x = ∏ i, (orbit i).value v
  det : Fˣ
  disc : ∀ v, ((L.values v).IV x : ℂ) = Real.sqrt (detAbs det v)

attribute [instance] Reference.finite

/-- The sign is relative to the pairing of KS (C.2.2). -/
def Reference.weight (a : Reference L W) : Convention → ℂˣ
  | .renormalized => a.obs.value
  | .prime => a.obs.value⁻¹

/-- Pair-dependent toral data of KS (7.3.4)–(7.3.7). -/
structure Relative (a b : Reference L W) where
  c : Classes (GaloisSide F) W
  lift : Lift c (fun v => (L.values v).III a.x b.x)
  comparison : Comparison a.obs b.obs c

/-- The adelic factor at an arbitrary adelic match relative to a global norm. -/
def deltaA (n : Convention) (a : Reference L W) (x : X) : ℂˣ :=
  (∏ᶠ v, L.ratio n x a.x v) * a.weight L n

end Langlands.Endoscopy.TransferFactor.Global.Twisted
