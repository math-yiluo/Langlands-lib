import Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacter
import Langlands.Stabilization.Local.WeightedCharacters.NonrelevantDescent
import Langlands.Stabilization.Descent.AuxiliaryDescent

/-! # Vanishing for semi-global weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Descent Coefficient Endoscopy.SimultaneousTransfer MeasureTheory Classical Finset
open scoped TensorProduct

universe u v w k r i b t x a e y n

namespace LocalCharacter

variable {V : Type w} [Group V] [TopologicalSpace V] {Y : Type b}
  (B : LocalCharacter.{u,v,w,r,i,b} V Y)

def atHeight (h : Y) : Spectrum V B.Ω := { B.R with J := B.J h }

/-- Extend the supported maps by a chosen member of the support. -/
def choose (j : ↥B.C.S) (s : B.C.T ⧸ B.C.A) : ↥B.C.S :=
  if h : s ∈ B.C.S then ⟨s, h⟩ else j

def tests (h : Y) (j : ↥B.C.S) : NonrelevantTests B.C.T (B.atHeight h) where
  M := B.C.M
  centre := B.C.original
  A := B.C.A
  upper := B.C.S
  G s := B.C.G (B.choose j s)
  source := B.A
  top s := B.top (B.choose j s)
  ambient s := B.tr (B.choose j s)

/-- Elliptic reduction and stable descent with the auxiliary twists of X.4.4(ii). -/
def NonrelevantInduction (f : B.A.Q) (h : Y) : Prop :=
  ∀ j : ↥B.C.S, ∃ (E : Type e) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (q : ℕ)
    (blocks : Fin q → EllipticBlock.{u,v,w,r,i,e,y} (B.tests h j) E),
    (∀ d, (blocks d).Compatible.{u,v,w,r,i,e,y,n} f) ∧
    ∀ s ∈ (B.tests h j).upper, (B.tests h j).upperValue f s = ∑ d, (blocks d).term f s

end LocalCharacter

/-- Stable splitting on each fixed lift for a globally nonrelevant Levi datum.
The global transfer is taken before the local stable constant terms. -/
structure AuxiliaryCharacter {F : Type} [Field F] [NumberField F]
    {W : Type k} [Group W] [TopologicalSpace W] (s : LeviSeries F W)
    {ι : Type t} [Fintype ι] (V : ι → Type w) [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    (Y : ι → Type b) where
  A : Tests.{u,v}
  B : s.Fixed → Tests.{u,v}
  rows : ∀ j, Matching A (B j)
  transfer : ∀ j, A.Q →ₗ[ℂ] (B j).Q
  matching : ∀ j, (rows j).IsTransfer (transfer j)
  Ω : ι → Type i
  [ord : ∀ v, PartialOrder (Ω v)]
  [finite : ∀ v, Fintype (Ω v)]
  R : ∀ v, Spectrum.{u,v,w,r,i} (V v) (Ω v)
  J : ∀ v, Y v → ∀ g, ((R v).B g).Test →ₗ[ℂ] ℂ
  L : s.Fixed → Type
  [finiteL : ∀ j, Fintype (L j)]
  splitting : ∀ j, L j → StableSplitting
  top : ∀ j, L j → ∀ v, Ω v
  restrict : ∀ j l, (B j).Q →ₗ[ℂ] ⨂[ℂ] v, ((R v).SB (top j l v)).Q

attribute [instance] AuxiliaryCharacter.ord AuxiliaryCharacter.finite AuxiliaryCharacter.finiteL

namespace AuxiliaryCharacter

variable {F : Type} [Field F] [NumberField F] {W : Type k} [Group W] [TopologicalSpace W]
  {s : LeviSeries F W} [Fintype s.Fixed] {ι : Type t} [Fintype ι]
  {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)] {Y : ι → Type b}
  (D : AuxiliaryCharacter.{u,v,w,k,r,i,b,t} s V Y) {H : Type a} [MeasurableSpace H]
  (μ : Measure H) (height : H → ∀ v, Y v) (f : D.A.Q)

def localRow (j : s.Fixed) (l : D.L j) (v : ι) (y : Y v) :=
  (D.R v).ordinary.stable ((D.R v).maps.invariant (D.J v y)) (D.top j l v)

def term (j : s.Fixed) (l : D.L j) (h : H) :=
  SemiGlobal.evaluate (fun v => D.localRow j l v (height h v))
    (D.restrict j l (D.transfer j f))

def stable (j : s.Fixed) := ∑ l, (D.splitting j l).factor * ∫ h, D.term height f j l h ∂μ

def endoscopic := ∑ j : s.Fixed, (iLevi (s.D (s.project j)) s.E : ℂ) * D.stable μ height f j

/-- Match each nonzero summand of the height integrand with its parameter
and upper Levi family in the induction expansion of VI.6.10 (1). -/
def Realizes (h : H) (g : RegularExpansion s ι) : Prop :=
  ∃ e : s.Fixed ↪ g.P,
    (∀ z, z ∉ Set.range e → (g.p z).initial = 0) ∧
    ∀ j, let p := g.p (e j)
         p.D = s.D (s.project j) ∧
         ∃ a : ↥p.upper ↪ D.L j,
           (∀ l, l ∉ Set.range a → (D.splitting j l).factor * D.term height f j l h = 0) ∧
           ∀ Z, (D.splitting j (a Z)).factor = (p.outer Z.val).factor ∧
             ∃ q : ∀ v, ((D.R v).SB (D.top j (a Z) v)).Q,
               D.restrict j (a Z) (D.transfer j f) = PiTensorProduct.tprod ℂ q ∧
               ∀ v, p.induced v (Z.val v) = D.localRow j (a Z) v (height h v) (q v)

end AuxiliaryCharacter

/-- The two cases of the vanishing lemma of MW X.4.7, p. 1199. -/
def PlaceVanishingStatement : Prop :=
  (∀ {W : Type k} [Group W] [TopologicalSpace W]
    {ι : Type t} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    {Λ : ι → Type x} [∀ v, Fintype (Λ v)] {Y : ι → Type b} {δ : (∀ v, Λ v) → ℝ}
    (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y δ) {H : Type a} [MeasurableSpace H]
    (μ : Measure H) (height : H → ∀ v, Y v) (f : D.A.Q) (z : D.Input),
    D.Factors f z → D.Compatible f → D.Converges μ height f →
    (∃ v, ∀ l h, (D.localAt v l).NonrelevantInduction.{u,v,w,r,i,b,e,y,n} (z v l) (height h v)) →
    D.endoscopic μ height f = 0) ∧
  (AuxiliaryDescentStatement.{k,t} →
    ∀ {F : Type} [Field F] [NumberField F] {W : Type k} [Group W] [TopologicalSpace W]
      {s : LeviSeries F W} [Fintype s.Fixed] {ι : Type t} [Fintype ι] [DecidableEq ι]
      {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)] {Y : ι → Type b}
      (D : AuxiliaryCharacter.{u,v,w,k,r,i,b,t} s V Y) {H : Type a} [MeasurableSpace H]
      (μ : Measure H) (height : H → ∀ v, Y v) (f : D.A.Q),
      barredCentreOrder s.E ≠ 0 → (∀ j l, Integrable (D.term height f j l) μ) →
      (∀ᵐ h ∂μ, ∃ g : RegularExpansion s ι, D.Realizes height f h g ∧ ∀ l, g.Transfers l) →
      D.endoscopic μ height f = 0)

end Langlands.Stabilization.Local.WeightedCharacters
