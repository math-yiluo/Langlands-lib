import Langlands.Stabilization.Local.WeightedCharacters.PlaceTransfer
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal

/-! # Semi-global stable and endoscopic weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Classical Finset
open scoped TensorProduct

universe u v w k r i b t x a e

/-- One local Levi, with the stable weighted characters of its translates
and transfer on the orbital quotients. -/
structure LocalCharacter (V : Type w) [Group V] [TopologicalSpace V] (Y : Type b) where
  C : CentreTranslates V
  Ω : Type i
  [ord : PartialOrder Ω]
  [finite : Fintype Ω]
  R : Spectrum.{u,v,w,r,i} V Ω
  J : Y → ∀ g, (R.B g).Test →ₗ[ℂ] ℂ
  top : ↥C.S → Ω
  A : Tests.{u,v}
  tr : ∀ t, TransferLift A (R.B (top t)) (R.SB (top t)) (R.ordinary.proj (top t))

attribute [instance] LocalCharacter.ord LocalCharacter.finite

namespace LocalCharacter
variable {V : Type w} [Group V] [TopologicalSpace V] {Y : Type b}
  (B : LocalCharacter.{u,v,w,r,i,b} V Y)

abbrev target (t : ↥B.C.S) := B.R.SB (B.top t)

def transfer (t : ↥B.C.S) := (B.R.ordinary.proj (B.top t)).comp (B.tr t).lift

def stable (y : Y) (t : ↥B.C.S) :=
  B.R.ordinary.stable (B.R.maps.invariant (B.J y)) (B.top t)

def value (f : B.A.Q) (y : Y) (t : ↥B.C.S) := B.stable y t (B.transfer t f)

def endoscopic (f : B.A.Q) (y : Y) := B.C.sum (B.value f y)

end LocalCharacter

variable {W : Type k} [Group W] [TopologicalSpace W]
  {ι : Type t} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
  {Λ : ι → Type x} [∀ v, Fintype (Λ v)] {Y : ι → Type b}

/-- The support for one local Levi tuple inside the full global support.
The bottom and the retained upper data are unchanged. -/
structure PlaceSlice (P : CentreTranslates W) (L : ∀ v, CentreTranslates (V v)) where
  Q : CentreTranslates W
  X : PlaceTransfer Q L
  parent : ↥Q.S ↪ ↥P.S
  bottom : Q.M = P.M
  upper : ∀ s, Q.G s = P.G (parent s)

/-- Constant terms on both sides of globally normalized transfer, indexed
by the tuples with nonzero real splitting determinant. -/
structure PlaceCharacter (W : Type k) [Group W] [TopologicalSpace W]
    (V : ι → Type w) [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    (Y : ι → Type b) (δ : (∀ v, Λ v) → ℝ) where
  P : CentreTranslates W
  A : Tests.{u,v}
  B : ↥P.S → Tests.{u,v}
  rows : ∀ s, Matching A (B s)
  transfer : ∀ s, A.Q →ₗ[ℂ] (B s).Q
  isTransfer : ∀ s, (rows s).IsTransfer (transfer s)
  localAt : ∀ v, Λ v → LocalCharacter.{u,v,w,r,i,b} (V v) (Y v)
  slice : ∀ l : {l // δ l ≠ 0}, PlaceSlice P (fun v => (localAt v (l.val v)).C)
  constant : ∀ l : {l // δ l ≠ 0}, A.Q →ₗ[ℂ] ⨂[ℂ] v, (localAt v (l.val v)).A.Q
  restrict : ∀ l, ∀ s : ↥(slice l).Q.S, (B ((slice l).parent s)).Q →ₗ[ℂ]
    ⨂[ℂ] v, ((localAt v (l.val v)).target ((slice l).X.project s v)).Q

namespace PlaceCharacter
variable {δ : (∀ v, Λ v) → ℝ} (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y δ) {H : Type a} [MeasurableSpace H]
  (μ : Measure H) (height : H → ∀ v, Y v)

abbrev Input := ∀ v l, (D.localAt v l).A.Q

def Factors (f : D.A.Q) (x : D.Input) : Prop :=
  ∀ l, D.constant l f = PiTensorProduct.tprod ℂ (fun v => x v (l.val v))

def Compatible (f : D.A.Q) : Prop :=
  ∀ l s, D.restrict l s (D.transfer ((D.slice l).parent s) f) =
    PiTensorProduct.map (fun v => (D.localAt v (l.val v)).transfer
      ((D.slice l).X.project s v)) (D.constant l f)

def term (l : {l // δ l ≠ 0}) (s : ↥(D.slice l).Q.S)
    (q : ∀ j, (D.B j).Q) (h : H) : ℂ :=
  SemiGlobal.evaluate (fun v => (D.localAt v (l.val v)).stable (height h v)
    ((D.slice l).X.project s v)) (D.restrict l s (q ((D.slice l).parent s)))

/-- X.4.7 (1) on the component `j` of a family of stable classes. -/
def stable (j : ↥D.P.S) (q : ∀ j, (D.B j).Q) :=
  ∑ l : {l // δ l ≠ 0}, ∑ s ∈ univ.filter (fun s => (D.slice l).parent s = j),
    (D.slice l).X.e (δ l.val) s * ∫ h, D.term height l s q h ∂μ

def transferred (f : D.A.Q) (j : ↥D.P.S) := D.stable μ height j (fun s => D.transfer s f)

def endoscopic (f : D.A.Q) := D.P.sum (D.transferred μ height f)

def Converges (f : D.A.Q) : Prop :=
  ∀ l s, Integrable (D.term height l s (fun j => D.transfer j f)) μ

def split (x : D.Input) := ∑ l : ∀ v, Λ v, (δ l : ℂ) * ∫ h,
  ∏ v, (D.localAt v (l v)).endoscopic (x v (l v)) (height h v) ∂μ

end PlaceCharacter

/-- X.4.7 (1)–(2) after fixing the relative real spaces. Apply with
`δ = PlaceSpaces.d P g` and the local elliptic bottom Levis. -/
def PlaceCharacterStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W]
    {ι : Type t} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    {Λ : ι → Type x} [∀ v, Fintype (Λ v)] {Y : ι → Type b} {δ : (∀ v, Λ v) → ℝ}
    (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y δ) {H : Type a} [MeasurableSpace H]
    (μ : Measure H) (height : H → ∀ v, Y v),
    (∀ j q q', q j = q' j → D.stable μ height j q = D.stable μ height j q') ∧
    ((∀ f, D.Converges μ height f) → (∀ j, IsLinearMap ℂ
      (fun f => D.transferred μ height f j)) ∧ IsLinearMap ℂ (D.endoscopic μ height)) ∧
    ∀ (f : D.A.Q) (x : D.Input), D.Factors f x → D.Compatible f → D.Converges μ height f →
      (∀ l, δ l ≠ 0 → Integrable (fun h => ∏ v,
        (D.localAt v (l v)).endoscopic (x v (l v)) (height h v)) μ) ∧
      D.endoscopic μ height f = D.split μ height x ∧
      ∀ j : ↥D.P.S, j.val = 1 → (D.P.G j).weight D.P.M = 1 →
        D.transferred μ height f j = D.split μ height x -
          ∑ s ∈ univ.erase j, (D.P.G s).weight D.P.M * D.transferred μ height f s

end Langlands.Stabilization.Local.WeightedCharacters
