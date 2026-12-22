import Langlands.Stabilization.Geometric.LeviRearrangement

/-! # Rearrangement of the proper auxiliary expansions in (10.8) -/

noncomputable section

universe u v w r s

namespace Langlands.Stabilization.Geometric

/-- Finite indexing of the elliptic contributions at fixed places. `E` indexes
proper elliptic groups. `Prime e` indexes their proper Levis, and `Star` the
proper Levis of the quasi-split form. The family `Index` of stable indices may
be infinite. -/
structure LeviExtensionSum (E : Type u) where
  Prime : E → Type v
  finitePrime : ∀ e, Finite (Prime e)
  primeRatio : ∀ e, Prime e → ℂ
  Star : Type v
  finiteStar : Finite Star
  ratio : Star → ℂ
  Datum : Star → Type w
  finiteDatum : ∀ R, Finite (Datum R)
  weight : ∀ R, Datum R → ℂ
  Extension : ∀ R, Datum R → Type w
  finiteExtension : ∀ R d, Finite (Extension R d)
  extensionWeight : ∀ R d, Extension R d → ℂ
  Index : ∀ R, Datum R → Type r
  coeff : ∀ R d, Index R d → ℂ
  value : ∀ R d, Extension R d → Index R d → ℂ

namespace LeviExtensionSum

variable {E : Type u} (D : LeviExtensionSum.{u,v,w,r} E)

/-- Labels on the group side of Lemma 10.2. -/
abbrev Left := Σ e, D.Prime e

/-- Labels on the extension side, retaining the extension itself. -/
abbrev Right := Σ R, Σ d, D.Extension R d

/-- Stable auxiliary sum for one pair, in coordinates on the right. -/
def auxiliary (x : D.Right) : ℂ :=
  ∑ᶠ i, D.coeff x.1 x.2.1 i * D.value x.1 x.2.1 x.2.2 i

/-- The weighted extension value `B` of (10.8). -/
def B (R : D.Star) (d : D.Datum R) (i : D.Index R d) : ℂ :=
  ∑ᶠ t, D.extensionWeight R d t * D.value R d t i

/-- Sum against the stable coefficients with all datum weights for one Levi. -/
def aggregate (R : D.Star) (V : ∀ d, D.Index R d → ℂ) : ℂ :=
  ∑ᶠ d, D.weight R d * ∑ᶠ i, D.coeff R d i * V d i

/-- Transport of labels and individual weights within the orbits of elliptic
pairs. `s` is the common value of the stable auxiliary sum on the pair class. -/
structure PairClasses (ι : E → ℂ) (S : ∀ e, D.Prime e → ℂ) where
  P : Type s
  X : P → LeviPairOrbit.{s}
  left : D.Left → P
  right : D.Right → P
  leftLabels : OrbitLabels left (fun p => (X p).Left)
  rightLabels : OrbitLabels right (fun p => (X p).Right)
  groupWeight : ∀ x, ι x.1 = (X (left x)).groupCoefficient
  primeWeyl : ∀ x, D.primeRatio x.1 x.2 = (X (left x)).prime.ratio
  starWeyl : ∀ x, D.ratio x.1 = (X (right x)).ambient.ratio
  leviWeight : ∀ x, D.weight x.1 x.2.1 = (X (right x)).leviCoefficient
  extension : ∀ x, D.extensionWeight x.1 x.2.1 x.2.2 = (X (right x)).extensionCoefficient
  s : P → ℂ
  leftValue : ∀ x, S x.1 x.2 = s (left x)
  rightValue : ∀ x, D.auxiliary x = s (right x)

/-- On one test only finitely many stable summands at a fixed extension contribute. -/
def Supported : Prop :=
  ∀ R d t, (Function.support fun i => D.coeff R d i * D.value R d t i).Finite

end LeviExtensionSum

/-- From the auxiliary expansions on the proper endoscopic groups to the
extension sum (10.8), with finiteness after combining extensions. -/
def LeviExtensionSumStatement : Prop :=
  ∀ {E : Type u} [Finite E] (D : LeviExtensionSum.{u,v,w,r} E) (ι gap : E → ℂ)
    (S : ∀ e, D.Prime e → ℂ),
    D.Supported → Nonempty (D.PairClasses.{u,v,w,r,s} ι S) →
    (∀ e, gap e = ∑ᶠ j, D.primeRatio e j * S e j) →
    (∀ R d, (Function.support fun i => D.coeff R d i * D.B R d i).Finite) ∧
    (∑ᶠ e, ι e * gap e) = ∑ᶠ R, D.ratio R * D.aggregate R (D.B R)

end Langlands.Stabilization.Geometric
