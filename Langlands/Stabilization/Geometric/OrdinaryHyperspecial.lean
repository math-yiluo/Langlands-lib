import Langlands.Stabilization.Geometric.OrdinaryStableRows
import Langlands.Stabilization.Geometric.HyperspecialIndependence

/-! # Common elliptic data for two choices of hyperspecial subgroups -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]

/-- Ordinary data at a setting containing both exceptional sets. The
closure and elliptic hypotheses are those of the level induction. -/
structure LargeSetting (x : GeometricSetting F) where
  A : OrdinaryFamily F
  inputs : A.Inputs
  member : x ∈ A.settings
  U : A.Solution
  D : U.Levels
  R : D.StableLevels
  Q : Set ↥A.settings
  included : (⟨x, member⟩ : ↥A.settings) ∈ Q
  localInputs : ∀ i ∈ Q, R.LocalInputs i
  closed : ∀ i ∈ Q, ∀ e, let n := (A.system U.a).next i e
    n ∈ Q ∧ D.Products n ∧ D.GlobalOne n
  good : R.Vram ⟨x, member⟩ ∪ R.Vfund ⟨x, member⟩ ⊆ x.V
  products : D.Products ⟨x, member⟩
  global : D.GlobalOne ⟨x, member⟩
  factors : OrdinaryFamily.Solution.Levels.StableLevels.StableFactors (D := D) ⟨x, member⟩

namespace LargeSetting

variable {x : GeometricSetting F} (A : LargeSetting x)

abbrev i : ↥A.A.settings := ⟨x, A.member⟩

abbrev C : CoefficientFamilies.{0,0,0,0} x.D := (A.U.problem A.i).C

end LargeSetting

namespace UnramifiedLeviSystem

/-- The common labels for a part indexed by `ι`. The full group has label
`none`. `res` is the restriction with the induced stable domain mask.
The elliptic coefficients at the enlarged set precede restriction. -/
structure EllipticTable (X : UnramifiedLeviSystem.{0,0,0}) (ι Λ : Type) where
  pair : Option Λ → X.Pair
  ratio : Λ → ℂ
  cls : ι → ∀ j, Finset (X.stable (pair j))
  full : ι → X.stable (pair none) → ℂ
  ν : Λ → Type
  res : ι → ∀ j, ν j →₀ ℂ
  sub : ∀ j, ν j → X.stable (pair (some j)) → ℂ

namespace EllipticTable

variable {X : UnramifiedLeviSystem.{0,0,0}} {ι Λ : Type} (P : X.EllipticTable ι Λ)

def weight : Option Λ → ℂ
  | none => 1
  | some j => P.ratio j

/-- Apply the adjoint restriction to the elliptic coefficients at `S`. -/
def bS (a : ι) : ∀ j, X.stable (P.pair j) → ℂ
  | none => P.full a
  | some j => fun l => ∑ n ∈ (P.res a j).support, P.res a j n * P.sub j n l

variable {S : Finset (Place F)} {B : CoefficientCase.{0,0,0,0} F}

/-- A common finite set of bounded classes contains every contributing
product. Both factors in each summand are identified separately. -/
structure BoundedRow (Y : B.Enlargement S) (q : B.G.toMultipleGroup.IsQuasiSplit)
    (δ : B.D.ΔE) (s : Y.I.Stable → ℂ) {α : Type} (cls : Finset α)
    (b u : α → ℂ) where
  index : α ↪ Y.I.Stable
  domain : ∀ l ∈ cls, index l ∈ Y.I.stableEllipticClasses Y.C
  support : ∀ l ∈ Y.I.stableEllipticClasses Y.C,
    Y.C.bEll q (Y.I.productE δ l) * s l ≠ 0 → l ∈ cls.map index
  coeff : ∀ l ∈ cls, Y.C.bEll q (Y.I.productE δ (index l)) = b l
  value : ∀ l ∈ cls, s (index l) = u l

variable {L : OrbitalLevis B}

def masked (L : OrbitalLevis B) (j : L.Index) (δ : B.D.ΔE) (n : (L.levi j).M.D.ΔE) : ℂ :=
  if δ ∈ L.Δ then (L.levi j).resΔ δ n else 0

/-- Realization of the table for one hyperspecial family. On the full
group the unit is identified with (8.1), and the trivial datum has just
the identity extension. On proper Levis the values are those of §8. -/
structure Realization (t : ∀ p, X.endo p → ℂ) (Y : L.Level S) (W : L.WeylOrders)
    (q : B.G.toMultipleGroup.IsQuasiSplit)
    (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (sM : ∀ j, (Y.sub j).I.Stable → ℂ) (δ : ι → B.D.ΔE) where
  quasi : X.QuasiSplit (P.pair none)
  unram : X.Unramified (P.pair none)
  unique : ∀ e : X.Ext _ (X.trivial _ quasi), e = X.self _ quasi
  unit : ∀ a, BoundedRow Y.full q (δ a) (Y.full.I.stableUnramifiedOrbital Y.unit)
    (P.cls a none) (P.full a) (fun l => t _ (X.stableIncl _ l))
  levi : Λ ≃ L.Index
  ratio : ∀ j, W.ratio (levi j) = P.ratio j
  basis : ∀ j, P.ν j ↪ (L.levi (levi j)).M.D.ΔE
  support : ∀ a j, Function.support (masked L (levi j) (δ a)) ⊆
    ↑((P.res a j).support.map (basis j))
  restriction : ∀ a j n, masked L (levi j) (δ a) (basis j n) = P.res a j n
  proper : ∀ a j, ∀ n ∈ (P.res a j).support,
    BoundedRow (Y.sub (levi j)) (hM (levi j)) (basis j n) (sM (levi j))
      (P.cls a (some j)) (P.sub j n) ((X.withTransferred t).stableFunction (P.pair (some j)))

end EllipticTable

end UnramifiedLeviSystem

namespace LargeSetting

variable {x : GeometricSetting F} (A : LargeSetting x)
    {X : UnramifiedLeviSystem.{0,0,0}} {ι Λ : Type}

def Fits (q : x.G.toMultipleGroup.IsQuasiSplit) (p : x.ζ.Part x.V) (d : ι → x.D.delta p)
    {S : Finset (Place F)} (h : x.V ⊆ S) (P : X.EllipticTable ι Λ) (t : ∀ r, X.endo r → ℂ) :
    Prop :=
  Nonempty (P.Realization t (A.D.X A.i S h) (A.D.W A.i) q (A.R.quasi A.i q)
    (A.R.sM A.i S h) fun a => ⟨p, d a⟩)

/-- The two coefficient premises of hyperspecial independence for one
family at a common sufficiently large set. -/
def Expansion (q : x.G.toMultipleGroup.IsQuasiSplit) (p : x.ζ.Part x.V) : Prop :=
  (∀ d : x.D.delta p, (⟨p,d⟩ : x.D.ΔE) ∉ x.D.Δ → A.C.residualCoordinates .orbital p d = 0) ∧
  ∀ᶠ S in atTop, ∀ h : x.V ⊆ S, ∀ {ι Λ : Type} [Fintype Λ] (d : ι → x.D.delta p)
    {X : UnramifiedLeviSystem.{0,0,0}} (P : X.EllipticTable ι Λ) (t : ∀ r, X.endo r → ℂ),
    A.Fits q p d h P t → ∀ a, A.C.residualCoordinates .orbital p (d a) =
      ∑ j, P.weight j * ∑ l ∈ P.cls a j, P.bS a j l * (X.withTransferred t).stableFunction (P.pair j) l

/-- The common enlarged levels need only be cofinal. Each gives the
transfer-factor and weighted-integral transport on bounded classes. -/
def Comparison : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {G : GlobalKGroup F}
      {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
      {T : GeometricTests ζ V} (D₁ D₂ : DistributionBasis ζ V T)
      (A : LargeSetting (F := F) ⟨G,Z,ζ,V,T,D₁⟩) (B : LargeSetting (F := F) ⟨G,Z,ζ,V,T,D₂⟩)
      (q : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part V)
      (e : {d : D₁.delta p // (⟨p,d⟩ : D₁.ΔE) ∈ D₁.Δ} ≃
        {d : D₂.delta p // (⟨p,d⟩ : D₂.ΔE) ∈ D₂.Δ}),
    (∀ d, (D₂.B p (e d).val).val = (D₁.B p d.val).val) →
    (∀ S₀ : Finset (Place F), ∃ S, S₀ ⊆ S ∧ ∃ h : V ⊆ S, ∃ (X : UnramifiedLeviSystem.{0,0,0})
      (t : ∀ r, X.endo r → ℂ) (E : X.Expansion) (E' : (X.withTransferred t).Expansion)
      (τ : ∀ r, E'.classes r ≃ E.classes r),
      (∀ r l k, E'.factor r l k = E.factor r l (τ r k)) ∧
      (∀ r k, E'.weighted r k = E.weighted r (τ r k)) ∧
      ∃ (Λ : Type) (_ : Fintype Λ)
        (P : X.EllipticTable {d : D₁.delta p // (⟨p,d⟩ : D₁.ΔE) ∈ D₁.Δ} Λ),
        A.Fits q p Subtype.val h P X.transferred ∧ B.Fits q p (fun d => (e d).val) h P t) →
    (A.C.invariantBlocks .orbital p - A.C.properSum .orbital p).val =
      (B.C.invariantBlocks .orbital p - B.C.properSum .orbital p).val

end LargeSetting

/-- From the ordinary level induction to the large-set hypotheses in the
comparison of hyperspecial choices, and the comparison at a common level. -/
def OrdinaryHyperspecialStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {x : GeometricSetting F}
    (A : LargeSetting x) (q : x.G.toMultipleGroup.IsQuasiSplit) (p : x.ζ.Part x.V),
    A.Expansion q p) ∧
  (HyperspecialIndependenceStatement.{0,0,0,0,0,0,0,0} → LargeSetting.Comparison)

end Langlands.Stabilization.Geometric
