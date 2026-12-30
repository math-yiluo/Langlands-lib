import Langlands.Stabilization.Descent.NonstandardInduction

/-! # Direct products in the nonstandard unipotent comparison -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Function
open scoped Local Classical GroupScheme.Lie.FieldLie

universe u

variable {F : Type} [Field F] [NumberField F] {v : Place F} {V : Finset (Place F)}

namespace DirectProduct

/-- Product coordinates on a local Lie algebra and the external product of tests. -/
structure Outer (A B P : LocalPin v) where
  coord : P.lie ≃ₗ[Geometric.AtPlace F v] (A.lie × B.lie)
  test : tests A → tests B → tests P
  eval : ∀ f g X, (test f g).val X = f.val (coord X).1 * g.val (coord X).2

variable {A B P : LocalPin v} {a : AmbientHaar A} {b : AmbientHaar B} {p : AmbientHaar P}

/-- The rational orbits are indexed by pairs, with a single measure factor. -/
def Splits (m : Outer A B P) {X Y Z} (r : Family a X) (s : Family b Y) (t : Family p Z)
    (c : ℂ) : Prop :=
  ∃ e : Fin t.n ≃ Fin r.n × Fin s.n, ∀ i f g,
    (t.orbit i).value (m.test f g) =
      c * ((r.orbit (e i).1).value f * (s.orbit (e i).2).value g)

variable {P₁ P₂ P₃ : Pins V} {G₁ G₂ G₃ : Pinned F}
  {U₁ : Ordinary.{u} G₁ V} {U₂ : Ordinary.{u} G₂ V} {U₃ : Ordinary.{u} G₃ V}

abbrev Pair (P₁ P₂ P₃ : Pins V) := ∀ v, Outer (P₁ v) (P₂ v) (P₃ v)

def join (m : Pair P₁ P₂ P₃) (f : TestFamily P₁) (g : TestFamily P₂) : TestFamily P₃ :=
  fun v => (m v).test (f v) (g v)

/-- Multiplicativity on one side, in the given Haar coordinates. -/
def Multiplicative (m : Pair P₁ P₂ P₃) (C₁ : Chart U₁ P₁) (C₂ : Chart U₂ P₂) (C₃ : Chart U₃ P₃)
    (a₁ : Measures P₁) (a₂ : Measures P₂) (a₃ : Measures P₃) : Prop :=
  ∀ H₁ H₂ H₃, C₁.Represents a₁ H₁ → C₂.Represents a₂ H₂ → C₃.Represents a₃ H₃ →
    ∀ f g, H₃ (join m f g) = H₁ f * H₂ g

end DirectProduct

open DirectProduct

variable {G₁ G₂ G₃ H₁ H₂ H₃ : Pinned F}
  {T₁ : Triple G₁ H₁} {T₂ : Triple G₂ H₂} {T₃ : Triple G₃ H₃}

namespace Presentation

/-- Measured product data. The same scalar accounts for the two measures in a row. -/
structure Product (R : Presentation.{u} T₁ V) (S : Presentation.{u} T₂ V)
    (W : Presentation.{u} T₃ V) where
  src : Pair R.P S.P W.P
  tgt : Pair R.Q S.Q W.Q
  rows : ∀ v (t : Row (W.D.triple v) (W.D.dg v) (W.D.dh v)),
    ∃ (r : Row (R.D.triple v) (R.D.dg v) (R.D.dh v))
      (s : Row (S.D.triple v) (S.D.dg v) (S.D.dh v)) (c : ℂ),
      DirectProduct.Splits (src v) r.left s.left t.left c ∧
      DirectProduct.Splits (tgt v) r.right s.right t.right c
  first : Multiplicative src R.C S.C W.C R.D.dg S.D.dg W.D.dg
  second : Multiplicative tgt R.E S.E W.E R.D.dh S.D.dh W.D.dh

variable {R : Presentation.{u} T₁ V} {S : Presentation.{u} T₂ V} {W : Presentation.{u} T₃ V}

/-- Only the target test spaces need topologies. The continuity on the first side
is that of its one-place slices pulled back along the inverse stable transfer. -/
def Product.Regular (m : Product R S W) : Prop :=
  (∀ H, W.C.Represents W.D.dg H → FiniteSlices W.D.first H) ∧
  ∀ v, ∃ τ : TopologicalSpace ↥(tests (W.Q v)),
    letI : TopologicalSpace ↥(tests (W.Q v)) := τ
    Dense (↑(Submodule.span ℂ {t : tests (W.Q v) | ∃ f g, t = (m.tgt v).test f g}) :
      Set ↥(tests (W.Q v))) ∧
    (∀ H, W.E.Represents W.D.dh H → ∀ g,
      Continuous fun t : tests (W.Q v) => H (update g v t)) ∧
    ∀ H, W.C.Represents W.D.dg H → ∀ f e, (W.D.data v).Identifies e →
      ∀ d : Module.Dual ℂ (W.D.data v).left.Q,
        (∀ t, H (update f v t) = d ((W.D.data v).left.classOf t)) →
        Continuous fun t : tests (W.Q v) => d (e.symm ((W.D.data v).right.classOf t))

end Presentation

/-- The product reduction in MW VI.5.6, including the extension from
external products to all matching tests. -/
def NonstandardDirectProductStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F))
    (G₁ G₂ G₃ H₁ H₂ H₃ : Pinned F) (T₁ : Triple G₁ H₁) (T₂ : Triple G₂ H₂) (T₃ : Triple G₃ H₃)
    (R : Presentation.{u} T₁ V) (S : Presentation.{u} T₂ V) (W : Presentation.{u} T₃ V)
    (m : R.Product S W),
    (∀ f g h k, R.D.matching f h → S.D.matching g k →
      W.D.matching (join m.src f g) (join m.tgt h k)) ∧
    (R.D.Correspond R.C R.E → S.D.Correspond S.C S.E → m.Regular → W.Conclusion)

end Langlands.Stabilization.Descent.Nonstandard
