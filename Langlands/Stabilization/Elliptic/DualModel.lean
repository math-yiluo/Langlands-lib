import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.GroupScheme.Reductive.RootDatumStatement
import Langlands.Endoscopy.Data.Out

/-! # Dual torus embeddings for the Galois form of an L-group -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Points of the complex dual torus, before taking Galois invariants. -/
abbrev TorusDualPoints (a : Choice F G) := Multiplicative (a.lattice K) →* ℂˣ

/-- Pullback on complex dual tori induced by a map of geometric tori. -/
def dualPullback {H : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G) (b : Choice F H)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ⟶
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus)
    (z : TorusDualPoints b) : TorusDualPoints a where
  toFun x := z (ofAdd (x.toAdd ≫ f))
  map_one' := by change z (ofAdd ((0 : a.lattice K) ≫ f)) = 1; simp
  map_mul' x y := by
    change z (ofAdd ((x.toAdd + y.toAdd) ≫ f)) = z (ofAdd _) * z (ofAdd _)
    rw [Preadditive.add_comp, ofAdd_add, map_mul]

/-- An algebraic root subgroup in the matrix realization, with its weight. -/
def IsDualRoot (a : Choice F G) (L : MatrixLGroup Γ)
    (j : TorusDualPoints a →* ComplexGL L.n) (x : a.lattice K) : Prop :=
  x ≠ 0 ∧ ∃ u : ℂ → ComplexGL L.n, Function.Injective u ∧
    (∀ r s, u (r + s) = u r * u s) ∧ (∀ r, u r ∈ L.dual) ∧
    (∀ i k, ∃ p : Polynomial ℂ, ∀ r, (u r).val i k = p.eval r) ∧
    ∀ z r, j z * u r * (j z)⁻¹ = u ((z (ofAdd x) : ℂ) * r)

/-- A maximal dual torus, with the roots of the matrix group identified with
geometric coroots, and the Galois action realized by lifts in the L-group. -/
def IsDualEmbedding (a : Choice F G) (L : MatrixLGroup Γ)
    (j : TorusDualPoints a →* ComplexGL L.n) : Prop :=
  Function.Injective j ∧ j.range ≤ L.dual ∧
  (∃ (p : ComplexGL L.n) (w : Fin L.n → a.lattice K), ∀ z,
    (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ))) ∧
  L.dual ⊓ Subgroup.centralizer (j.range : Set (ComplexGL L.n)) = j.range ∧
  (∃ h : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj G),
    haveI := h.isAffineHom
    ∃ (J : Type) (_ : Finite J) (P : RootDatum J
        (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus))
        (a.lattice K)),
      IsRootDatumOf ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P ∧
      P.IsReduced ∧ Set.range P.coroot = {x | IsDualRoot a L j x}) ∧
  ∀ σ : Γ, ∃ g : ComplexGL L.n, (g, σ) ∈ L.group ∧
    ∀ z, g * j z * g⁻¹ = j (z.comp
      (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative)

/-- Coherent choices of canonical conjugacy classes of dual embeddings.
The normalizer comparisons in particular identify the Weyl actions. -/
structure DualModel (F : Type) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (L : MatrixLGroup Gal(AlgebraicClosure F/F)) where
  closed : IsClosed (L.group : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F)))
  section_exists : ∃ s : Gal(AlgebraicClosure F/F) →* ComplexGL L.n,
    Continuous s ∧ ∀ σ, (s σ, σ) ∈ L.group
  algebraic : L.Algebraic
  reductive : ∀ N : Subgroup L.dual, N.Normal →
    (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥
  embed : ∀ a : Choice F G, TorusDualPoints a →* ComplexGL L.n
  isDual : ∀ a, IsDualEmbedding a L (embed a)
  compare : ∀ (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj b.torus),
    (∃ g, a.IsConjugationComparison (AlgebraicClosure F) b g e) ↔
      ∃ x ∈ L.dual, ∀ z, x * embed b z * x⁻¹ = embed a (dualPullback a b e.hom z)

/-- Existence of a matrix realization with coherent dual torus embeddings. -/
def DualModelStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → ∃ L : MatrixLGroup Gal(AlgebraicClosure F/F), Nonempty (DualModel F G L)

end Langlands.Stabilization.Elliptic
