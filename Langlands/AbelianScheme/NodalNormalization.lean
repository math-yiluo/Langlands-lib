import Langlands.AbelianScheme.CurveAlbanese
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Normalizations of nodal curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A normalization of a curve `p : X ⟶ Spec k` whose singularities are nodes with rational
branches, presented as a pinching (Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.2,
Example 8; Ferrand, *Conducteur, descente et pincement*). It consists of

* finitely many smooth proper geometrically connected curves `C i` over `k`
  (`IsSmoothProperCurve`), with finite `k`-morphisms `ν i : C i ⟶ X`;
* finitely many nodes `e`, each with two rational branch points
  `point b e : Spec k ⟶ C (branch b e)` (`b : Bool`) having the same image in `X`, all
  `2 · numNodes` branch points being pairwise distinct points of `∐ᵢ C i`;

such that, for every open `U` of `X`, the sections of `𝒪_X` over `U` are exactly the families
of sections of the `𝒪_{C i}` over the preimages of `U` that take equal values at the two branch
points of every node lying in `U`: `𝒪_X` is the equalizer of
`ν_* 𝒪_{∐ C i} ⇉ ⊕_e (node e)_* k`. -/
structure NodalNormalization {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) where
  /-- The number of components of the normalization. -/
  numComponents : ℕ
  /-- The components of the normalization. -/
  C : Fin numComponents → Scheme.{u}
  /-- The structure morphisms of the components. -/
  c : ∀ i, C i ⟶ Spec (.of k)
  isSmoothProperCurve : ∀ i, IsSmoothProperCurve (c i)
  /-- The normalization morphisms. -/
  ν : ∀ i, C i ⟶ X
  ν_comp : ∀ i, ν i ≫ p = c i
  isFinite : ∀ i, IsFinite (ν i)
  /-- The number of nodes. -/
  numNodes : ℕ
  /-- The components containing the two branch points over each node. -/
  branch : Bool → Fin numNodes → Fin numComponents
  /-- The two rational branch points over each node. -/
  point : ∀ (b : Bool) (e : Fin numNodes), Spec (.of k) ⟶ C (branch b e)
  point_comp : ∀ b e, point b e ≫ c (branch b e) = 𝟙 _
  /-- The two branch points over a node have the same image in `X`. -/
  glue : ∀ e, point false e ≫ ν (branch false e) = point true e ≫ ν (branch true e)
  /-- The branch points are pairwise distinct points of the disjoint union of the components. -/
  injective_point : Function.Injective fun be : Bool × Fin numNodes ↦
    (⟨branch be.1 be.2, point be.1 be.2 default⟩ : Σ i, C i)
  /-- Distinct sections of `𝒪_X` over `U` have distinct pullbacks to the components. -/
  injective_app : ∀ U : X.Opens, Function.Injective fun (f : Γ(X, U)) (i : Fin numComponents) ↦
    (ν i).app U f
  /-- A family of sections of the `𝒪_{C i}` over the preimages of `U` with equal values at the
  two branch points of every node in `U` comes from a section of `𝒪_X` over `U`. -/
  exists_app_eq : ∀ (U : X.Opens) (g : ∀ i, Γ(C i, ν i ⁻¹ᵁ U)),
    (∀ (e : Fin numNodes) (h₀ : ⊤ ≤ point false e ⁻¹ᵁ ν (branch false e) ⁻¹ᵁ U)
        (h₁ : ⊤ ≤ point true e ⁻¹ᵁ ν (branch true e) ⁻¹ᵁ U),
        (point false e).appLE _ ⊤ h₀ (g (branch false e)) =
          (point true e).appLE _ ⊤ h₁ (g (branch true e))) →
      ∃ f : Γ(X, U), ∀ i, (ν i).app U f = g i

namespace NodalNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (D : NodalNormalization p)

/-- The base change `C i ×_k T ⟶ X ×_k T` of the normalization morphism `ν i` to a scheme `T`
over `k`. -/
def baseChange (i : Fin D.numComponents) (T : Over (Spec (.of k))) :
    pullback (D.c i) T.hom ⟶ pullback p T.hom :=
  pullback.map (D.c i) T.hom p T.hom (D.ν i) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, D.ν_comp]) (by simp)

/-- The base-changed normalization preserves the projection to the test scheme. -/
@[reassoc]
theorem baseChange_snd (j : Fin D.numComponents) (T : Over (Spec (.of k))) :
    D.baseChange j T ≫ pullback.snd p T.hom = pullback.snd (D.c j) T.hom := by
  simp [baseChange]

end NodalNormalization

end Langlands.AbelianScheme
