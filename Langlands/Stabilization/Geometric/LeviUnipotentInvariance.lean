import Langlands.Stabilization.Geometric.LeviInnerDifferences
import Langlands.Stabilization.Geometric.LeviUnipotentSupport
import Langlands.Stabilization.Geometric.Descent.UnipotentDistributions

/-! # Descent on germs modulo conjugation at the unipotent set -/

noncomputable section
open Langlands.Global
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction

namespace GeometricTests

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)} {ζ : Z.Character} (T : GeometricTests ζ V)

/-- Relations that are sums of smooth conjugation differences on each component. -/
def smoothRelations : Submodule ℂ T.space where
  carrier := {f | ∀ j, (fun x => f.val ⟨j,x⟩) ∈ T.innerDifferences j}
  zero_mem' := fun j => (T.innerDifferences j).zero_mem
  add_mem' := fun {_ _} hf hg j => (T.innerDifferences j).add_mem (hf j) (hg j)
  smul_mem' := fun a _ hf j => (T.innerDifferences j).smul_mem a (hf j)

/-- Differences of tests conjugate on every selected component, with
independent conjugators and no condition on the other components. -/
def conjugatePairs (t : Set (G.Indices V)) : Submodule ℂ T.space :=
  Submodule.span ℂ {b | ∃ f f' : T.space, b = f' - f ∧
    ∀ j ∈ t, ∃ g : Z.domain V j, ∀ x, f'.val ⟨j,x⟩ = f.val ⟨j,g⁻¹ * x * g⟩}

end GeometricTests

/-- The same finite set of orbital classes controls induction of the
entire unipotent space. The constant term descends to a map from germs
modulo conjugate pairs to Levi tests modulo smooth inner relations and
the common kernel of the unipotent forms. -/
def LeviUnipotentInvarianceStatement : Prop :=
  UnipotentRadicalProductStatement.{u} → LeviConstantSupportStatement.{u,v,w,r} →
  LeviConstantIncidenceStatement.{u,v,w,r} → LeviUnipotentSupportStatement.{u,v,w,r} →
  ParabolicDistributionStatement.{u,u} → HeckeCompactTypeStatement.{u} →
  LeviConstantInvariantStatement.{u,v,w,r} → LeviSliceRegularStatement.{u,v,w,r} →
  RegularConjugationStatement.{u} → LeviInnerDifferencesStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (H : ArchCompact A.Z A.V) (s : Set I.M.G.Index) (C : A.T.space →ₗ[ℂ] I.M.T.space),
    let l := fun i => A.G.indices A.V (I.embedding.index i)
    D.RepresentsOn h s C → A.G.UnipotentRepresentatives A.V →
    (∀ i ∈ s, H.ContainsProjection (l i) (D.K i)) →
    A.T.space ≤ (hecke A.ζ A.V A.T.arch A.T.center_mem H).space →
    let O := {c : A.ζ.OrbitalClass A.V | ∃ j ∈ l '' s,
      A.Z.HasSemisimpleClass (A.Z.domain A.V) c.val (A.Z.orbit (A.Z.domain A.V) j 1)}
    let N := Submodule.span ℂ {f : A.T.space | Disjoint (A.T.support f) (⋃₀ (Subtype.val '' O))}
    let P := A.T.conjugatePairs (l '' s)
    let M := I.M.D.Dunip.dualCoannihilator
    let R := I.M.T.smoothRelations
    O.Finite ∧ N ≤ M.comap C ∧ P ≤ R.comap C ∧
    (∃! L : (A.T.space ⧸ (N ⊔ P)) →ₗ[ℂ] (I.M.T.space ⧸ (M ⊔ R)),
      ∀ f, L ((N ⊔ P).mkQ f) = (M ⊔ R).mkQ (C f)) ∧
    ∀ d ∈ I.M.D.Dunip, R ≤ LinearMap.ker d → ∀ f f', f' - f ∈ N ⊔ P → d (C f') = d (C f)

end Langlands.Stabilization.Geometric
