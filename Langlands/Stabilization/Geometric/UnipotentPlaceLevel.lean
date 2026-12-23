import Langlands.Stabilization.Geometric.UnipotentFlagComparison
import Langlands.Stabilization.Geometric.UnipotentInduction

/-! # A level at one additional place

Construct the identity parts and induction support from semisimple support.
Only elliptic unipotent *orbital* indices of the individual groups need
finite enumerations.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] OrbitalLevis.enumerate

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {L : OrbitalLevis A}

namespace OrbitalLevis.Level.IdentityParts

variable {X : L.Level S} (Q : X.IdentityParts p)

include Q in
theorem finite_domain (hp : A.ζ.IsUnipotentPart A.V p) (hf : A.D.ΓellUnip.Finite)
    (hs : ∀ i, (L.levi i).M.D.ΓellUnip.Finite) :
    {j | (⟨p,j⟩ : A.D.Γ) ∈ L.Γ}.Finite := by
  let supp (i : L.Index) (μ : (L.levi i).M.D.Γ) :=
    ((A.D.A p).repr ((L.levi i).indΓ μ p)).support
  have h : (⋃ i, ⋃ μ ∈ (L.levi i).M.D.ΓellUnip, (↑(supp i μ) : Set (A.D.gamma p))).Finite :=
    Set.finite_iUnion fun i => (hs i).biUnion fun μ _ => (supp i μ).finite_toSet
  refine ((hf.preimage (Function.Embedding.sigmaMk p).injective.injOn).union h).subset ?_
  intro j hj
  rcases hj with he | ⟨i, μ, he, hμ⟩
  · exact Or.inl ⟨he, (A.D.mem_Γunip_iff_part _).mpr hp⟩
  have hn : (L.levi i).indΓ μ p ≠ 0 := by
    intro hz
    apply hμ
    change (A.D.A p).repr ((L.levi i).indΓ μ p) j = 0
    rw [hz, map_zero]
    rfl
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr
    ⟨μ, ⟨he, Q.induction i μ hn⟩, Finsupp.mem_support_iff.mpr hμ⟩⟩)

end OrbitalLevis.Level.IdentityParts

namespace CoefficientCase

/-- Inputs for one group and its proper Levis. The two tensor conditions
and the constant term condition are only used for a quasi-split group. -/
structure PlaceLevel (L : OrbitalLevis A) (p : A.ζ.Part A.V) (S : Finset (Place F)) where
  identity : A.ζ.IsUnipotentPart A.V p
  W : L.WeylOrders
  X : L.Level S
  s : ∀ i, (X.sub i).I.Stable → ℂ
  restriction : ∀ i, (L.levi i).RestrictionLaws
  support : ∀ i, (L.levi i).SemisimpleSupport
  finite : A.D.ΓellUnip.Finite ∧ ∀ i, (L.levi i).M.D.ΓellUnip.Finite
  elliptic : X.full.EllipticInputs ∧ ∀ i, (X.sub i).EllipticInputs
  products : (∀ a, A.ζ.IsUnipotentPart S a → X.full.ProductLaws a) ∧
    ∀ i a, (L.levi i).M.ζ.IsUnipotentPart S a → (X.sub i).ProductLaws a
  tensor : A.G.toMultipleGroup.IsQuasiSplit →
    X.full.StableTensor ∧ ∀ i, (X.sub i).StableTensor
  stable : A.G.toMultipleGroup.IsQuasiSplit →
    ∀ i f, f ∈ A.D.stablyNull → ∃ g ∈ (L.levi i).M.D.stablyNull, (L.levi i).constantTerm f g
  traces : X.full.HasHeckeTrace ∧ ∀ i, (X.sub i).HasHeckeTrace

namespace PlaceLevel

variable (D : PlaceLevel L p S) (hi : UnipotentInductionStatement.{u,v,w,r})

def level : StableLevel A p S where
  L := L
  W := D.W
  X := D.X
  Q := ((hi (A := A)).2.2 D.X D.elliptic.1 D.elliptic.2 D.support p D.identity).1.some
  s := D.s

include D hi in
theorem supported (i : L.Index) : (L.levi i).SupportedAt p :=
  ((hi (A := A)).2.2 D.X D.elliptic.1 D.elliptic.2 D.support p D.identity).2 i

theorem inputs (ho : Nonempty (D.level hi).TestData) : (D.level hi).PlaceInputs := by
  let Q := (D.level hi).Q
  refine ⟨D.identity, D.restriction, Q.finite_domain D.identity D.finite.1 D.finite.2,
    D.elliptic, ⟨D.products.1 _ Q.full_unip, fun i => D.products.2 i _ (Q.sub_unip i)⟩,
    ho, ?_, D.traces⟩
  intro h
  exact ⟨(D.tensor h).1, fun i => ⟨(D.tensor h).2 i, D.stable h i, D.supported hi i⟩⟩

end PlaceLevel
end CoefficientCase
end Langlands.Stabilization.Geometric
