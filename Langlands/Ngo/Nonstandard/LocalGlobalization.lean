import Langlands.Ngo.Nonstandard.FundamentalLemma
import Langlands.Ngo.Nonstandard.SupportedProduct

/-! # The local nonstandard theorem from supported global products -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ReductiveLieOrbit.PicardData
universe u v i j y z p q s t l m w

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

variable (P : LocalPair.{u,v,i,j,y,z})

/-- At the given local pair, present the Picard actions by schemes over its
residue field and globalize over extensions of every sufficiently large degree. -/
def LocalPair.HasSupportedProducts : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ D : TracePair P.k A.G B.G A.a B.a,
      D.degree = n ∧ D.Realized.{u,w}

/-- The construction input is local in the pair. A choice of supported
products at every such pair suffices for the full universal statement. -/
theorem nonstandard_of_supported_products
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasSupportedProducts.{u,v,i,j,y,z,p,q,s,t,l,m,w}) :
    NonstandardStatement.{u,v,i,j,y,z} := by
  intro P
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, n₀, hD⟩ := h P
  exact matchedLieIntegrals_of_supported_products P.ψ P.g P.h P.J P.K A B hl hr hx hy
    P.good P.together P.paired P.reg n₀ hD

end Langlands.Ngo.Nonstandard
