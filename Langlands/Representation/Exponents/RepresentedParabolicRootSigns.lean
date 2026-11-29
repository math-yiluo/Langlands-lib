import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Dynamic.SignedParabolicComparison
import Langlands.Representation.Exponents.RepresentedParabolicGallery

/-! # Dynamic parabolics of cocharacters of a split torus inside a maximal split torus

For a maximal split torus `i : T → G` of a connected reductive group and a homomorphism
`f : A → T`, the relative roots of `T` restrict to integral functionals on the cocharacters
of `A`. Their signs decide inclusions of the dynamic parabolics, contracting subgroups and
centralizers of the cocharacters `ν ≫ f ≫ i`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme ParabolicGallery

section RootFunctionals

variable {k : Type u} [Field k]
  {T A : CommGroupScheme (Spec (CommRingCat.of k))} (f : A ⟶ T)

/-- The integral functional on cocharacters of `A` induced by a character of `T`. -/
def rootFunctional (α : characterLattice T) : cocharacterLattice A →+ ℤ :=
  (latticePairing T α).toAddMonoidHom.comp (RealTorusSpace.cocharacterMapInt f).toAddMonoidHom

@[simp] theorem rootFunctional_apply (α : characterLattice T) (ν : cocharacterLattice A) :
    rootFunctional f α ν = latticePairing T α (ν ≫ f) := rfl

theorem rootFunctional_neg (α : characterLattice T) :
    rootFunctional f (-α) = -rootFunctional f α := by
  ext ν
  simp [rootFunctional_apply]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- The nonzero restrictions of the relative roots of `i`. -/
def rootFunctionals (i : T.toGrp ⟶ G) (hfin : (relativeRoots i).Finite) :
    Finset (cocharacterLattice A →+ ℤ) :=
  by classical exact (hfin.toFinset.image (rootFunctional f)).filter (· ≠ 0)

variable {f}

theorem mem_rootFunctionals {i : T.toGrp ⟶ G} {hfin : (relativeRoots i).Finite}
    {g : cocharacterLattice A →+ ℤ} :
    g ∈ rootFunctionals f i hfin ↔ (∃ α ∈ relativeRoots i, rootFunctional f α = g) ∧ g ≠ 0 := by
  classical
  unfold rootFunctionals
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Set.Finite.mem_toFinset]

/-- A relative root whose restriction is not in the list restricts to zero. -/
theorem rootFunctional_eq_zero_or_mem {i : T.toGrp ⟶ G} (hfin : (relativeRoots i).Finite)
    {α : characterLattice T} (hα : α ∈ relativeRoots i) :
    rootFunctional f α = 0 ∨ rootFunctional f α ∈ rootFunctionals f i hfin := by
  by_cases h : rootFunctional f α = 0
  · exact Or.inl h
  · exact Or.inr (mem_rootFunctionals.mpr ⟨⟨α, hα, rfl⟩, h⟩)

end RootFunctionals

section Signs

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T A : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {f : A ⟶ T}

/-- The cocharacter of `G` of a cocharacter of `A`. -/
abbrev rootCocharacter (i : T.toGrp ⟶ G) (f : A ⟶ T) (ν : cocharacterLattice A) :
    (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G :=
  CommGroupScheme.groupHom (ν ≫ f) ≫ i

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hfin : (haveI := hG.isAffineHom; relativeRoots i).Finite)

include hi in
/-- The restricted relative roots are stable under negation. -/
theorem neg_mem_rootFunctionals {g : cocharacterLattice A →+ ℤ}
    (hg : (haveI := hG.isAffineHom; g ∈ rootFunctionals f i hfin)) :
    (haveI := hG.isAffineHom; -g ∈ rootFunctionals f i hfin) := by
  have := hG.isAffineHom
  obtain ⟨⟨α, hα, rfl⟩, hne⟩ := mem_rootFunctionals.mp hg
  refine mem_rootFunctionals.mpr ⟨⟨-α, relativeRootNegation k G hG T i hi α hα, ?_⟩, neg_ne_zero.mpr hne⟩
  exact rootFunctional_neg f α

include hi in
/-- Nonnegative signs control inclusion of dynamic parabolics. -/
theorem parabolic_le_of_signs (zeta eta : cocharacterLattice A)
    (h : ∀ g ∈ (haveI := hG.isAffineHom; rootFunctionals f i hfin), 0 ≤ g zeta → 0 ≤ g eta) :
    Dynamic.parabolic (rootCocharacter i f zeta) ≤ Dynamic.parabolic (rootCocharacter i f eta) := by
  have := hG.isAffineHom
  refine (relativeRootSignInclusions k G hG T i hi (zeta ≫ f) (eta ≫ f)).1.mpr fun α hα h0 => ?_
  rcases rootFunctional_eq_zero_or_mem hfin hα with h' | h'
  · have := congrArg (fun φ : cocharacterLattice A →+ ℤ => φ eta) h'
    simp only [rootFunctional_apply, AddMonoidHom.zero_apply] at this
    rw [this]
  · exact h _ h' h0

include hi in
/-- Conversely, an inclusion of dynamic parabolics gives the sign implication. -/
theorem signs_of_parabolic_le (zeta eta : cocharacterLattice A)
    (hP : Dynamic.parabolic (rootCocharacter i f zeta) ≤ Dynamic.parabolic (rootCocharacter i f eta)) :
    ∀ g ∈ (haveI := hG.isAffineHom; rootFunctionals f i hfin), 0 ≤ g zeta → 0 ≤ g eta := by
  have := hG.isAffineHom
  intro g hg h0
  obtain ⟨⟨α, hα, rfl⟩, -⟩ := mem_rootFunctionals.mp hg
  exact (relativeRootSignInclusions k G hG T i hi (zeta ≫ f) (eta ≫ f)).1.mp hP α hα h0

include hi in
/-- Positive signs control inclusion of contracting subgroups. -/
theorem unipotent_le_of_signs (zeta eta : cocharacterLattice A)
    (h : ∀ g ∈ (haveI := hG.isAffineHom; rootFunctionals f i hfin), 0 < g zeta → 0 < g eta) :
    Dynamic.unipotent (rootCocharacter i f zeta) ≤ Dynamic.unipotent (rootCocharacter i f eta) := by
  have := hG.isAffineHom
  refine (relativeRootSignInclusions k G hG T i hi (zeta ≫ f) (eta ≫ f)).2 fun α hα h0 => ?_
  rcases rootFunctional_eq_zero_or_mem hfin hα with h' | h'
  · have := congrArg (fun φ : cocharacterLattice A →+ ℤ => φ zeta) h'
    simp only [rootFunctional_apply, AddMonoidHom.zero_apply] at this
    rw [this] at h0
    exact absurd h0 (lt_irrefl 0)
  · exact h _ h' h0

include hi in
/-- Vanishing signs control inclusion of dynamic centralizers. -/
theorem centralizer_le_of_signs (zeta eta : cocharacterLattice A)
    (h : ∀ g ∈ (haveI := hG.isAffineHom; rootFunctionals f i hfin), g zeta = 0 → g eta = 0) :
    Dynamic.centralizer (rootCocharacter i f zeta) ≤ Dynamic.centralizer (rootCocharacter i f eta) := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  refine dynamicCentralizer_le_of_root_zero_imp dynamicConnected hi.isSplitSubtorus.1 i
    (zeta ≫ f) (eta ≫ f) fun α hα h0 => ?_
  rcases rootFunctional_eq_zero_or_mem hfin hα with h' | h'
  · have := congrArg (fun φ : cocharacterLattice A →+ ℤ => φ eta) h'
    simpa only [rootFunctional_apply, AddMonoidHom.zero_apply] using this
  · exact h _ h' h0

include hi in
/-- Regular cocharacters with the same sign pattern have the same dynamic parabolic. -/
theorem parabolic_eq_of_samePattern {x y : cocharacterLattice A}
    (hx : IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) x)
    (hy : IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) y)
    (h : SamePattern (haveI := hG.isAffineHom; rootFunctionals f i hfin) x y) :
    Dynamic.parabolic (rootCocharacter i f x) = Dynamic.parabolic (rootCocharacter i f y) := by
  have hle : ∀ a b : cocharacterLattice A,
      IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) a →
      IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) b →
      SamePattern (haveI := hG.isAffineHom; rootFunctionals f i hfin) a b →
      Dynamic.parabolic (rootCocharacter i f a) ≤ Dynamic.parabolic (rootCocharacter i f b) := by
    intro a b ha hb hab
    refine parabolic_le_of_signs hG hi hfin a b fun g hg h0 => ?_
    rcases lt_or_eq_of_le h0 with h0 | h0
    · exact ((hab g hg).mp h0).le
    · exact absurd h0.symm (ha g hg)
  exact le_antisymm (hle x y hx hy h) (hle y x hy hx fun g hg => (h g hg).symm)

include hi in
/-- Regular cocharacters have the same dynamic centralizer. -/
theorem centralizer_eq_of_isRegular {x y : cocharacterLattice A}
    (hx : IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) x)
    (hy : IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) y) :
    Dynamic.centralizer (rootCocharacter i f x) = Dynamic.centralizer (rootCocharacter i f y) :=
  le_antisymm (centralizer_le_of_signs hG hi hfin x y fun g hg h0 => absurd h0 (hx g hg))
    (centralizer_le_of_signs hG hi hfin y x fun g hg h0 => absurd h0 (hy g hg))

include hi in
/-- A cocharacter `nu0` whose centralizer is contained in the centralizers of all
cocharacters of `A` is regular. If a restricted root `g` vanishes at `nu0`, choose
`mu` with `0 < g mu` and put `eta = K • nu0 + mu` for sufficiently large `K`.
The dynamic parabolic of `nu0` is contained in that of `eta`, so vanishing of
`-g` at `nu0` gives `0 ≤ (-g) eta`. This contradicts `(-g) eta = -(g mu) < 0`. -/
theorem isRegular_of_centralizer_le (nu0 : cocharacterLattice A)
    (hcent : ∀ mu : cocharacterLattice A, Dynamic.centralizer (rootCocharacter i f nu0) ≤
      Dynamic.centralizer (rootCocharacter i f mu)) :
    IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) nu0 := by
  have := hG.isAffineHom
  intro g hg h0
  obtain ⟨-, hne⟩ := mem_rootFunctionals.mp hg
  -- Some cocharacter where `g` is positive.
  obtain ⟨mu, hmu⟩ : ∃ mu, 0 < g mu := by
    by_contra hc
    simp only [not_exists, not_lt] at hc
    apply hne
    ext mu
    have h1 := hc mu
    have h2 := hc (-mu)
    rw [map_neg] at h2
    simp only [AddMonoidHom.zero_apply]
    omega
  obtain ⟨K, hK, hKF⟩ := exists_bound (rootFunctionals f i hfin) (fun h => h mu)
  set eta : cocharacterLattice A := K • nu0 + mu with heta
  have hval : ∀ h : cocharacterLattice A →+ ℤ, h eta = K * h nu0 + h mu := fun h => by
    simp [heta, map_add, map_zsmul]
  have hU : Dynamic.unipotent (rootCocharacter i f nu0) ≤
      Dynamic.unipotent (rootCocharacter i f eta) :=
    unipotent_le_of_signs hG hi hfin nu0 eta fun h hh hpos => by
      rw [hval]
      exact ((pos_iff_of_abs_lt hpos.ne' (hKF h hh)).1).mpr hpos
  have hP : Dynamic.parabolic (rootCocharacter i f nu0) ≤
      Dynamic.parabolic (rootCocharacter i f eta) :=
    Dynamic.parabolic_le_of_unipotent_le_of_centralizer_le _ _
      (hU.trans (Dynamic.unipotent_le_parabolic _))
      ((hcent eta).trans (Dynamic.centralizer_le_parabolic _))
  have hneg := signs_of_parabolic_le hG hi hfin nu0 eta hP (-g)
    (neg_mem_rootFunctionals hG hi hfin hg) (by simp [h0])
  rw [AddMonoidHom.neg_apply, hval, h0, mul_zero, zero_add] at hneg
  omega

end Signs

end Langlands.Aubert.General.RepresentedParabolic
