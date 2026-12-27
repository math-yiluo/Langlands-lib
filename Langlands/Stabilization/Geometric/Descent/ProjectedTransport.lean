import Langlands.Stabilization.Geometric.Descent.PairMultiplicity
import Langlands.Stabilization.Geometric.Descent.ProjectionMass
import Langlands.Stabilization.Geometric.Descent.RationalTransport
import Langlands.Stabilization.Geometric.Descent.SplitEllipticity

/-! # Transport of raw coefficients from central projection in the ambient group -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S}

/-- Central projection at the elliptic labels over one semisimple class. -/
def RawInvariant.ProjectsOver (f : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} A)
    (e : A.Γ) (K : ∀ i, Levels (G.component i).G) : Prop :=
  ∀ t ∈ A.Γell, A.semisimple t = A.semisimple e → f.Projection C t K

namespace InvariantTerm

variable {X : InvariantTerm.{u,v,w,r} A e} {a : RawInvariant X.character S}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {M : UnipotentIndices.Ratios X.D X.l hb hS}
    {hc : RationalComponentRatioStatement.{u}} {hK : HyperspecialOutside S (K X.i)}
    {hs : BoundedOutside S X.s}
    (R : X.RawComparison K hc hK hs M f a) (hp : f.ProjectsOver C e K)
    (hell : IsElliptic (G.component X.i).reductive X.s)
    (N : NormalizedRows M.lifts (X.H.indices S X.l))

include R hp hell N in
/-- The projection compares whole summands before cancellation of any weights. -/
theorem RawComparison.mass_eq (hm : ∀ b, (X.pairAt hc b).Meets S (K X.i))
    (b c : ↥(UnipotentIndices X.H S X.l))
    (h : SameRationalClass q S K ⟨X.i, X.s, X.pairAt hc b⟩ ⟨X.i, X.s, X.pairAt hc c⟩) :
    (X.pairAt hc b).rawMass S q.kernel (K X.i) (M.rawAt a b) (M.ratio b) =
      (X.pairAt hc c).rawMass S q.kernel (K X.i) (M.rawAt a c) (M.ratio c) := by
  choose m t z hratio hmeasure hraw using fun j => R j (hm j)
  let y : ↥(UnipotentIndices X.H S X.l) → InvariantRow A := fun j =>
    ⟨X.pairOrbit (X.pairAt hc j) hS hK hs (hm j), m j, t j, hratio j, f _ (m j)⟩
  have hy (j) : (y j).mass K =
      (X.pairAt hc j).rawMass S q.kernel (K X.i) (M.rawAt a j) (M.ratio j) :=
    ((y j).descent K X.R M.lifts (M.rawAt a) j N X.compatible X.jordan X.basis
      (X.pairOrbit_block _ hS hK hs (hm j)) (p := X.pairAt hc j)
      ⟨rfl, z j, hmeasure j, hraw j⟩).2
  have he : (y b).label ∈ A.Γell :=
    (y b).rep.mem_Γell A ((elliptic_iff_isElliptic _ _ X.semisimple).mpr hell)
  have hproj := hp _ he (X.pairOrbit_semisimple _ hS hK hs (hm b))
  rw [← hy b, ← hy c]
  exact hproj.mass_eq hc (y := y b) (z := y c) rfl rfl rfl (hm b) (hm c) h

include R hp hell in
/-- Ambient projection and the ordinary comparison imply preservation of pure
rows when the chosen ratios are constant on the local component orbits. -/
theorem RawComparison.preservesRows (L : X.DescendantLevels K)
    (ho : UnipotentOutsideStatement.{u}) (ha : AdelicLevels (K X.i))
    (hr : M.ConstantOnOrbits X.d) (ht : ∀ b, X.d.Transportable (N.lift b)) :
    X.PreservesRows N a := by
  intro g l hl b c hbc
  refine ⟨?_, X.d.transport_normalized X.compatible N hr (ht b) hbc⟩
  have he := (X.d.translatedLabel_iff X.compatible l _ _ (ht b) (N.detects c)).mpr hbc
  rw [X.compatible.action_projection] at he
  have hrat := hr N b c ⟨l, (X.compatible.translate_eq_iff _ _ _).mp he⟩
  have h := X.sameRationalClass_of_conjugateAt N hc hK hs b c g l hl hbc
  have hm := R.mass_eq hp hell N (L.pair_meets hb ho hS ha hc hK hs) b c h
  have hg := L.level
  unfold image at hg
  rw [(q.toCentralExtension.componentQuotient X.i).levelLifts_eq hS hK hs] at hg
  have hw := (invariantWeight_ne_zero_iff _ S (K X.i) X.s).mpr ⟨hell, L.g, hg.2⟩
  rw [X.rawMass_eq N hc hK hs ht b, X.rawMass_eq N hc hK hs ht c,
    X.multiplicity_eq N hc hK hs ht b c h, hrat] at hm
  exact (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (X.multiplicity_ne_zero N c)) hw)
    (mul_right_cancel₀ (M.ratio c).ne_zero hm)).symm

end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
