import Langlands.Stabilization.Spectral.SharpRestriction
import Langlands.Stabilization.Spectral.SharpDiscrete

/-! # The elliptic kernel at an auxiliary place -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer AdelicTwist.Stability

universe u w z

namespace Sharp

/-- Local presentations of a set containing the kernel of elliptic restriction.
The last case uses the transport from the particular triples of MW III.6.2. -/
inductive EllipticKernel {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {D : Diagram.{u,u,w}}
    (K : Subgroup (rationalPoints G)) (W : Set D.source.Q) :
    {θ : G ≅ G} → LocalAction θ D → Prop where
  | ordinary [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
      {A : LocalAction (Iso.refl G) D} (B : OrdinarySpectrum A K) (nt : ¬ IsTorus G)
      (contains : ∀ g, B.elliptic g = 0 → g ∈ W) : EllipticKernel K W A
  | twisted [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [IsAffine G.X.left] {θ : G ≅ G} {A : LocalAction θ D}
      {P : LocalTransfer A 1} (B : TwistedSpectrum P K) (nt : ¬ IsTorus G)
      (contains : ∀ g, B.elliptic g = 0 → g ∈ W) : EllipticKernel K W A
  | restriction [CharZero F] {E : Type u} [Field E] [CharZero E] [Algebra F E]
      [FiniteDimensional F E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffine G.X.left] [IsAffine H.X.left]
      [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
      {θ : G ≅ G} {τ : H ≅ H} {D' : Diagram.{u,u,w}} {A : LocalAction θ D} {B : LocalAction τ D'}
      (T : Transport A B) {K' : Subgroup (rationalPoints H)} (units : ∀ x, x ∈ K ↔ T.points x ∈ K')
      {P : LocalTransfer B 1} (S : TwistedSpectrum P K') (h : Particular T)
      (contains : ∀ g, S.elliptic (T.descend g) = 0 → g ∈ W) : EllipticKernel K W A

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {A : GlobalAction.{w} D}

/-- At a finite place use the compact defining the actual outside unit. -/
def GlobalAction.Auxiliary (A : GlobalAction D) (K : AdelicLevels F G) (p : FinitePlace F)
    (W : Set (A.Factor (.inr p))) : Prop :=
  EllipticKernel ((K.L p).toSubgroup.comap (AdelicTwist.localPoints G (.inr p)).toMonoidHom)
    W (A.action (.inr p))

end Sharp

open Sharp

/-- MW X.8.1, the local factor of the projected enlargement in (6). -/
def SharpAuxiliaryStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
    {A : GlobalAction.{w} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
    {T : TraceAction A M} {B : TensorSystem T (places ram)}
    (_ : DiscreteTests K B) {V U : Finset (FinitePlace F)}, ram ⊆ V → V ⊆ U →
    ∀ (f : A.Factors (places V)) (χ : A.C (places V)) (p : FinitePlace F), p ∉ V →
    ∀ (hp : (Sum.inr p : Place F) ∈ places U), A.component χ (.inr p) = 1 →
    ∀ W, A.Auxiliary K p W →
      B.globalProject χ (GlobalAction.enlarge B.unit (places U) f) ⟨.inr p, hp⟩ ∈ W

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpAuxiliaryStatement
#check Langlands.Stabilization.Spectral.Sharp.GlobalAction.Auxiliary
