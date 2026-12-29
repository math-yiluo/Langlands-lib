import Langlands.Endoscopy.Nonstandard.LaurentHalfReduction
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTower

/-! # Integral models in the prescribed frame of a toral twist -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme StarActionFiniteStage
open scoped ValuativeRel _root_.CategoryTheory.MonObj

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

section
variable {F : Type} [Field F] [ValuativeRel F] {k : Type} [Field k] [Algebra k ↥𝒪[F]]
  {Γ : Type} [Group Γ] {D : BasedDatum.{0,0,0}}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "f₀" => Spec.algebraMap k 𝒪[F]
local notation "η₀" => Spec.algebraMap 𝒪[F] F
local notation "u₀" => algebraBaseMap F (SeparableClosure F)
local notation "b₀" => (u₀ ≫ η₀)

/-- Identify the split group with the geometric generic fibre using a frame,
then the integral and generic identifications of the model. -/
def pinnedGenericIso {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ}
    (q : P.F.obj (op (Over.mk b₀))) (A : IntegralModel ↥𝒪[F] F G)
    {H : GroupScheme (Spec (CommRingCat.of k))}
    {a : Γ →* Aut ((GroupScheme.baseChange f₀).obj H)}
    (B : TwistedGroup P a) (m : B.bundle ≅ A.group) :
    (GroupScheme.baseChange (b₀ ≫ f₀)).obj H ≅ (GroupScheme.baseChange u₀).obj G :=
  groupTowerIsoOf f₀ b₀ (b₀ ≫ f₀) rfl H ≪≫ B.chartIso q ≪≫
    (GroupScheme.baseChange b₀).mapIso m ≪≫ groupTowerIsoOf η₀ u₀ b₀ rfl A.group ≪≫
    (GroupScheme.baseChange u₀).mapIso A.genericIso

/-- The integral group comes from the prescribed pinned twist. On the geometric
fibre, the frame identifies both the torus inclusion and every character. -/
structure PinnedFrame (k : Type) [Field k] [Algebra k ↥𝒪[F]] (σ : Γ →* D.datum.Aut)
    {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ}
    (q : P.F.obj (op (Over.mk b₀))) (A : IntegralModel ↥𝒪[F] F G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (w : D.X → characterLattice ((CommGroupScheme.baseChange u₀).obj T)) where
  H : GroupScheme (Spec (CommRingCat.of k))
  [affine : IsAffineHom H.X.hom]
  pin : SplitPinning H
  e : RootPairing.Equiv pin.rootDatum D.datum
  based : pin.base.map e = D.base
  β : Γ →* pin.basedRootDatumAut
  action : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (σ d).weightEquiv (e.weightEquiv x)
  B : TwistedGroup P (((GroupScheme.baseChange (Spec.algebraMap k ↥𝒪[F])).mapAut H).comp
    (pin.basedRootDatumAutLift.comp β))
  model : B.bundle ≅ A.group
  t : (CommGroupScheme.baseChange (b₀ ≫ Spec.algebraMap k ↥𝒪[F])).obj pin.torus ≅
    (CommGroupScheme.baseChange u₀).obj T
  inclusion : (GroupScheme.baseChange (b₀ ≫ Spec.algebraMap k ↥𝒪[F])).map pin.inclusion ≫
    (pinnedGenericIso q A B model).hom = CommGroupScheme.groupHom t.hom ≫
      (GroupScheme.baseChange u₀).map i
  weight : ∀ x, w x = t.inv ≫ characterLattice.baseChange (b₀ ≫ Spec.algebraMap k ↥𝒪[F])
    pin.torus (e.weightEquiv.symm x)

attribute [instance] PinnedFrame.affine
end

/-- Full Levi model over a local field with a coefficient field, in the specified
frame and with the character coordinates pulled back from the specified diagram. -/
def LaurentModelStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (k : Type) [Field k] [Algebra k ↥𝒪[F]] {D : BasedDatum.{0,0,0}}
    {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut) (h : IsLevi D σ Set.univ),
    (∀ g, (σ g).indexEquiv '' D.simple = D.simple) →
    ∀ (π : UnramifiedQuotient F Γ) {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
      (R : InducedDiagram (trivial h)) (p : ℕ) [Fact p.Prime] [CharP F p],
      ¬ p ∣ Nat.card D.datum.weylGroup →
      ∀ (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ)
        (q : P.F.obj (op (Over.mk (algebraBaseMap F (SeparableClosure F) ≫ Spec.algebraMap ↥𝒪[F] F)))),
        (∀ τ, P.F.map (LocalModel.galoisOver τ).op q =
          P.act q (LocallyConstant.const _ (π.proj τ))) →
      ∃ U : StableLieFamily h π e, U.A = R ∧ U.Unramified ∧
        let A := U.Ci (full h)
        (∃ g : A.M = A.G, A.i = eqToHom g) ∧
        Nonempty (PinnedFrame k σ q A.B A.P.torus (A.P.inclusion ≫ A.i)
          (fun x => A.L.weight ((U.A (full h)).restrict.e.symm x)))

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
