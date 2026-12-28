import Langlands.Endoscopy.Tempered.RationalRootSpace
import Langlands.GroupScheme.Rational.TangentImageBaseChange
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Rational root data and Lie coordinates from a maximal torus -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open GroupScheme.SplitKillingForm TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie TensorProduct Classical

universe u
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 300000

/-- The rational torus and a complementary root subspace give coordinates
on the actual Lie kernel. The geometric pairing and coroot vectors are
preserved when passing to the root-space presentation. -/
def LieRootDecompositionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [CharZero K] [Algebra F K] [IsGalois F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    (i : T.toGrp ⟶ G) [Mono i.hom.hom],
    let b := algebraBaseMap F K
    let GK := (GroupScheme.baseChange b).obj G
    let TK := (CommGroupScheme.baseChange b).obj T
    let j : TK.toGrp ⟶ GK := (GroupScheme.baseChange b).map i
    letI : IsAffineHom GK.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
    letI : LocallyOfFiniteType GK.X.hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
    let ρ := characterLattice.galoisRepresentation F K T
    let V := Additive (lieKernel G F)
    let S := Additive (lieKernel T.toGrp F)
    let L := Additive (lieKernel GK K)
    let a := fun x : V => schemeScalarExtension (K := K) G (1 ⊗ₜ[F] x)
    IsConnectedReductive GK → IsSplitTorus TK.toGrp → IsMaximalTorus (T := TK) j →
    ∀ {J : Type u} (D : RootDatum J (characterLattice TK) (cocharacterLattice TK)),
      IsRootDatumOf (T := TK) j D → ∀ R : Finset (characterLattice TK),
      IsGaloisRootSet ρ R → (∀ α, α ∈ R ↔ α ∈ roots (T := TK) j) →
      ∀ (β : LinearMap.BilinForm F V) (B : LinearMap.BilinForm K L),
        (∀ z x y, B ⁅z, x⁆ y = B z ⁅x, y⁆) → (∀ x y, B x y = B y x) → B.SeparatingLeft →
        (∀ x y, algebraMap F K (β x y) = B (a x) (a y)) →
        β.SeparatingLeft ∧ ∃ (W : Submodule F V) (E : V ≃ₗ[F] S × W),
          (∀ s w, E.symm (s, w) = targetMapLinear i F s + (w : V)) ∧
          ∃ M : RationalRootSpace ρ R W,
            let L' := Additive (lieKernel M.G K)
            letI : Module F L' := Module.compHom L' (algebraMap F K)
            ∃ (f : L ≃ₗ[K] L') (t : S →ₗ[F] L'),
              (∀ x y, M.β (f x) (f y) = B x y) ∧
              (∀ s, t s = f (a (targetMapLinear i F s))) ∧
              (∀ s, t s ∈ weightSpace M.i 0) ∧ (∀ w : W, M.emb w = f (a w)) ∧
              (∀ x y, algebraMap F K (β x y) =
                M.β (t (E x).1 + M.emb (E x).2) (t (E y).1 + M.emb (E y).2)) ∧
              ∀ α ∈ R, ∀ p q, D.root p = α → M.D.root q = M.e α →
                f (corootVector (T := TK) j (D.coroot p)) = corootVector M.i (M.D.coroot q)

end Langlands.Endoscopy.Tempered
