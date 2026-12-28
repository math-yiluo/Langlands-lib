import Langlands.Endoscopy.Tempered.LieRootDecompositionStatement
import Langlands.Endoscopy.Tempered.WeilTransferStatement
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # The Weil-index comparison for groups with a common torus -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open GroupScheme.SplitKillingForm HarmonicAnalysis TransferFactor Theta
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie TensorProduct Classical

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 400000

/-- Two actual Lie kernels with synchronized forms and matching coroots
on a common torus give the Weil-index comparison. The final step assumes
the change of first factor and the two Kottwitz identities. -/
def CommonTorusWeilTransferStatement : Prop :=
  ∀ (F K : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    [LocallyOfFiniteType T.toGrp.X.hom] (i : T.toGrp ⟶ G) (i' : T.toGrp ⟶ H)
    [Mono i.hom.hom] [Mono i'.hom.hom],
    let b := algebraBaseMap F K
    let GK := (GroupScheme.baseChange b).obj G
    let HK := (GroupScheme.baseChange b).obj H
    let TK := (CommGroupScheme.baseChange b).obj T
    let j : TK.toGrp ⟶ GK := (GroupScheme.baseChange b).map i
    let j' : TK.toGrp ⟶ HK := (GroupScheme.baseChange b).map i'
    letI : IsAffineHom GK.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
    letI : LocallyOfFiniteType GK.X.hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
    letI : IsAffineHom HK.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd H.X.hom b))
    letI : LocallyOfFiniteType HK.X.hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd H.X.hom b))
    let ρ := characterLattice.galoisRepresentation F K T
    let V := Additive (lieKernel G F)
    let V' := Additive (lieKernel H F)
    let L := Additive (lieKernel GK K)
    let L' := Additive (lieKernel HK K)
    let a := fun x : V => schemeScalarExtension (K := K) G (1 ⊗ₜ[F] x)
    let a' := fun x : V' => schemeScalarExtension (K := K) H (1 ⊗ₜ[F] x)
    let d := targetMapLinear i F
    let d' := targetMapLinear i' F
    IsConnectedReductive GK → IsConnectedReductive HK → IsSplitTorus TK.toGrp →
    IsMaximalTorus (T := TK) j → IsMaximalTorus (T := TK) j' →
    ∀ {J J' : Type} (D : RootDatum J (characterLattice TK) (cocharacterLattice TK))
      (D' : RootDatum J' (characterLattice TK) (cocharacterLattice TK)),
      IsRootDatumOf (T := TK) j D → IsRootDatumOf (T := TK) j' D' →
      (∀ p q, D.root p = D'.root q → D.coroot p = D'.coroot q) →
      ∀ R RH : Finset (characterLattice TK), IsGaloisRootSet ρ R → IsGaloisRootSet ρ RH →
      RH ⊆ R → (∀ α, α ∈ R ↔ α ∈ roots (T := TK) j) →
      (∀ α, α ∈ RH ↔ α ∈ roots (T := TK) j') → ∀ A, IsADatum ρ R A →
      ∀ (ψ : UnitaryAdditiveCharacter F)
        [TopologicalSpace V] [IsModuleTopology F V]
        [TopologicalSpace V'] [IsModuleTopology F V']
        (β : LinearMap.BilinForm F V) (β' : LinearMap.BilinForm F V')
        (B : LinearMap.BilinForm K L) (B' : LinearMap.BilinForm K L'),
        (∀ z x y, B ⁅z, x⁆ y = B z ⁅x, y⁆) → (∀ x y, B x y = B y x) → B.SeparatingLeft →
        (∀ x y, algebraMap F K (β x y) = B (a x) (a y)) →
        (∀ z x y, B' ⁅z, x⁆ y = B' z ⁅x, y⁆) → (∀ x y, B' x y = B' y x) → B'.SeparatingLeft →
        (∀ x y, algebraMap F K (β' x y) = B' (a' x) (a' y)) →
        (∀ s r, β (d s) (d r) = β' (d' s) (d' r)) →
        ∃ (W : Submodule F V) (W' : Submodule F V') (M : RationalRootSpace ρ R W)
          (N : RationalRootSpace ρ RH W') (Q : QuadraticForm F W) (Q' : QuadraticForm F W')
          (l : characterLattice TK → Kˣ)
          (f : L ≃ₗ[K] Additive (lieKernel M.G K)) (f' : L' ≃ₗ[K] Additive (lieKernel N.G K)),
          IsCompl (LinearMap.range d) W ∧ IsCompl (LinearMap.range d') W' ∧
          (∀ x y, M.β (f x) (f y) = B x y) ∧ (∀ x y, N.β (f' x) (f' y) = B' x y) ∧
          (∀ w : W, M.emb w = f (a w)) ∧ (∀ w : W', N.emb w = f' (a' w)) ∧
          M.Canonical Q ∧ N.Canonical Q' ∧ M.Lengths l ∧ N.Lengths l ∧
          (∀ p, let h := corootVector (T := TK) j (D.coroot p)
                (l (D.root p) : K) = B h h / 2) ∧
          (∀ p, let h := corootVector (T := TK) j' (D'.coroot p)
                (l (D'.root p) : K) = B' h h / 2) ∧
          let extra : ℤˣ := ∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
            if IsRootNorm ρ O.out (l O.out) then 1 else -1
          ∀ (εS εT εT' : UnitaryAdditiveCharacter F → ℂˣ) (I I₀ w : ℂˣ),
            (I₀ : ℂ) = (I : ℂ) * ((extra : ℤ) : ℂ) →
            let Δw := (εT ψ : ℂ) / (εT' ψ : ℂ) * (((I * w)⁻¹ : ℂˣ) : ℂ)
            let Δopp := (((I₀ * w)⁻¹ : ℂˣ) : ℂ)
            let gammaQ := weilIndex (fun x => ψ.complex (Q x))
            let gammaQ' := weilIndex (fun x => ψ.complex (Q' x))
            let C := fourierTransferFactor ψ β β' * normalizedNilpotentFactor Δw Δopp 1
            C = gammaQ / gammaQ' * ((εT ψ : ℂ) / (εT' ψ : ℂ)) ∧
              (gammaQ = (εS ψ : ℂ) / (εT ψ : ℂ) → gammaQ' = (εS ψ : ℂ) / (εT' ψ : ℂ) → C = 1)

end Langlands.Endoscopy.Tempered
