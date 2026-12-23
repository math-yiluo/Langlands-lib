import Langlands.Endoscopy.Classification.LocalPrincipalNormRows
import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRoots

/-! # Principal transfer factors along a split cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor Principal
open scoped PointInstances
universe u g r

/-- Common restricted roots with weights of a rational cocharacter on the root norms.
The χ-data are chosen trivial on asymmetric orbits. -/
structure RootLine (F : Type u) [Field F] where
  D : RestrictedRoots F
  χ : D.X → D.Kˣ → ℂˣ
  datum : TransferFactor.IsChiDatum D.ρ D.R χ
  minimal : ∀ α ∈ D.R, ¬TransferFactor.IsSymmetric D.ρ α →
    ∀ x ∈ TransferFactor.rootFieldUnits D.ρ α, χ α x = 1
  weight : D.X → ℤ
  invariant : ∀ σ, ∀ α ∈ D.R, weight (D.ρ σ α) = weight α
  opposite : ∀ α ∈ D.R, weight (-α) = -weight α

variable {F : Type u} [Field F]

/-- Identify the root field inside the splitting field, including its character.
Only the root norm moves with the scalar. -/
def RootLine.AtRoot (L : RootLine F) (α : L.D.X) (b : Fˣ) (r : RootTerm F) : Prop :=
  ∃ i : r.K →ₐ[F] L.D.K, r.typeTwo = L.D.b α ∧ r.dualNorm = L.D.s α ∧
    i (r.norm : r.K) = (L.D.z α : L.D.K) * (algebraMap F L.D.K (b : F)) ^ L.weight α ∧
    i (r.a : r.K) = (L.D.a α : L.D.K) ∧
    ∀ t : r.Kˣ, let v := Units.map i.toMonoidHom t
                v ∈ TransferFactor.rootFieldUnits L.D.ρ α ∧ r.χ t = L.χ α v

/-- Identify a product with the orbits of the common root data at a given scalar. -/
def RootLine.Displays (L : RootLine F) (b : Fˣ) (R : RootProduct F) : Prop :=
  ∃ e : L.D.Orbit ≃ R.Orbit, ∀ O, L.AtRoot (L.D.rep O) b (R.term (e O))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A pairing for the split multiplicative group and a fixed Weil parameter.
Continuity is only needed for evaluation on rational points at this parameter. -/
structure CentralParameter (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  act : GaloisSide F →* MulAut (AlgebraicClosure F)ˣ
  action : ∀ σ t, (act σ t : AlgebraicClosure F) = σ (t : AlgebraicClosure F)
  pairing : TorusComplex.Pairing (TorusComplex.points act)
    (TorusComplex.parameters (1 : WeilSide F →* MulAut ℂˣ))
  param : WeilSide F →ₜ* ℂˣ
  continuous : Continuous (fun b : Fˣ => pairing.pair
    (1, Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom b) (param, 1))

/-- The inverse pairing in the convention of `PairingTerm.deltaImp`. -/
def CentralParameter.value (A : CentralParameter F) (b : Fˣ) : ℂˣ :=
  (A.pairing.pair (1, Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom b) (A.param, 1))⁻¹

/-- The geometric representative comes from the cocharacter up to a boundary.
The adjoint map restricts the dual parameter to the specified Weil character. -/
def CentralParameter.Restricts (A : CentralParameter F) (b : Fˣ) (p : PairingTerm F) : Prop :=
  ∃ (f : (TorusComplex.points A.act).Map p.X)
    (g : p.Y.Map (TorusComplex.parameters (1 : WeilSide F →* MulAut ℂˣ))),
    TorusComplex.Natural f g A.pairing p.pairing ∧
    (∃ u, p.geometric = f.push (1, Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom b) *
      p.X.boundary u) ∧ g.push p.dual = (⇑A.param, 1)

/-- Common root data and a cocharacter map for the ordered pair (new, old). -/
def CentralParameter.Compares {X : Type*} (A : CentralParameter F) (b : Fˣ)
    (B : Bifactor F X) (x y : X) : Prop :=
  (∃ L : RootLine F, L.Displays 1 (B.roots x) ∧ L.Displays b (B.roots y)) ∧
    A.Restricts b (B.cycles y x)

/-- One locally constant character works simultaneously for all corresponding
source representatives, with the fixed normalization of the matching datum. -/
def FactorLineStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : CentralParameter F),
    ∃ χ : Fˣ →* ℂˣ, IsLocallyConstant χ ∧ (∀ b, χ b = A.value b) ∧
    ∀ {G H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
      [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
      {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
      {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
      {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
      (C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ)
      (R T : Row U V θ) (δ ε : N.rows E) (e : R.source ≃ T.source) (b : Fˣ),
    (∀ x : R.source, (R.factor x.val : ℂ) =
      N.twistRoot * N.extend E M.factors.Δ δ.val (C.e.symm x.val.point)) →
    (∀ y : T.source, (T.factor y.val : ℂ) =
      N.twistRoot * N.extend E M.factors.Δ ε.val (C.e.symm y.val.point)) →
    (∀ x : R.source, ∀ (h : C.e.symm x.val.point ∈ N.locus E δ.val)
      (k : C.e.symm (e x).val.point ∈ N.locus E ε.val),
      A.Compares b M.factors.relative ⟨(δ.val, _), h⟩ ⟨(ε.val, _), k⟩) →
    ∀ x : R.source, T.factor (e x).val = χ b * R.factor x.val

end Langlands.Endoscopy.Classification.PrincipalCuts
