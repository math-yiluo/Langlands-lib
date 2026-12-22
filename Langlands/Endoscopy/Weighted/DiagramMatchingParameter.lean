import Langlands.Endoscopy.Weighted.DiagramExponentialProduct
import Langlands.Endoscopy.Weighted.DiagramExistence
import Langlands.Endoscopy.Weighted.DiagramTorusComponents
import Langlands.Endoscopy.Weighted.DiagramSupport

/-! # The stable Lie parameter and the rational diagram locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates DiagramUnramifiedCharts
open scoped GeometricLie

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}
  {m a h b g p n : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData m a h b g}
  {C : DiagramReferenceCoordinates D L.D m.datum}
  {P : C.Comparison Q} {U : DiagramUnramifiedCharts Q L C}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω

open DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineFixed affineEndo affineGroup
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- Transport the Galois action through the rational integral origin. -/
@[instance_reducible] def DiagramOrigin.galois (O : DiagramOrigin Z B) : MulAction Γ X :=
  let e := B.chart (B.left O.x O.δ)
  { smul := fun σ δ => e (σ • e.symm δ)
    one_smul := fun δ => by change e (1 • e.symm δ) = δ; rw [one_smul, e.apply_symm_apply]
    mul_smul := fun σ τ δ => by
      change e ((σ * τ) • e.symm δ) = e (σ • e.symm (e (τ • e.symm δ)))
      rw [mul_smul, e.symm_apply_apply] }

/-- The regularity tests at the torsion factor and the argument,
expressed in the maximal torus of the unramified diagram. -/
def DiagramUnramifiedAlignment.Regular (L : DiagramLieData m a h b g)
    {C : DiagramReferenceCoordinates D L.D m.datum} {P : C.Comparison Q}
    (R : Differential P) (gamma : D.H.affinePoints 𝔸) : Prop :=
  HasDiagramCentralizerRoots L.C (values (L := L) R Q.pair.e) ∧
    ∀ c : affinePoints Q.pair.B.toGrp 𝔸, ∀ r,
      gamma = MulAut.conj r (affinePointsTarget Q.pair.B.toGrp (Q.pair.b ≫ Q.pair.k) 𝔸 c) →
      DiagramGroupRegular L.C (values (L := L) R c)

/-- The stable Lie parameter, the geometric orbit representative and its
torus stabilizer with the rational diagram locus computed in this orbit. -/
structure DiagramMatchingParameter (A : DiagramUnramifiedAlignment U S) (R : Differential P)
    (gamma u₀ : D.H.affinePoints 𝔸) where
  product : DiagramExponentialProduct A R gamma u₀
  q : Set h.lie × g.lie
  parameter : L.IsParameter product.Y q
  unique : ∀ q', L.IsParameter product.Y q' → q' = q
  descent : A.Descent R product.Y product.x product.y q
  E : DiagramExponential D.G
  Z₀ : Additive (lieKernel D.G Ω)
  vector : Z₀ = targetVector (L := L) R product.x product.y
  domain : Z₀ ∈ E.domain
  value : E.exp Z₀ = affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸 product.a₀
  neutral : E.exp Z₀ ∈ Q.point.twist.N
  stable : ∀ σ : Γ, ∃ r ∈ Q.point.twist.N, σ • Z₀ = r • Z₀
  centralizer : B.centralizer (B.left (E.exp Z₀) Q.point.twist.base) ≤ Q.point.twist.I
  stabilizer : MulAction.stabilizer (D.G.affinePoints 𝔸) Z₀ ⊓ Q.point.twist.N =
    (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸).range
  torus : IsGeometricTorusPart B (B.left (E.exp Z₀) Q.point.twist.base)
    (MulAction.stabilizer (D.G.affinePoints 𝔸) Z₀ ⊓ Q.point.twist.N)
  locus : letI := O.galois
          O.diagramLocus gamma = rationalGeometricClass B Γ ⊤ (B.left (E.exp Z₀) Q.point.twist.base)

/-- At a compact regular element the diagram equation, including its
rationality condition, cuts out the rational part of the shifted orbit. -/
def DiagramMatchingParameterStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let K := SeparableClosure F
    let Δ := K ≃ₐ[F] K
    let 𝕂 := CommAlgCat.of F K
    ∀ {B : TwistedSpace (D.G.affinePoints 𝕂) X} (O : DiagramOrigin Z B),
    letI := O.galois
    (∀ (σ : Δ) r x, σ • B.left r x = B.left (σ • r) (σ • x)) ∧
    (∀ (σ : Δ) x r, σ • B.right x r = B.right (σ • x) (σ • r)) ∧
    (∀ x, (∀ σ : Δ, σ • x = x) ↔ Z.Rational ((B.chart O.δ).symm x)) ∧
    (∀ x, (∀ σ : Δ, σ • x = x) ↔
      x ∈ twistedCoset B (twistRationalMap F D.G).range (B.left O.x O.δ)) ∧
    ∀ (gamma : D.H.affinePoints 𝕂) (J : Unramified.DiagramJordan D gamma)
      {Q : DiagramUnramified O J.ε} {m a h b g p n : DiagramPinned F K}
      {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}
      {P : C.Comparison Q} {U : DiagramUnramifiedCharts Q L C}
      {I : DiagramInnerData L p} {S : DiagramShiftData I n}
      (A : DiagramUnramifiedAlignment U S) (R : Differential P),
    letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    WaldspurgerGroupBound F D.G → D.HasPinning → HasFixedRegularDirection D.t D.α →
    D.Toral gamma → Z.RationalH gamma → IsQuasiSplit b.group →
    DiagramUnramifiedAlignment.Regular L R gamma →
    (∀ δ, O.GeometricPair gamma δ → IsMulCommutative (B.centralizer δ)) →
    (∀ σ : Δ, σ • Q.point.twist.origin = Q.point.twist.origin) ∧
    (∀ σ : Δ, σ • Q.point.twist.base = Q.point.twist.base) ∧
    Nonempty (DiagramMatchingParameter A R gamma J.unipotent)


end Langlands.Endoscopy.Weighted
