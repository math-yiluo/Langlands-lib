import Langlands.Endoscopy.Weighted.DiagramIntegral
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramRelative
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramTorusMatch

/-! # The base scalar for matched pinnings on a covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.CoveringLevi
open LocalGalois LocalGalois.Separable ValuativeRel
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory


/-- One matched torus and its roots in the common Levi. The order of the
semisimple point and the tameness of the characters are explicit. -/
structure MatchedRoots (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] where
  D : BasedDatum.{0,0,0}
  D' : BasedDatum.{0,0,0}
  E : BasedDatum.{0,0,0}
  A : BasedDatum.{0,0,0}
  B : BasedDatum.{0,0,0}
  H : BasedDatum.{0,0,0}
  G : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D D' E A B
  P : DiagramRootTable T
  C : DiagramAmbient P H G
  K : Type
  [norm : NormedField K]
  [alg : Algebra F K]
  [zero : CharZero K]
  [ultra : IsUltrametricDist K]
  [complete : CompleteSpace K]
  [finite : FiniteDimensional F K]
  S : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom S.toGrp.X.hom]
  R : DiagramRootChart C K S
  m : DiagramTorusMatch R
  q : DiagramTransferRoots R
  h : DiagramFolding C
  c : DiagramLeviRoots R
  odd : 2 < residueChar F
  n : ℕ
  order : ¬residueChar F ∣ n
  torsion : m.ε ^ n = 1
  roots : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y
  asymmetric : ∀ i, ¬R.Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1
  tame : ∀ i, TameRootCharacter (q.χ i)

attribute [instance] MatchedRoots.norm MatchedRoots.alg MatchedRoots.zero MatchedRoots.ultra
  MatchedRoots.complete MatchedRoots.finite MatchedRoots.affine

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Γ" => Gal(SeparableClosure F/F)

/-- A matched orbit embedding and the pinning and dual data on the common
Levi, independent of the ambient faces used for the weights. -/
structure MatchedPinning (R : MatchedRoots F) where
  W : Type
  [weil : Group W]
  [top : TopologicalSpace W]
  U : Type
  V : Type
  U' : Type
  V' : Type
  [u : CommGroup U]
  [v : CommGroup V]
  [u' : CommGroup U']
  [v' : CommGroup V']
  J : Type
  J' : Type
  Y' : Type
  [sc : Group J]
  [adj : Group J']
  [act : MulDistribMulAction Γ J]
  [act' : MulAction Γ Y']
  L : Type
  M : Type
  [left : Group L]
  [right : Group M]
  [wl : MulDistribMulAction W L]
  [wr : MulDistribMulAction W M]
  C : TorusComplex Γ U V
  D : TorusComplex W U' V'
  B : TwistedSpace J' Y'
  π : J →* J'
  ρ : L →* M
  Q : TorusComplex.Pairing C D
  t : PinnedTorus C B π
  Z : WeilTorus D ρ
  S : Type
  Y : Type
  A : Type
  [levi : Group S]
  [gs : MulDistribMulAction Γ S]
  [gy : MulAction Γ Y]
  [sy : MulAction S Y]
  [compat : SMulDistribClass Γ S Y]
  x : MulAction.fixedPoints Γ Y
  [a : CommGroup A]
  [ga : MulDistribMulAction Γ A]
  p : LieSplitting S x A
  χ : LocallyConstantH1 Γ A →* ℂˣ
  i : OrbitEmbedding (R.m.leviOrbit R.q R.h p χ R.c) t
  ct : t.Conjugation
  regular : C.regular (t.relative i.j p.inverse).1

namespace MatchedPinning

attribute [instance] weil top u v u' v' sc adj act act' left right wl wr levi gs gy sy compat a ga

variable {R : MatchedRoots F} (E : MatchedPinning R)

/-- The factor on the stable orbit for the projected Lie element. -/
abbrev orbit := R.m.leviOrbit R.q R.h E.p E.χ R.c

/-- The corrected leading term times the inverse relative pairing. -/
def relative := R.q.relativeConstant E.Q E.t E.Z E.p R.m.ε E.i.j

variable {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
  {B₁ : TwistedSpace G₁ X₁} {B₂ : TwistedSpace G₂ X₂}
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B₂) (δ : X₁) (γ₀ : X₂)

/-- Absolute multiplier relative to the Lie factor at the common base. -/
def multiplier : ℂˣ := OrbitEmbedding.scalar E.Q E.Z R.q.factor (R.R.value (R.m.ε * R.m.g))
  (R.q.regular R.m.regular) lam₁ lamZ E.orbit E.t δ γ₀

theorem multiplier_eq (hχ : E.i.j.character E.Q E.Z.cycle = E.orbit.χ) :
    (E.multiplier lam₁ lamZ δ γ₀ : ℂ) = E.relative * (((lam₁.value δ)⁻¹ * lamZ.value γ₀ : ℂˣ) : ℂ) :=
  R.q.leviLieOrbit_scalar E.Q E.t E.Z E.p E.χ R.m.ε E.i.j R.m.hexp R.m.continuous R.m.split
    R.m.bound R.odd R.order R.torsion R.m.nilpotent R.m.exponential R.m.regular R.h R.m.roots
    R.c R.m.barred (R.m.fields R.q R.h) (R.m.cover_regular_of_levi R.c) R.m.splitting R.m.x R.m.y
    R.m.coord rfl R.roots R.asymmetric lam₁ lamZ δ γ₀ E.regular hχ R.tame

/-- On the two chosen cosets the relative constant is the entire multiplier. -/
theorem multiplier_of_mem (hχ : E.i.j.character E.Q E.Z.cycle = E.orbit.χ)
    (hδ : δ ∈ lam₁.coset) (hγ₀ : γ₀ ∈ lamZ.coset) :
    (E.multiplier lam₁ lamZ δ γ₀ : ℂ) = E.relative := by
  rw [E.multiplier_eq lam₁ lamZ δ γ₀ hχ, lam₁.value_of_mem hδ, lamZ.value_of_mem hγ₀,
    inv_one, one_mul, Units.val_one, mul_one]

/-- Integral comparison data in the case of root characters trivial on units.
Only one Frobenius coordinate of the relative cocycle is tested. -/
structure FrobeniusTest (E : MatchedPinning R) where
  [dualTop : TopologicalSpace E.U']
  g₀ : E.J
  pin : E.t.g = g₀ * E.i.incl E.p.g
  period : ¬residueChar F ∣ R.T.n
  units : ∀ i (u : R.R.rootField i), ‖u‖ = 1 → R.q.χ i u = 1
  unit_a : ∀ i, ‖(R.q.a i : R.R.rootField i)‖ = 1
  unit_b : ∀ i, ‖(R.q.b i : R.R.rootField i)‖ = 1
  Λ : Type
  [comm : CommGroup Λ]
  P : PointReciprocity E.Q Λ
  unramified : ∀ i ∈ P.inertia, E.Z.t i = 1
  model : IntegralPointModel F E.C.act₀
  φ : Γ
  lift : SepClosed.absoluteResidueHom F (SeparableClosure F) φ =
    Galois.FiniteField.arithmeticFrobenius 𝓀[F]
  val : ∀ a, P.val (E.C.d (model.inclusion a)) = 1
  lc : IsLocallyConstant E.t.v
  integral : model.model.HasIntegralCoordinates (SeparableClosure F)
    (E.p.integralCoordinate E.t E.χ E.i model φ)
  fixed : ∀ σ ∈ separableInertia F, σ • g₀ = g₀
  prod : ∀ σ ∈ separableInertia F, E.t.sc (E.t.r σ) * E.t.n σ =
    E.i.incl ((E.p.r σ).val * E.p.n σ)
  point : P.val E.t.ν = 1

set_option maxHeartbeats 900000 in
theorem relative_one (H : E.FrobeniusTest) : E.relative = 1 := by
  let := H.dualTop
  let := H.comm
  exact R.q.relativeConstant_one E.Q E.t E.Z E.p E.χ R.m.ε E.i.j R.m.hexp R.m.continuous
    R.m.split R.m.bound R.odd R.order R.torsion E.regular E.i rfl H.g₀ H.pin H.period H.units
    H.unit_a H.unit_b H.P H.unramified (H.model.frobenius H.φ H.lift) H.model.lang
    H.model.inclusion H.model.injective H.model.act_inclusion H.val H.lc
    (E.p.difference_integral E.t E.χ E.i H.g₀ H.model H.φ H.pin H.lift E.regular H.lc H.fixed
      H.prod H.integral) H.fixed H.prod H.point

end MatchedPinning
end Langlands.Endoscopy.Weighted.CoveringLevi
