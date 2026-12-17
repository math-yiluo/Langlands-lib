import Langlands.Ngo.Local.CameralNaturality
import Langlands.Ngo.Local.PicardDual
import Langlands.Topology.ComponentGroup

/-! # Duality from the geometric component sequence -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme.Diagonalizable
open GroupScheme Langlands.Topology Representation Multiplicative

universe u v t r w w' l z

/-- The two groups have canonical small models. On the full group use the actual
characters, and on schemes use the small models for both diagonalizable groups. -/
def RealizesPicardDual (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (π : I →* D.datum.weylGroup) {K : Type v} [Field K] (j : CentreTorsionEquiv D π K)
    {P₀ : Type w} {P : Type w'} [Group P₀] [Group P] (g : P₀ →* P)
    (e : P₀ ≃* Multiplicative (cocharacterRep D π).Coinvariants) : Prop :=
  let β := cocharacterRep D π
  let a := (Coinvariants.mk β).toAddMonoidHom
  let q := (coinvariantMap D π).toAddMonoidHom.rangeRestrict
  let c := centreToCoinvariants D π j
  let b := g.comp (e.symm.toMonoidHom.comp a.toMultiplicative)
  Small.{v} P₀ ∧ Small.{v} P ∧
  (∃! d : P ≃* Multiplicative (auxiliaryImage D π),
    ∀ x, d (g x) = ofAdd (q (e x).toAdd)) ∧
  Function.MulExact (e.symm.toMonoidHom.comp c) g ∧
  (∀ {k : Type z} [Field k] [IsAlgClosed k] (κ : Multiplicative D.Y →* kˣ),
    (∃! χ : P →* kˣ, χ.comp b = κ) ↔ π.range ≤ dualRootWeyl D κ) ∧
  (∀ κ : DualTorus D, (∃! χ : P →* ℂˣ, χ.comp b = κ) ↔
    ∃! h : I →* (kappaRootDatum D κ).weylGroup, (kappaWeyl D κ).comp h = π) ∧
  ∀ A : CommRingCat.{v},
    let i₀ := restrictMap A a
    let i := restrictMap A q
    let zc := restrictMap A (Λ' := Additive (DiagonalComponents K (D.X ⧸ Q D))) c.toAdditiveLeft
    IsClosedImmersion i₀.hom.hom.left ∧ IsClosedImmersion i.hom.hom.left ∧
    IsClosedImmersion (restrictMap A (auxiliaryProjection D π)).hom.hom.left ∧
    i ≫ i₀ = restrictMap A (auxiliaryProjection D π) ∧
    (∀ (U : Over (Spec A)) (x : U ⟶ (groupScheme A D.Y).X),
      (∀ h : I, x ≫ (restrictMap A (β h).toAddMonoidHom).hom.hom = x) ↔
        ∃! y : U ⟶ (groupScheme A β.Coinvariants).X, y ≫ i₀.hom.hom = x) ∧
    ∀ (U : Over (Spec A)) (x : U ⟶ (groupScheme A β.Coinvariants).X),
      x ≫ zc.hom.hom = 1 ↔ ∃! y : U ⟶ (groupScheme A (auxiliaryImage D π)).X,
        y ≫ i.hom.hom = x

/-- Pass from the boundary of the component sequence and the classes of integral
central sections to the diagonalizable duals, allowing large geometric points. -/
def PicardComponentDualStatement : Prop :=
  ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type v} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L),
    letI := discResidue K
    ∀ (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K)
      (hb : ∀ w ∈ π.range, ∀ a, s (b (ρ w a)) = s (b a)),
    CameralCentreFormula D θ π ρ y b s hb →
    let τ := characterAction D.datum
    let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    let res := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K)))
    let M := (cocharacterRep D π).Coinvariants
    ∀ (f : FixedWeil.points ρ τ F →* Multiplicative M),
    (∀ p, HasCameralClass D θ π (weilGenericEval ρ τ y p) (f p)) →
    ∀ {H : Type w} {G : Type w'} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
      [SeparatelyContinuousMul H] [SeparatelyContinuousMul G] {T : Type l} [Group T]
      (δ : T →* H) (p : H →* G) (hp : Continuous p),
    let g := componentMap p hp
    let boundary := (componentProjection H).comp δ
    Function.Surjective g → Function.MulExact boundary g →
    ∀ e : ComponentGroup H ≃* Multiplicative M,
    (∀ m, ofAdd m ∈ boundary.range.map e.toMonoidHom ↔
      ∃ χ, f (res (weilCentre D ρ O χ)) = ofAdd m) →
    (∀ x, g x = 1 ↔ coinvariantMap D π (e x).toAdd = 0) ∧
    ∃ j : CentreTorsionEquiv D π K, IsCameralPair D θ π ρ y f j ∧
      boundary.range.map e.toMonoidHom = (centreToCoinvariants D π j).range ∧
      RealizesPicardDual.{u,v,t,w,w',z} D π j g e

end Langlands.Ngo.Local
