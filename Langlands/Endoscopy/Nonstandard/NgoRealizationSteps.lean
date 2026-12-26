import Langlands.Endoscopy.Nonstandard.NgoRealization
import Langlands.Endoscopy.Weighted.LocalModelTorsor
import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.Ngo.Nonstandard.CameralCharacters
import Langlands.LocalField.AlgebraicExtensionValuation

/-! # Steps of the Laurent realization by Ngô's local pairs -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped ValuativeRel TensorProduct WithZero _root_.CategoryTheory.MonObj
open ToralTwist

attribute [local instance] LocalField.Laurent.valuativeRel

section Laurent

variable (k : Type) [Field k]

/-- The valuation ring of the valuative relation on `k((t))` is the ring of the `t`-adic
valuation. -/
theorem laurent_mem_integers (x : LaurentSeries k) :
    x ∈ 𝒪[LaurentSeries k] ↔ x ∈ (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).integer := by
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff,
    ← (ValuativeRel.valuation (LaurentSeries k)).vle_one_iff,
    ← (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).vle_one_iff]

/-- The coefficient field `k` inside the valuation ring `k[[t]]` of `k((t))`, by constant power
series. -/
@[instance_reducible]
def laurentAlgebra : Algebra k ↥𝒪[LaurentSeries k] :=
  RingHom.toAlgebra (RingHom.codRestrict
    ((FML.ringOfIntegers (LaurentSeries k)).subtype.comp (LocalField.Laurent.coefficientInclusion k))
    𝒪[LaurentSeries k] (fun a => (laurent_mem_integers k _).mpr (by
      rw [LocalField.Laurent.valuedIntegers_eq_ringOfIntegers]
      exact (LocalField.Laurent.coefficientInclusion k a).property)))

/-- The generic point `Spec k((t)) → Spec k[[t]]` of the Laurent disc. -/
abbrev laurentPoint : Spec (CommRingCat.of (LaurentSeries k)) ⟶
    Spec (CommRingCat.of ↥𝒪[LaurentSeries k]) :=
  Spec.algebraMap ↥𝒪[LaurentSeries k] (LaurentSeries k)

end Laurent

attribute [local instance] laurentAlgebra

section Points

variable {k : Type} [Field k]
local notation "K" => SeparableClosure (LaurentSeries k)

/-- A toral point `X : D.X →ₗ[ℤ] K`, with `K` the separable closure of `k((t))`, as the
`K`-point of the split Cartan space `Spec Sym(k ⊗ D.X)` over the disc: the coordinate function of a
character `χ` takes the value `X χ`. -/
def toralPointMorphism {D : BasedDatum.{0,0,0}} (X : ToralPoint D K) :
    geometricTest (laurentPoint k) K ⟶
      (Over.pullback (Spec.algebraMap k ↥𝒪[LaurentSeries k])).obj (toralSpace k D.X) :=
  letI : Algebra k K := ((algebraMap (LaurentSeries k) K).comp
    ((algebraMap ↥𝒪[LaurentSeries k] (LaurentSeries k)).comp (algebraMap k ↥𝒪[LaurentSeries k]))).toAlgebra
  let φ : toralAlgebra k D.X →ₐ[k] K := SymmetricAlgebra.lift (LinearMap.liftBaseChange k X)
  Over.homMk (Limits.pullback.lift (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (geometricTest (laurentPoint k) K).hom (by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (toralAlgebra k D.X))) =
        (Spec.map (CommRingCat.ofHom (algebraMap (LaurentSeries k) K)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ↥𝒪[LaurentSeries k] (LaurentSeries k)))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k ↥𝒪[LaurentSeries k]))
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact φ.comp_algebraMap)) (Limits.pullback.lift_snd _ _ _)

end Points

/-- The number `q ^ (-v / 2)`, where `q` is the residue cardinality of `F` and `v` is the valuation,
extended to the separable closure and normalized on `F`, of the product of the values of a toral
point on all roots. When the product is nonzero (the point is regular) this is the square root of
the normalized absolute value of the product. When the product is zero its valuation is infinite,
which is replaced by `0`, so the definition gives `1` there and not the square root `0`. -/
def toralDiscriminantFactor {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum} (X : ToralPoint D (SeparableClosure F)) : ℝ :=
  (LocalField.residueCardinality F : ℝ) ^
    (-(LocalField.algebraicExtensionAddValuation F (SeparableClosure F) X.rootProduct).untopD 0 / 2)

attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType

local notation "BC" k => CommGroupScheme.baseChange
  (algebraBaseMap (LaurentSeries k) (SeparableClosure (LaurentSeries k)))

/-- One side of the Laurent realization at the full Levi subset. Given an unramified torsor
`P` over `k[[t]]` for the finite group `Γ`, with a geometric frame `q` on which Galois acts through
`π`, and a toral twist `M` of the split Cartan along `P` with a twisted Weyl scheme `W`, there is
an unramified stable Lie family with the prescribed diagram such that at every integral regular
parameter, every chart of the family at a toral point `X` of the parameter and every Haar measure
`dt` on the chart torus used by the family, the following hold. The characteristic parameter `c`
of `X` in the frame `q` extends to the integers and is regular; there are a cameral torus `J` over
`c`, a stable Lie orbit `s` for `J` with a pinned description over `M`, a lattice chart of `J` at
the lift of `X` and an isomorphism `φ` from the chart torus to `J` carrying the character
coordinates of the chart to those of the lattice chart; and, for the transported measure `dt'`, the
stable value of the family is the discriminant factor of `X` times the stable Lie integral of
`s`. -/
def LaurentHalfStatement : Prop :=
  ∀ {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut)
    {S : Set D.I} (h : IsLevi D σ S), S = Set.univ →
    ∀ (k : Type) [Field k] [Finite k], GoodCharacteristic k D.base →
    (∀ g, (σ g).indexEquiv '' D.simple = D.simple) →
    ∀ (π : UnramifiedQuotient (LaurentSeries k) Γ) {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
      (R : InducedDiagram (trivial h)) (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries k) p],
      GroupGoodAt D σ p → ¬ p ∣ Nat.card Γ →
      ∀ (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[LaurentSeries k])) Γ)
        (q : P.F.obj (op (geometricTest (laurentPoint k) (SeparableClosure (LaurentSeries k))))),
        (∀ τ, P.F.map (LocalModel.galoisOver τ).op q =
          P.act q (LocallyConstant.const _ (π.proj τ))) →
      ∀ (M : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P σ) (W : M.Weyl),
      ∃ U : StableLieFamily h π e, U.A = R ∧ U.Unramified ∧
        ∀ (m : U.MeasureSystem) (b : IntegralRegularParameter π σ S)
          (X : ToralPoint D (SeparableClosure (LaurentSeries k)))
          (C : (U.withMeasures m).Chart b.val X),
          letI : TopologicalSpace (rationalPoints C.T.toGrp) :=
            rationalPointTopology (LaurentSeries k) C.T.X
          letI : MeasurableSpace (rationalPoints C.T.toGrp) := borel _
          ∀ (dt : pointMeasure C.T), dt.IsHaarMeasure → (U.withMeasures m).Uses C dt →
          ∃ (section₀ : Over.mk (𝟙 (Spec (CommRingCat.of ↥𝒪[LaurentSeries k]))) ⟶ M.base.bundle)
            (c : Over.mk (laurentPoint k) ⟶ M.base.bundle)
            (hc : M.space.chart q (toralPointMorphism X) ≫ M.cover =
              geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k)) ≫ c)
            (J : CameralTorus W c) (s : ReductiveLieOrbit J.group) (_ : PinnedOrbit M s)
            (L : chartAt J ⟨q, M.space.chart q (toralPointMorphism X)⟩ hc)
            (φ : C.T ≅ J.group),
            letI : TopologicalSpace (rationalPoints J.group.toGrp) :=
              rationalPointTopology (LaurentSeries k) J.group.X
            letI : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
            ∃ (dt' : pointMeasure J.group) (_ : dt'.IsHaarMeasure),
              c.left = laurentPoint k ≫ section₀.left ∧ c.left ⁻¹ᵁ M.regular = ⊤ ∧
              L.char = ((U.withMeasures m).coordinates C).trans
                (chartPullback ((BC k).mapIso φ.symm)) ∧
              dt' = dt.map (rationalPoints.map (CommGroupScheme.groupHom φ.hom)) ∧
              (U.withMeasures m).stable b.val = (toralDiscriminantFactor X : ℂ) * s.orbital dt'

/-- The paired Cartan isomorphism of a paired twist carries the lift of a toral point, read in a
common frame, to the lift of its paired toral point. -/
def PairedFrameStatement : Prop :=
  ∀ {A B : BasedDatum.{0,0,0}} (ψ : Isogeny A B) (k : Type) [Field k] [Finite k]
  {Γ : Type} [Group Γ] {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[LaurentSeries k])) Γ}
  {a : Γ →* A.datum.Aut} {b : Γ →* B.datum.Aut}
  (M : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P a)
  (N : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P b)
  (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle),
  GoodResidueCharacteristic ψ k → IsPairedTwistIso ψ M N g h →
  ∀ (q : P.F.obj (op (geometricTest (laurentPoint k) (SeparableClosure (LaurentSeries k)))))
    (X : ToralPoint A (SeparableClosure (LaurentSeries k)))
    (Y : ToralPoint B (SeparableClosure (LaurentSeries k))),
    PairedPoint ψ X Y →
    M.space.chart q (toralPointMorphism X) ≫ g.hom = N.space.chart q (toralPointMorphism Y)

/-- Paired regular toral points at the full Levi pair have the same discriminant factor. -/
def PairedDiscriminantStatement : Prop :=
  ∀ {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} (M : LeviPair ρ), M.first = Set.univ → M.second = Set.univ →
  ∀ (k : Type) [Field k] [Finite k], GoodResidueCharacteristic ψ k →
  ∀ (X : ToralPoint A (SeparableClosure (LaurentSeries k)))
    (Y : ToralPoint B (SeparableClosure (LaurentSeries k))),
    PairedPoint ψ X Y → ToralRegular X → toralDiscriminantFactor X = toralDiscriminantFactor Y

/-- Paired Haar measures transport along isomorphisms of the two tori, with the character
coordinates transported by the same isomorphisms, when the transported measures are Haar
measures. -/
def PairedHaarTransportStatement : Prop :=
  ∀ {A B : BasedDatum.{0,0,0}} (ψ : Isogeny A B) {F : Type} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {T T' U U' : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
  [IsAffine T'.X.left] [IsAffine U.X.left] [IsAffine U'.X.left] (φ : T ≅ T') (φ' : U ≅ U')
  (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U),
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : TopologicalSpace (rationalPoints T'.toGrp) := rationalPointTopology F T'.X
  letI : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  letI : TopologicalSpace (rationalPoints U'.toGrp) := rationalPointTopology F U'.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel _
  letI : MeasurableSpace (rationalPoints T'.toGrp) := borel _
  letI : MeasurableSpace (rationalPoints U.toGrp) := borel _
  letI : MeasurableSpace (rationalPoints U'.toGrp) := borel _
  ∀ (mu : pointMeasure T) (nu : pointMeasure U),
    (mu.map (rationalPoints.map (CommGroupScheme.groupHom φ.hom))).IsHaarMeasure →
    (nu.map (rationalPoints.map (CommGroupScheme.groupHom φ'.hom))).IsHaarMeasure →
    PairedHaar ψ e d mu nu →
    PairedHaar ψ (e.trans (chartPullback
        ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).mapIso φ.symm)))
      (d.trans (chartPullback
        ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).mapIso φ'.symm)))
      (mu.map (rationalPoints.map (CommGroupScheme.groupHom φ.hom)))
      (nu.map (rationalPoints.map (CommGroupScheme.groupHom φ'.hom)))

/-- The one-sided realization and the three pairing statements give the Laurent realization by
Ngô's local pairs. -/
def LaurentRealizationStepsStatement : Prop :=
  LaurentHalfStatement → PairedFrameStatement → PairedDiscriminantStatement →
    PairedHaarTransportStatement → LaurentRealizationStatement

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
