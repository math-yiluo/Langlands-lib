import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.Endoscopy.TransferFactor.InnerFormStatements
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Torus.Weights

/-! The regular torus diagrams of ordinary Lie algebra endoscopy. -/
noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

variable {F : Type u} [Field F]

/-- A regular centralizer and the coordinate of the given point in its Lie algebra. -/
structure RegularChart {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (x : Space G) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ G
  maximal : IsMaximalTorus i
  represents : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i
  regular : Regular G x
  t : lieKernel T.toGrp F
  point : Lie.targetMap i F t = x.toMul

section
variable {G S : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]

/-- The Cartan identification must be induced by the given torus isomorphism. -/
def RegularChart.Induces {x : Space G} {z : Space S} (X : RegularChart x) (Z : RegularChart z)
    (a : X.T ≅ Z.T) (e : Cartan G x ≃ₗ[F] Cartan S z) : Prop :=
  ∀ v : Cartan G x, ∃ t, Lie.targetMap X.i F t = v.val.toMul ∧
    Lie.targetMap Z.i F (Lie.targetMap (CommGroupScheme.groupHom a.hom) F t) = (e v).val.toMul
end

variable (K : Type u) [Field K] [Algebra F K]
  (G S H : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

/-- A standard dual datum, the two rational splittings and the inner twist to `S`. -/
structure OrdinaryContext where
  L : MatrixLGroup (K ≃ₐ[F] K)
  datum : StandardEndoscopicDatum L
  sc : AlgebraicFundamentalGroup.Choice F S
  [coverAffine : IsAffineHom sc.cover.X.hom]
  [coverFinite : LocallyOfFiniteType sc.cover.X.hom]
  pinSC : GaloisPinningData F K sc.cover
  pinS : GaloisPinningData F K S
  pinH : GaloisPinningData F K H
  split : IsRationalSplitting pinS ∧ IsRationalSplitting pinH ∧ IsRationalSplitting pinSC
  ell : cocharacterLattice pinH.toSplitPinning.torus ≃+ cocharacterLattice pinS.toSplitPinning.torus
  jH : PinnedDualTorus pinH →* ComplexGL L.n
  dualS : ∃ j : PinnedDualTorus pinS →* ComplexGL L.n, ∃ x s,
    IsLGroupSplitting L.group pinS (MonoidHom.id _) j x s ∧
    IsCompatibleDualTori pinS pinH j jH ell.toAddMonoidHom
  dualH : ∃ x s, IsLGroupSplitting datum.group pinH (MonoidHom.id _) jH x s
  twist : affinePoints G (CommAlgCat.of F K) ≃* affinePoints S (CommAlgCat.of F K)
  algebraic : IsBaseChangePointIso F K twist
  u : (K ≃ₐ[F] K) → affinePoints sc.cover (CommAlgCat.of F K)
  inner : IsInnerTwistCochain F K sc twist u

attribute [instance] OrdinaryContext.coverAffine OrdinaryContext.coverFinite

variable {K G S H}
namespace OrdinaryContext
variable (C : OrdinaryContext K G S H)

/-- `a` is the restriction of the inner twist followed by conjugation. -/
def InnerAt {x : Space G} {z : Space S} (X : RegularChart x) (Z : RegularChart z)
    (a : X.T ≅ Z.T) (h : affinePoints C.sc.cover (CommAlgCat.of F K)) : Prop :=
  ∀ t : affinePoints X.T.toGrp (CommAlgCat.of F K),
    affinePointsTarget Z.T.toGrp Z.i (CommAlgCat.of F K)
        (affinePointsTarget X.T.toGrp (CommGroupScheme.groupHom a.hom) (CommAlgCat.of F K) t) =
      coverPoints F K C.sc h * C.twist (affinePointsTarget _ X.i (CommAlgCat.of F K) t) *
        (coverPoints F K C.sc h)⁻¹

/-- The admissible `H` to `S` identification carrying the specified rational element. -/
structure ImageAt (y : Space H) (z : Space S) where
  Y : RegularChart y
  Z : RegularChart z
  a : Y.T ≅ Z.T
  admissible : IsAdmissibleEmbedding C.pinS C.pinH C.ell.toAddMonoidHom Z.i Y.i a.hom
  point : Lie.targetMap (CommGroupScheme.groupHom a.hom) F Y.t = Z.t

/-- A diagram through the quasi-split inner form, with its lift in the simply connected cover. -/
structure Diagram (y : Space H) (x : Space G) where
  X : RegularChart x
  z : Space S
  target : C.ImageAt y z
  b : X.T ≅ target.Z.T
  lift : affinePoints C.sc.cover (CommAlgCat.of F K)
  inner : C.InnerAt X target.Z b lift
  point : Lie.targetMap (CommGroupScheme.groupHom b.hom) F X.t = target.Z.t

/-- The geometric `S`-regular locus on `H(F)` using the map of pinned tori over `K`. -/
def Rows : Set (Space H) := {y |
  ∃ (h : GeometricLie.Points K H) (v : lieKernel C.pinH.toSplitPinning.torus.toGrp K)
    (a : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus),
    (∀ t : cocharacterLattice C.pinH.toSplitPinning.torus, t ≫ a.hom = C.ell t) ∧
    adjoint H K h (GeometricLie.extend K H y).val = Additive.ofMul
      (Lie.kernelBaseChangeEquiv F K H K (Lie.targetMap C.pinH.toSplitPinning.inclusion K v)) ∧
    ∀ i, (Lie.characterValue (C.pinS.toSplitPinning.rootDatum.root i)
      (Lie.targetMap (CommGroupScheme.groupHom a.hom) K v).val : DualNumber K).snd ≠ 0}

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ : UnitaryAdditiveCharacter F}

/-- Compatibility for every rational inner identification, and for every image in `S`
whether or not it comes from `G`. -/
def Compatible (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ) : Prop :=
  P.IsKernel ∧ R.IsKernel ∧ Q.IsKernel ∧
  (∀ {x z} (X : RegularChart x) (Z : RegularChart z) (a : X.T ≅ Z.T)
    (h : affinePoints C.sc.cover (CommAlgCat.of F K)),
    C.InnerAt X Z a h → ∃ e, X.Induces Z a e ∧ CompatibleAt P R x z e) ∧
  ∀ {y z} (Y : C.ImageAt y z), ∃ e, Y.Y.Induces Y.Z Y.a e ∧ CompatibleAt Q R y z e

variable {C} {y y' : Space H} {x x' : Space G}

/-- Keep the simply connected cover fixed while varying the maximal torus. -/
abbrev Diagram.choice (d : C.Diagram y x) :=
  choiceWithTorus C.sc d.target.Z.i d.target.Z.maximal

/-- Evaluate the differential of a character at the common Lie coordinate. -/
def Diagram.rootValue (d : C.Diagram y x) (α : splitCharacters F K d.target.Z.T) : K :=
  let T := d.target.Z.T.toGrp
  let t := (Lie.kernelBaseChangeEquiv F K T K).symm
    (lieKernelMap T (Algebra.ofId F K) d.target.Z.t)
  (Lie.characterValue α t.val : DualNumber K).snd

variable [IsSepClosure F K]

/-- Taking the root values themselves as `a`-data makes every argument in `Δ_II` equal to one. -/
structure FactorChoice (d : C.Diagram y x) where
  aData : splitCharacters F K d.target.Z.T → Kˣ
  values : ∀ α ∈ rootFinset K d.target.Z.i, (aData α : K) = d.rootValue α
  sT : Multiplicative (d.choice.lattice K) →* ℂˣ
  transport : ∃ h e, IsConjugatingIso C.pinH d.target.Y.i h e ∧
    C.jH (sT.comp (cocharacterTransport C.pinH e d.target.a.hom).toMultiplicative) = C.datum.s
  I : ℂˣ
  splitting : IsDeltaIValue F K d.choice C.pinSC aData sT I

/-- The relative invariant of the inner twist, using the lifts of the two diagrams. -/
def RelativeCocycle (d : C.Diagram y x) (d' : C.Diagram y' x')
    {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (left : d.choice.scTorus ⟶ U) (right : d'.choice.scTorus ⟶ U)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K))) : Prop :=
  ∃ (t : (K ≃ₐ[F] K) → affinePoints d.choice.scTorus.toGrp (CommAlgCat.of F K))
    (t' : (K ≃ₐ[F] K) → affinePoints d'.choice.scTorus.toGrp (CommAlgCat.of F K)),
    ∀ σ : K ≃ₐ[F] K,
      scTorusPoints F K d.choice (t σ) = d.lift * C.u σ * (σ • d.lift)⁻¹ ∧
      scTorusPoints F K d'.choice (t' σ) = d'.lift * C.u σ * (σ • d'.lift)⁻¹ ∧
      z.val σ =
        (affinePointsTarget _ (CommGroupScheme.groupHom left) (CommAlgCat.of F K) (t σ))⁻¹ *
          affinePointsTarget _ (CommGroupScheme.groupHom right) (CommAlgCat.of F K) (t' σ)

/-- The factor of the first diagram relative to the second, without a discriminant. -/
def RelativeValue (d : C.Diagram y x) (d' : C.Diagram y' x') (v : ℂ) : Prop :=
  ∃ (c : FactorChoice d) (c' : FactorChoice d')
    (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (left : d.choice.scTorus ⟶ U) (right : d'.choice.scTorus ⟶ U)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val) (κ : fixedDual (torusAction F K U)) (III : ℂˣ),
    IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion left right ∧
    RelativeCocycle d d' left right z ∧
    IsSUElement C.sc C.pinS C.pinH C.ell.toAddMonoidHom d.target.Z.i d.target.Z.maximal
      d'.target.Z.i d'.target.Z.maximal d.target.Y.i d'.target.Y.i
      d.target.a.hom d'.target.a.hom left right c.sT c'.sT κ.val ∧
    HasTorusValue F K U κ (lcClass z hz) III ∧ v = (↑(c.I / c'.I * III) : ℂ)

end OrdinaryContext

/-- Identify the rows, fibres, and the relative normalization of the ordinary kernel data. -/
def OrdinaryGeometry [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsSepClosure F K] (C : OrdinaryContext K G S H) (D : OrdinaryData G H) : Prop :=
  D.rows = C.Rows ∧ (∀ y x, D.image y x ↔ Nonempty (C.Diagram y x)) ∧
  ∀ y x y' x', D.image y x → D.image y' x' →
    ∃ (d : C.Diagram y x) (d' : C.Diagram y' x'),
      OrdinaryContext.RelativeValue d d' (D.Δ y x / D.Δ y' x')

/-- Finite rational transversals for each row and each reverse fibre separately. The last
transversals supply the denominators in the reverse sum. -/
def OrdinaryFinite (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H) : Prop :=
  (∀ y ∈ D.rows, Nonempty (Orbits G {x | D.image y x}) ∧
    Nonempty (Orbits H (stable H K y))) ∧
  ∀ z, Regular G z → Nonempty (Orbits H {w | D.image w z}) ∧
    ∀ w, D.image w z → Nonempty (Orbits H (stable H K w))

end Langlands.Endoscopy.LieTrace
