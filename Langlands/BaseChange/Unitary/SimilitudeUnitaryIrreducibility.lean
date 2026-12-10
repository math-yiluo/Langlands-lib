import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Galois.Local.SeparableUnramifiedStatement
import Langlands.GroupScheme.Adjoint.Quotient
import Langlands.GroupScheme.Derived.CocenterQuotientStatement
import Langlands.GroupScheme.IntegralModelReduction
import Langlands.GroupScheme.Rational.LeviSubgroup
import Langlands.GroupScheme.Rational.RelativeRoots
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityStatement
import Langlands.GroupScheme.Torus.Relative

/-! # Irreducibility of unitary unramified principal series -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary

open PrincipalSeries
open Langlands.Group.RelativeWeyl

universe u

namespace PrincipalSeries

abbrev FieldGroup (k : Type u) [Field k] := GroupScheme (Spec (CommRingCat.of k))
abbrev FieldCommGroup (k : Type u) [Field k] := CommGroupScheme (Spec (CommRingCat.of k))

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A Borel pair extending to a reductive integral model of a connected reductive
group, with geometric Borels in the generic and special fibres. The level is the
image of the model's integral points. -/
structure RationalBorelModel (k : Type u) [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] (B : BorelData G) where
  group : FieldGroup k
  reductive : IsConnectedReductive group
  model : IntegralModel ↥𝒪[k] k group
  model_reductive : IsReductive model.group
  points : rationalPoints group ≃* G
  topology :
    letI : IsAffineHom group.X.hom := reductive.isAffineHom
    letI : IsAffine group.X.left := isAffine_of_isAffineHom group.X.hom
    letI : TopologicalSpace (rationalPoints group) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology k group.X
    IsHomeomorph points
  level_eq : model.integralPoints.map points.toMonoidHom = B.level.subgroup
  torus : FieldCommGroup k
  borel : FieldGroup k
  torusToBorel : torus.toGrp ⟶ borel
  borelMap : borel ⟶ group
  isBorelPair : IsGeometricBorelSubgroup borelMap ∧
    IsMaximalTorus (T := torus) (torusToBorel ≫ borelMap)
  integralBorel : IntegralModel ↥𝒪[k] k borel
  integralBorelMap : integralBorel.Hom model borelMap
  integralBorel_closed : IsClosedSubgroup integralBorelMap.hom
  integralTorus : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[k]))
  integralTorus_isTorus : RelativeTorus.IsTorus integralTorus.toGrp
  integralTorusToBorel : integralTorus.toGrp ⟶ integralBorel.group
  integralTorus_closed : IsClosedSubgroup (integralTorusToBorel ≫ integralBorelMap.hom)
  integralTorusGenericIso :
    (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).obj integralTorus ≅ torus
  integralTorus_generic :
    (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).map integralTorusToBorel ≫
      integralBorel.genericIso.hom =
    CommGroupScheme.groupHom integralTorusGenericIso.hom ≫ torusToBorel
  specialFibre_borelPair :
    let b := IntegralModel.residueBaseMap ↥𝒪[k]
    let F := GroupScheme.baseChange b
    IsGeometricBorelSubgroup (F.map integralBorelMap.hom) ∧
      IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj integralTorus)
        (F.map (integralTorusToBorel ≫ integralBorelMap.hom))
  [borel_affine : IsAffineHom borel.X.hom]
  radical : FieldGroup k
  radicalMap : radical ⟶ borel
  isRadical : LeviSubgroup.IsGeometricUnipotentRadical radicalMap
  torus_eq : ((rationalPoints.map (torusToBorel ≫ borelMap)).range.map points.toMonoidHom) = B.borel.M
  borel_eq : ((rationalPoints.map borelMap).range.map points.toMonoidHom) = B.borel.P
  radical_eq : ((rationalPoints.map (radicalMap ≫ borelMap)).range.map points.toMonoidHom) = B.borel.U

attribute [instance] RationalBorelModel.borel_affine

namespace RationalBorelModel

variable {B : BorelData G} (M : RationalBorelModel k B)

/-- The actual map from field points of the algebraic maximal torus to the point torus. -/
def torusPoints : rationalPoints M.torus.toGrp →* B.borel.M :=
  ((M.points.toMonoidHom.comp (rationalPoints.map (M.torusToBorel ≫ M.borelMap))).codRestrict
    B.borel.M fun x => M.torus_eq ▸ ⟨_, ⟨x, rfl⟩, rfl⟩)

/-- The full scheme-theoretic centre is represented by an induced torus. -/
def HasInducedCenter : Prop :=
  ∃ (Z : FieldCommGroup k) (z : Z.toGrp ⟶ M.group),
    IsInducedTorus Z ∧ IsSchemeTheoreticCenter z

end RationalBorelModel

section AdjointQuotient

variable {A : Type u} [Group A] [TopologicalSpace A] {B : BorelData G} {BA : BorelData A}
  (M : RationalBorelModel k B) (MA : RationalBorelModel k BA)

/-- The fppf central quotient on the group and on the maximal torus, with the
same induced torus as the full kernel. -/
structure AdjointComparison where
  center : FieldCommGroup k
  center_induced : IsInducedTorus center
  centerToTorus : center.toGrp ⟶ M.torus.toGrp
  centerInGroup : IsSchemeTheoreticCenter (centerToTorus ≫ M.torusToBorel ≫ M.borelMap)
  centerInTorus : IsClosedSubgroup centerToTorus
  quotient : M.group ⟶ MA.group
  isAdjointQuotient : IsAdjointQuotient quotient
  quotientTorus : M.torus.toGrp ⟶ MA.torus.toGrp
  quotientTorus_fppf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range centerToTorus) quotientTorus
  torus_square : M.torusToBorel ≫ M.borelMap ≫ quotient =
    quotientTorus ≫ MA.torusToBorel ≫ MA.borelMap
  quotientBorel : M.borel ⟶ MA.borel
  borel_square : M.borelMap ≫ quotient = quotientBorel ≫ MA.borelMap
  radicalIso : M.radical ≅ MA.radical
  radical_square : M.radicalMap ≫ quotientBorel = radicalIso.hom ≫ MA.radicalMap
  pT : B.borel.M →* BA.borel.M
  pT_on_points : pT.comp M.torusPoints = MA.torusPoints.comp (rationalPoints.map quotientTorus)
  pT_torusLevel : B.torusLevel.subgroup.map pT = BA.torusLevel.subgroup
  derived : FieldGroup k
  derivedMap : derived ⟶ M.group
  isDerived : IsDerivedSubgroup derivedMap
  cocenter : FieldCommGroup k
  cocenterTorus : IsTorus cocenter.toGrp
  cocenterQuotient : M.group ⟶ cocenter.toGrp
  cocenter_fppf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range derivedMap) cocenterQuotient

namespace AdjointComparison

variable {M MA} (Q : AdjointComparison M MA)

/-- The adjoint quotient on the actual ambient point groups. -/
def pG : G →* A :=
  MA.points.toMonoidHom.comp ((rationalPoints.map Q.quotient).comp M.points.symm.toMonoidHom)

/-- The cocentre quotient on the actual ambient point group. -/
def cG : G →* rationalPoints Q.cocenter.toGrp :=
  (rationalPoints.map Q.cocenterQuotient).comp M.points.symm.toMonoidHom

/-- The point maps on the groups and their maximal tori commute with inclusion. -/
theorem pG_on_torus (x : rationalPoints M.torus.toGrp) :
    Q.pG (M.torusPoints x : G) = (Q.pT (M.torusPoints x) : A) := by
  have ht := DFunLike.congr_fun Q.pT_on_points x
  simp only [MonoidHom.comp_apply] at ht
  rw [ht]
  change MA.points (rationalPoints.map Q.quotient
    (M.points.symm (M.points (rationalPoints.map (M.torusToBorel ≫ M.borelMap) x)))) =
    MA.points (rationalPoints.map (MA.torusToBorel ≫ MA.borelMap)
      (rationalPoints.map Q.quotientTorus x))
  have h := congrArg (fun f : M.torus.toGrp ⟶ MA.group =>
    MA.points (rationalPoints.map f x)) Q.torus_square
  simpa [rationalPoints.map_apply, Category.assoc] using h

end AdjointComparison

variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  [IsTopologicalGroup A] [LocallyCompactSpace A]

/-- S6(i). The central quotient is surjective on group and torus points, and the
inducing character of the twist descends to an unramified unitary character of the
adjoint torus. The twisted principal series is the inflation of the adjoint one. -/
def InducedCenterAdjointTwist (Q : AdjointComparison M MA) : Prop :=
  Function.Surjective Q.pG ∧ Function.Surjective Q.pT ∧
  ∀ (χ : B.UnramifiedCharacter), χ.IsUnitary →
    ∃ (ξc : rationalPoints Q.cocenter.toGrp →* ℂˣ) (ψ : BA.UnramifiedCharacter),
      (∀ z, ‖(ξc z : ℂ)‖ = 1) ∧ ψ.IsUnitary ∧
      let ξ := ξc.comp Q.cG
      B.level.subgroup ≤ ξ.ker ∧
      χ.toMonoidHom = (ξ.comp B.borel.M.subtype) * ψ.toMonoidHom.comp Q.pT ∧
      Nonempty ((Langlands.twist ξ⁻¹ (B.principalSeries χ).representation).Equiv
        ((BA.principalSeries ψ).representation.comp Q.pG))

end AdjointQuotient

section RootModel

variable {B : BorelData G} (M : RationalBorelModel k B) {T : TorusCoordinates B}
  (R : RootData T)

/-- Root coordinates certified by the split torus, its uniformizer points and the
actual Lie weights of the Borel subgroup. -/
structure RationalRootModel where
  split : FieldCommGroup k
  splitToTorus : split.toGrp ⟶ M.torus.toGrp
  maximalSplit : IsMaximalSplitTorus (splitToTorus ≫ M.torusToBorel ≫ M.borelMap)
  lattice : cocharacterLattice split ≃+ T.Lattice
  uniformizer : kˣ
  ord_uniformizer : (LocalFieldData.ofInstances k).discreteValuation (uniformizer : k) =
    WithZero.exp (-1)
  valuation_uniformizer : ∀ ν : cocharacterLattice split,
    let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm uniformizer
    T.valuation (M.torusPoints (rationalPoints.map (Additive.toMul ν ≫ splitToTorus) x)) =
      Multiplicative.ofAdd (lattice ν)
  q_eq : T.q = (LocalFieldData.ofInstances k).residueCardinality
  positiveRoots : Fin R.count → characterLattice split
  pairing : ∀ i ν, R.root i (lattice ν) = latticePairing split (positiveRoots i) ν
  nonmultipliable : ∀ i, 2 • positiveRoots i ∉ relativeRoots (splitToTorus ≫ M.torusToBorel)
  positiveRoots_complete : ∀ α,
    α ∈ relativeRoots (splitToTorus ≫ M.torusToBorel) ↔
      (∃ i, α = positiveRoots i) ∨ ∃ i f, R.kind i = .multipliable f ∧
        2 • α = positiveRoots i
  rootMultiplicity : ∀ i,
    Module.finrank k (weightSpace (splitToTorus ≫ M.torusToBorel) (positiveRoots i)) =
      (R.kind i).residueDegree
  halfRootMultiplicity : ∀ i f α, R.kind i = .multipliable f → 2 • α = positiveRoots i →
    Module.finrank k (weightSpace (splitToTorus ≫ M.torusToBorel) α) = 2 * f
  halfRoot_exists : ∀ i f, R.kind i = .multipliable f → ∃ α, 2 • α = positiveRoots i
  oppositeBorel : FieldGroup k
  torusToOpposite : M.torus.toGrp ⟶ oppositeBorel
  oppositeMap : oppositeBorel ⟶ M.group
  torus_eq : torusToOpposite ≫ oppositeMap = M.torusToBorel ≫ M.borelMap
  isOppositePair : IsGeometricBorelSubgroup oppositeMap ∧
    IsMaximalTorus (T := M.torus) (torusToOpposite ≫ oppositeMap)
  [opposite_affine : IsAffineHom oppositeBorel.X.hom]
  oppositeRoots : ∀ α, α ∈ relativeRoots (splitToTorus ≫ torusToOpposite) ↔
    -α ∈ relativeRoots (splitToTorus ≫ M.torusToBorel)
  oppositeRadical : FieldGroup k
  oppositeRadicalMap : oppositeRadical ⟶ oppositeBorel
  isOppositeRadical : LeviSubgroup.IsGeometricUnipotentRadical oppositeRadicalMap
  opposite_eq : ((rationalPoints.map (oppositeRadicalMap ≫ oppositeMap)).range.map
    M.points.toMonoidHom) = B.opposite

end RootModel

section SelfIntertwining

variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- The real radial deformation of an unramified character by a lattice functional. -/
def TorusCoordinates.radialTwist (T : TorusCoordinates B) (χ : B.UnramifiedCharacter)
    (ν : T.Lattice →+ ℝ) (s : ℝ) : B.UnramifiedCharacter where
  toMonoidHom := χ.toMonoidHom *
    { toFun := fun t => Units.mk0 ((Real.exp (-s * ν (T.valuation t).toAdd) : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      map_one' := Units.ext (by simp)
      map_mul' := fun a b => Units.ext (by
        simp [map_mul, map_add, mul_add, Real.exp_add]) }
  trivial_on_level := by
    intro t ht
    have hv : T.valuation t = 1 := by
      rw [← T.ker_valuation] at ht
      exact ht
    change χ.toMonoidHom t * _ = 1
    rw [show χ.toMonoidHom t = 1 from χ.trivial_on_level ht, one_mul]
    apply Units.ext
    simp [hv]

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The equivariant endomorphism space of the induced representation. -/
abbrev Endomorphism (χ : B.UnramifiedCharacter) :=
  (B.principalSeries χ).representation.IntertwiningMap (B.principalSeries χ).representation

/-- Spherical normalization of a self-intertwiner, expressed in the common
compact picture. Evaluate it as the limit of Casselman's integral divided by
its spherical scalar along a real deformation in the convergence cone. -/
def IsNormalizedSelfIntertwiner (χ : B.UnramifiedCharacter) (w : B.W)
    (A : Endomorphism χ) : Prop :=
  ∃ (n : B.WeylRepresentative) (ν : T.Lattice →+ ℝ),
    n.classOf = w ∧ (∀ i, 0 < ν (R.coroot i)) ∧
    let U := B.intertwiningRadical n
    letI : MeasurableSpace U := _root_.borel U
    letI : BorelSpace U := ⟨rfl⟩
    haveI : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
    let du := BorelData.compactOpenHaar
      (BorelData.restrictLevel B.level U (B.isClosed_intertwiningRadical n))
    let χs := T.radialTwist χ ν
    ∀ f : B.principalSeries χ,
      ∃ fs : ∀ s : ℝ, B.principalSeries (χs s),
        (∀ (s : ℝ) (k : B.level.subgroup), B.eval (χs s) (fs s) k = B.eval χ f k) ∧
        (∀ (s : ℝ), 0 < s → R.InConvergenceCone (χs s) w ∧
          R.c (χs s) w ≠ 0 ∧ ∀ k : B.level.subgroup,
            Integrable (fun x : U => B.eval (χs s) (fs s) ((n.element : G)⁻¹ * x * k)) du) ∧
        ∀ k : B.level.subgroup, Tendsto (fun s : ℝ =>
            (R.c (χs s) w)⁻¹ *
              ∫ x : U, B.eval (χs s) (fs s) ((n.element : G)⁻¹ * x * k) ∂du)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.eval χ (A f) k))

/-- The scalar test after removing the common factor in the reduced case. -/
def RankOneScalar (χ : B.UnramifiedCharacter) (i : Fin R.count) : Prop :=
  match R.kind i with
  | .reduced _ => R.z χ i = 1
  | .multipliable _ => R.z χ i = 1 ∨ R.z χ i = -1

/-- The actual Weyl reflections at which the rank-one scalar test holds. -/
def scalarReflections (χ : B.UnramifiedCharacter) : Set B.W :=
  {w | ∃ i, R.reflection i = w ∧ RankOneScalar R χ i}

/-- The normalized operators span the full commuting algebra, satisfy the
projective multiplication law, and have the indicated scalar reflections. -/
def SelfIntertwiningStatement (χ : B.UnramifiedCharacter) : Prop :=
  ∃ A : B.W → Endomorphism χ,
    (∀ w ∈ χ.stabilizer, IsNormalizedSelfIntertwiner R χ w (A w) ∧
      ∀ f, B.IsStandardSphericalVector χ f → A w f = f) ∧
    Submodule.span ℂ (A '' χ.stabilizer) = ⊤ ∧
    (∀ w ∈ χ.stabilizer, ∀ v ∈ χ.stabilizer, ∃ z : ℂˣ,
      A (w * v) = (z : ℂ) • (A w).comp (A v)) ∧
    scalarReflections R χ ⊆ χ.stabilizer ∧
    ∀ i, R.reflection i ∈ χ.stabilizer →
      ((∃ z : ℂ, A (R.reflection i) = z • Representation.IntertwiningMap.id _) ↔
        RankOneScalar R χ i)

/-- S6(ii). The rank-one test holds for every unramified connected reductive
model. In the adjoint case the scalar reflections generate the stabilizer. -/
def UnramifiedUnitaryScalarIntertwining (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary →
    SelfIntertwiningStatement R χ ∧
    (IsAdjoint M.group → χ.stabilizer = (Subgroup.closure (scalarReflections R χ) : Set B.W))

end SelfIntertwining

section Irreducibility

variable {B : BorelData G} [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- All unitary unramified inductions from the specified Borel are irreducible. -/
def BorelData.UnitaryPrincipalSeriesIrreducible (B : BorelData G) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → (B.principalSeries χ).IsIrreducible

variable (M : RationalBorelModel k B)

/-- A Levi inside a parabolic containing the chosen Borel, with the same torus
and the level induced from the ambient field group. -/
structure IsStandardLeviModel {L : Type u} [Group L] [TopologicalSpace L]
    {BL : BorelData L} (ML : RationalBorelModel k BL) : Prop where
  parabolic : ∃ (P : FieldGroup k) (p : P ⟶ M.group) (l : ML.group ⟶ P)
    (t : M.torus ≅ ML.torus) (b : M.borel ⟶ P),
    IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧
    b ≫ p = M.borelMap ∧
    CommGroupScheme.groupHom t.hom ≫ ML.torusToBorel ≫ ML.borelMap ≫ l ≫ p =
      M.torusToBorel ≫ M.borelMap ∧
    let j := M.points.toMonoidHom.comp ((rationalPoints.map (l ≫ p)).comp
      ML.points.symm.toMonoidHom)
    BL.borel.P = B.borel.P.comap j ∧
    BL.level.subgroup = B.level.subgroup.comap j

/-- The induced-centre irreducibility conclusion for a group and its standard Levis. -/
def IrreducibleWithStandardLevis : Prop :=
  B.UnitaryPrincipalSeriesIrreducible ∧
  ∀ (L : Type u) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    (BL : BorelData L) (ML : RationalBorelModel k BL), IsStandardLeviModel M ML →
      ML.HasInducedCenter ∧ BL.UnitaryPrincipalSeriesIrreducible

/-- S6(iii). Irreducibility for an unramified group with induced centre, its
standard Levis, and the corresponding groups after finite unramified base change. -/
def InducedCenterUnitaryPrincipalSeriesIrreducible : Prop :=
  M.HasInducedCenter → IrreducibleWithStandardLevis M ∧
    ∀ (E : IntermediateField k (SeparableClosure k)), FiniteDimensional k E →
      ArithmeticUnramified k E →
      ∀ [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
        (GE : Type u) [Group GE] [TopologicalSpace GE] [IsTopologicalGroup GE]
        [LocallyCompactSpace GE] (BE : BorelData GE) (ME : RationalBorelModel E BE),
        (∃ e : (GroupScheme.baseChange (algebraBaseMap k E)).obj M.group ≅ ME.group,
          ∃ b : (GroupScheme.baseChange (algebraBaseMap k E)).obj M.borel ≅ ME.borel,
            (GroupScheme.baseChange (algebraBaseMap k E)).map M.borelMap ≫ e.hom =
              b.hom ≫ ME.borelMap) →
        ME.HasInducedCenter ∧ IrreducibleWithStandardLevis ME

end Irreducibility

end PrincipalSeries

/-- S6. The actual unitary unramified principal series of the similitude group,
its unramified scalar extension and every one of their standard Levis are irreducible. -/
def UnramifiedSimilitudeUnitaryPrincipalSeriesIrreducible
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n) : Prop :=
  D.base.principalSeriesBorel.UnitaryPrincipalSeriesIrreducible ∧
  D.upper.principalSeriesBorel.UnitaryPrincipalSeriesIrreducible ∧
  (∀ P, (D.base.standardLeviPrincipalSeriesBorel P).UnitaryPrincipalSeriesIrreducible) ∧
  (∀ P, (D.upper.standardLeviPrincipalSeriesBorel P).UnitaryPrincipalSeriesIrreducible)

end Langlands.BaseChange.Unitary
