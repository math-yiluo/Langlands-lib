import Langlands.Covering.BrylinskiDeligne.LocalTorusCover
import Langlands.Covering.BrylinskiDeligne.TorusCoverMaximalAbelian
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open scoped CategoryTheory.MonObj

universe u v

namespace Langlands.GroupScheme.TorusSymbol

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "Points" => rationalPoints T.toGrp
local notation "Y" => cocharacterLattice T

/-- The subgroup of `e`-th powers in the rational points of `T`. -/
def powerSubgroup (T : CommGroupScheme (Spec (CommRingCat.of F))) (e : ℕ) :
    Subgroup (rationalPoints T.toGrp) :=
  (powMonoidHom e).range

theorem mem_powerSubgroup {e : ℕ} {t : Points} : t ∈ powerSubgroup T e ↔ ∃ s, s ^ e = t :=
  MonoidHom.mem_range

/-- Coordinates on a split torus: a basis `b` of the cocharacter lattice and rational
characters `χ i` with `χ i (y(a)) = a ^ (b.repr y i)`. -/
private theorem exists_dualCoordinates (hT : IsSplitTorus T.toGrp) :
    ∃ (I : Type u) (_ : Fintype I) (b : Module.Basis I ℤ Y)
      (χ : I → rationalCharacters T.toGrp),
      ∀ i y (a : Fˣ), rationalCharacterEval (χ i) (cocharacterPoint y a) = a ^ b.repr y i := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT.exists_cocharacterCoordinates
  let := Fintype.ofFinite I
  let b : Module.Basis I ℤ Y := (Pi.basisFun ℤ I).map e.symm
  have := hT.isPerfPair_latticePairing
  let φ := LinearEquiv.ofBijective (latticePairing T)
    (LinearMap.IsPerfPair.bijective_left (latticePairing T))
  refine ⟨I, inferInstance, b,
    fun i => (rationalCharacters.equivCharacterLattice T).symm (φ.symm (b.coord i)), ?_⟩
  intro i y a
  have h := CocharacterUniformizer.rationalCharacterEval_cocharacterPoints F T
    (φ.symm (b.coord i)) y a
  have hp : latticePairing T (φ.symm (b.coord i)) y = b.repr y i := by
    have := LinearEquiv.apply_symm_apply φ (b.coord i)
    exact congrArg (fun f : Y →ₗ[ℤ] ℤ => f y) this
  rw [hp] at h
  exact h

/-- A point of a split torus is the product of the cocharacter values at its coordinates. -/
private theorem prod_cocharacterPoint_eval (hT : IsSplitTorus T.toGrp) {I : Type u} [Fintype I]
    (b : Module.Basis I ℤ Y) (χ : I → rationalCharacters T.toGrp)
    (hχ : ∀ i y (a : Fˣ), rationalCharacterEval (χ i) (cocharacterPoint y a) = a ^ b.repr y i)
    (t : Points) :
    ∏ i, cocharacterPoint (b i) (rationalCharacterEval (χ i) t) = t := by
  let Φ : Points →* Points := ∏ i, (cocharacterPoint (b i)).comp (rationalCharacterEval (χ i))
  have hΦ : Φ = MonoidHom.id Points := by
    apply MonoidHom.eq_of_eqOn_dense (closure_cocharacterPoint_eq_top hT)
    rintro _ ⟨y, a, rfl⟩
    simp only [Φ, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.id_apply, hχ]
    calc ∏ i, cocharacterPoint (b i) (a ^ b.repr y i)
        = ∏ i, cocharacterPointHom a (Multiplicative.ofAdd (b.repr y i • b i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_zpow]
          exact (cocharacterPoint_zsmul _ _ _).symm
      _ = cocharacterPointHom a (∏ i, Multiplicative.ofAdd (b.repr y i • b i)) :=
          (map_prod _ _ _).symm
      _ = cocharacterPoint y a := by
          rw [← ofAdd_sum, b.sum_repr]
          rfl
  have ht := DFunLike.congr_fun hΦ t
  simpa only [Φ, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.id_apply] using ht

/-- The scheme underlying a split torus over a field is affine. -/
theorem isAffine_left (hT : IsSplitTorus T.toGrp) : IsAffine T.toGrp.X.left := by
  have := hT.isAffineHom
  exact isAffine_of_isAffineHom T.toGrp.X.hom

section Symbol

variable {A : Type v} [CommGroup A] (hT : IsSplitTorus T.toGrp)
  (D : cocharacterLattice T →ₗ[ℤ] cocharacterLattice T →ₗ[ℤ] ℤ) (h : Fˣ →* Fˣ →* A) {e : ℕ}

theorem symbol_pow_left (x z : Points) (k : ℕ) :
    symbol hT D h (x ^ k) z = symbol hT D h x z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, symbol_mul_left, ih, pow_succ]

theorem symbol_pow_right (x z : Points) (k : ℕ) :
    symbol hT D h x (z ^ k) = symbol hT D h x z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, symbol_mul_right, ih, pow_succ]

/-- If the coefficient group has exponent dividing `e`, the tensor symbol is trivial as soon as
its first argument is an `e`-th power. -/
theorem symbol_eq_one_of_mem_powerSubgroup_left (hA : ∀ a : A, a ^ e = 1) {u : Points}
    (hu : u ∈ powerSubgroup T e) (z : Points) : symbol hT D h u z = 1 := by
  obtain ⟨s, rfl⟩ := mem_powerSubgroup.mp hu
  rw [symbol_pow_left, hA]

/-- If the coefficient group has exponent dividing `e`, the tensor symbol is trivial as soon as
its second argument is an `e`-th power. -/
theorem symbol_eq_one_of_mem_powerSubgroup_right (hA : ∀ a : A, a ^ e = 1) (x : Points)
    {u : Points} (hu : u ∈ powerSubgroup T e) : symbol hT D h x u = 1 := by
  obtain ⟨s, rfl⟩ := mem_powerSubgroup.mp hu
  rw [symbol_pow_right, hA]

/-- The tensor symbol is constant on the products of cosets of the `e`-th powers. -/
theorem symbol_mul_mem_powerSubgroup (hA : ∀ a : A, a ^ e = 1) (x z : Points) {u w : Points}
    (hu : u ∈ powerSubgroup T e) (hw : w ∈ powerSubgroup T e) :
    symbol hT D h (x * u) (z * w) = symbol hT D h x z := by
  rw [symbol_mul_left, symbol_mul_right, symbol_mul_right,
    symbol_eq_one_of_mem_powerSubgroup_right hT D h hA x hw,
    symbol_eq_one_of_mem_powerSubgroup_left hT D h hA hu z,
    symbol_eq_one_of_mem_powerSubgroup_left hT D h hA hu w]
  simp only [mul_one]

variable [TopologicalSpace (rationalPoints T.toGrp)]

/-- If the `e`-th powers form an open subgroup of `T(F)` and the coefficient group has exponent
dividing `e`, the tensor symbol is locally constant on `T(F) × T(F)`. -/
theorem isLocallyConstant_symbol [ContinuousMul Points] (hA : ∀ a : A, a ^ e = 1)
    (hU : IsOpen (powerSubgroup T e : Set Points)) :
    IsLocallyConstant (fun p : Points × Points => symbol hT D h p.1 p.2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x, z⟩
  have hnhds : ∀ x : Points, {x' : Points | x⁻¹ * x' ∈ powerSubgroup T e} ∈ 𝓝 x := fun x =>
    (hU.preimage (continuous_const_mul x⁻¹)).mem_nhds
      (show x⁻¹ * x ∈ powerSubgroup T e by rw [inv_mul_cancel]; exact one_mem _)
  filter_upwards [prod_mem_nhds (hnhds x) (hnhds z)] with p hp
  obtain ⟨hx, hz⟩ := hp
  rw [show p.1 = x * (x⁻¹ * p.1) by group, show p.2 = z * (z⁻¹ * p.2) by group]
  exact symbol_mul_mem_powerSubgroup hT D h hA x z hx hz

attribute [local instance] coefficientAction

/-- The trivial action `coefficientAction` is continuous for any topologies. -/
theorem continuousSMul_coefficientAction (G B : Type*) [Monoid G] [Monoid B] [TopologicalSpace G]
    [TopologicalSpace B] : ContinuousSMul G B :=
  ⟨continuous_snd⟩

/-- The tensor-symbol cocycle is continuous under the hypotheses of `isLocallyConstant_symbol`. -/
theorem continuous_normalizedCocycle [ContinuousMul Points] [TopologicalSpace A]
    (hA : ∀ a : A, a ^ e = 1) (hU : IsOpen (powerSubgroup T e : Set Points)) :
    Continuous (normalizedCocycle hT D h) :=
  (isLocallyConstant_symbol hT D h hA hU).continuous

/-- With the product topology `NormalizedTwoCocycle.Extension.instTopologicalSpace`, the
tensor-symbol extension is a topological group under the hypotheses of
`isLocallyConstant_symbol`. -/
theorem isTopologicalGroup_extension [IsTopologicalGroup Points] [TopologicalSpace A]
    [IsTopologicalGroup A] (hA : ∀ a : A, a ^ e = 1)
    (hU : IsOpen (powerSubgroup T e : Set Points)) :
    IsTopologicalGroup (Extension hT D h) := by
  have := continuousSMul_coefficientAction Points A
  exact NormalizedTwoCocycle.Extension.topologicalGroup _
    (continuous_normalizedCocycle hT D h hA hU)

end Symbol

section LocalField

open Langlands.AlgebraicGeometry.PointTopology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine T.toGrp.X.left]

/-- Over a nonarchimedean local field in which `e` is invertible, the `e`-th powers form an open
subgroup of the rational points of a split torus, for the topology `rationalPointTopology`. -/
theorem isOpen_powerSubgroup (hT : IsSplitTorus T.toGrp) {e : ℕ} (he : (e : F) ≠ 0) :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsOpen (powerSubgroup T e : Set Points) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup Points := rationalPoint_isTopologicalGroup F T.toGrp
  obtain ⟨I, _, b, χ, hχ⟩ := exists_dualCoordinates hT
  let W : Set Points :=
    ⋂ i, rationalCharacterEval (χ i) ⁻¹' ((powMonoidHom e : Fˣ →* Fˣ).range : Set Fˣ)
  have hsub : W ⊆ (powerSubgroup T e : Set Points) := by
    intro t ht
    simp only [W, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_range] at ht
    choose c hc using ht
    refine mem_powerSubgroup.mpr ⟨∏ i, cocharacterPoint (b i) (c i), ?_⟩
    rw [← Finset.prod_pow, ← prod_cocharacterPoint_eval hT b χ hχ t]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hc i, powMonoidHom_apply, map_pow]
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    (GaloisCohomology.Local.isOpen_range_powMonoidHom he).preimage
      (continuous_rationalCharacterEval T.toGrp (χ i))
  have h1 : (1 : Points) ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_preimage, map_one, SetLike.mem_coe]
    exact fun _ => one_mem _
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hW.mem_nhds h1) hsub)

end LocalField

end Langlands.GroupScheme.TorusSymbol

namespace Langlands.Covering.BrylinskiDeligne.LocalTorusCover

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupTheory
open Langlands.AlgebraicGeometry.PointTopology KTheory Langlands.ClassFieldTheory.Local

attribute [local instance] TorusSymbol.coefficientAction

/-- A map that is homeomorphic to the projection of a product with a discrete fibre is a
covering map. -/
private theorem isCoveringMap_of_isHomeomorphicTrivialFiberBundle {E X I : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace I] [DiscreteTopology I]
    {f : E → X} (h : IsHomeomorphicTrivialFiberBundle I f) : IsCoveringMap f := by
  obtain ⟨e, he⟩ := h
  intro x
  let H : f ⁻¹' Set.univ ≃ₜ ↥(Set.univ : Set X) × I :=
    (Homeomorph.setCongr Set.preimage_univ).trans ((Homeomorph.Set.univ E).trans
      (e.trans ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl I))))
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ, H, fun z => ?_⟩
  exact he z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)
  {Q : QuadraticForm ℤ (cocharacterLattice T)} (D : Bisector Q)

local notation "Points" => rationalPoints T.toGrp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hζ in
/-- A primitive `n`-th root of unity in `F` forces `n` to be invertible in `F`. -/
private theorem natCast_ne_zero : (n : F) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := hζ
  exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ).neZero'.out

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
/-- The group of `n`-th roots of unity has exponent dividing `n`. -/
private theorem rootsOfUnity_pow_eq_one (a : rootsOfUnity n F) : a ^ n = 1 :=
  Subtype.ext <| by
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact (mem_rootsOfUnity n (a : Fˣ)).mp a.2

/-- The group of `n`-th roots of unity, with the subspace topology of `Fˣ`, is discrete. -/
theorem discreteTopology_rootsOfUnity : DiscreteTopology (rootsOfUnity n F) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  infer_instance

/-- Over the open subgroup of `n`-th powers the distinguished section is a homomorphism: the
cover splits over `T(F)ⁿ`. -/
def powerSplitting : TorusSymbol.powerSubgroup T n →* Cover hζ hT D where
  toFun x := sectionMap hζ hT D x
  map_one' := sectionMap_one hζ hT D
  map_mul' x y := by
    rw [sectionMap_apply, sectionMap_apply, sectionMap_apply, Subgroup.coe_mul,
      TorusSymbol.sectionMap_mul, TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_left hT D.form
        (hilbertPairing hζ) rootsOfUnity_pow_eq_one x.2, map_one, one_mul]

@[simp] theorem powerSplitting_apply (x : TorusSymbol.powerSubgroup T n) :
    powerSplitting hζ hT D x = sectionMap hζ hT D x :=
  rfl

/-- The splitting lies over the inclusion of the `n`-th powers. -/
@[simp] theorem rightHom_powerSplitting (x : TorusSymbol.powerSubgroup T n) :
    (groupExtension hζ hT D).rightHom (powerSplitting hζ hT D x) = x :=
  rfl

variable [IsAffine T.toGrp.X.left]

include hζ hT in
/-- The `n`-th powers form an open subgroup of `T(F)`. -/
theorem isOpen_powerSubgroup :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsOpen (TorusSymbol.powerSubgroup T n : Set Points) :=
  TorusSymbol.isOpen_powerSubgroup hT (natCast_ne_zero hζ)

/-- The cocycle `(x, z) ↦ symbol(x, z)` of the cover is continuous on `T(F) × T(F)`; it is even
locally constant (`TorusSymbol.isLocallyConstant_symbol`). -/
theorem continuous_cocycle :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    Continuous (TorusSymbol.normalizedCocycle hT D.form (hilbertPairing hζ)) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup Points := rationalPoint_isTopologicalGroup F T.toGrp
  exact TorusSymbol.continuous_normalizedCocycle hT D.form _ rootsOfUnity_pow_eq_one
    (isOpen_powerSubgroup hζ hT)

/-- With the product topology of `μₙ(F) × T(F)`, the cover is a topological group. -/
theorem isTopologicalGroup :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsTopologicalGroup (Cover hζ hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup Points := rationalPoint_isTopologicalGroup F T.toGrp
  exact TorusSymbol.isTopologicalGroup_extension hT D.form _ rootsOfUnity_pow_eq_one
    (isOpen_powerSubgroup hζ hT)

/-- The inclusion of `μₙ(F)` is continuous. -/
theorem continuous_inl :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    Continuous (groupExtension hζ hT D).inl := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact NormalizedTwoCocycle.Extension.continuous_inl _

/-- The projection to `T(F)` is continuous. -/
theorem continuous_rightHom :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    Continuous (groupExtension hζ hT D).rightHom := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact NormalizedTwoCocycle.Extension.continuous_projection _

/-- The distinguished section `x ↦ (1, x)` is continuous. -/
theorem continuous_sectionMap :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    Continuous (sectionMap hζ hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact NormalizedTwoCocycle.Extension.continuous_sectionMap _

/-- The projection is homeomorphic to the first projection `T(F) × μₙ(F) → T(F)`. -/
theorem isHomeomorphicTrivialFiberBundle :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsHomeomorphicTrivialFiberBundle (rootsOfUnity n F) (groupExtension hζ hT D).rightHom := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact ⟨(NormalizedTwoCocycle.Extension.homeomorphProd _).trans (Homeomorph.prodComm _ _),
    fun _ => rfl⟩

/-- The projection `Cover → T(F)` is a covering map with fibre `μₙ(F)`. -/
theorem isCoveringMap_rightHom :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsCoveringMap (groupExtension hζ hT D).rightHom := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have := discreteTopology_rootsOfUnity (F := F) (n := n)
  exact isCoveringMap_of_isHomeomorphicTrivialFiberBundle (isHomeomorphicTrivialFiberBundle hζ hT D)

/-- The projection `Cover → T(F)` is a local homeomorphism. -/
theorem isLocalHomeomorph_rightHom :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsLocalHomeomorph (groupExtension hζ hT D).rightHom := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact (isCoveringMap_rightHom hζ hT D).isLocalHomeomorph

/-- The cover is Hausdorff. -/
theorem t2Space :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    T2Space (Cover hζ hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T2Space Points := rationalPoint_t2Space F T.toGrp
  exact (NormalizedTwoCocycle.Extension.homeomorphProd _).isEmbedding.t2Space

/-- The cover is locally compact. -/
theorem locallyCompactSpace :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    LocallyCompactSpace (Cover hζ hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : LocallyCompactSpace Points := rationalPoint_locallyCompactSpace F T.toGrp
  have := discreteTopology_rootsOfUnity (F := F) (n := n)
  exact (NormalizedTwoCocycle.Extension.homeomorphProd _).isClosedEmbedding.locallyCompactSpace

/-- The cover is totally disconnected. -/
theorem totallyDisconnectedSpace :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    TotallyDisconnectedSpace (Cover hζ hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : TotallyDisconnectedSpace Points :=
    rationalPoint_totallyDisconnectedSpace_of_localField F T.toGrp.X
  have := discreteTopology_rootsOfUnity (F := F) (n := n)
  exact (NormalizedTwoCocycle.Extension.homeomorphProd _).symm.totallyDisconnectedSpace

/-- The splitting over the `n`-th powers is continuous. -/
theorem continuous_powerSplitting :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    Continuous (powerSplitting hζ hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact (continuous_sectionMap hζ hT D).comp continuous_subtype_val

end Langlands.Covering.BrylinskiDeligne.LocalTorusCover
