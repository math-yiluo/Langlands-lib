import Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeDescent

/-! # The finite-level equivariant section system of the Betti lattice

The equivariant sections on the fine preimages of an open form an inverse system over the
coefficient levels (`cmHarrisBettiCoefficientSectionSystem`), natural in the open. The
reductions of integral Betti-frame sections form a cone over it
(`cmHarrisBettiLatticeReduceDiagram`). -/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "R" => HarrisCoefficientIntegers K p
local notation "B" => K ⊗[ℚ] FiniteCompletion ℚ p
local notation "Points" => (C.Domain × Gf)
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
local notation "eU" => CompactOpenLevel.inverseOppositeEquiv U.obj
local notation "Λ" => harrisLattice ρ p Kf

variable (m : ℕ) (hm : m ≠ 0)

local notation "V(" j ")" => cmHarrisCoefficientLevel D ρ p U m hm j
local notation "proj(" j ")" => (cmHarrisCoefficientLevelProjection D ρ p U m hm).app (op j)
local notation "q(" j ")" => cmHarrisComplexProjection D C (V(j))
local notation "X" => cmHarrisComplexPointTower D C
local notation "system" => cmHarrisCoefficientDiagram D ρ p U m hm
local notation "coeff" => (system).obj
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "Fine(" O "," j ")" => cmHarrisBettiFineToCoarse D C ρ p U m hm j ⁻¹' (O : Set Sh)
local notation "Up(" O ")" => cmHarrisComplexProjection D C U ⁻¹' (O : Set Sh)
local notation "Q(" O "," j ")" => cmHarrisBettiCoefficientProjection D C ρ p U m hm O j
local notation "deck(" O "," j "," a ")" => cmHarrisBettiCoefficientDeck D C ρ p U m hm O j a
local notation "Sec(" O "," j ")" => cmHarrisBettiCoefficientSections D C ρ p U m hm O j
local notation "M(" j ")" => (coeff).obj (op j)
local notation "act(" j "," a ")" => ((system).ρ (op j) (QuotientGroup.mk a)).asHom

/-- Coefficient reductions intertwine the residual actions of the same coarse element. -/
private theorem cmHarrisBettiCoefficientAction_transition {i j : ℕᵒᵖ} (f : i ⟶ j)
    (a : U.obj.subgroup) (x : (coeff).obj i) :
    (coeff).map f (act(i.unop,a) x) = act(j.unop,a) ((coeff).map f x) :=
  ConcreteCategory.congr_hom ((system).comm f (QuotientGroup.mk a)) x

/-- The right transporter alone accounts for the change in the relative frame. -/
theorem cmHarrisBettiCoefficientProjection_equivariant (O : Opens Sh) (j : ℕ)
    (x y : Up(O)) (γ : D.rationalInvolution.similitudes) (a : U.obj.subgroup)
    (h₁ : y.1.1 = γ • x.1.1)
    (h₂ : y.1.2 = D.rationalInvolution.finiteAdelicDiagonal γ * x.1.2 * MulOpposite.unop a.1) :
    deck(O,j,a) (Q(O,j) x) = Q(O,j) y := by
  apply Subtype.ext
  change (X).map (smallCMNormalInverseArrow D U (V(j))
    (cmHarrisCoefficientLevel_le D ρ p U m hm j) a) (q(j) x.1) = q(j) y.1
  rw [cmHarrisComplexPointTower_inverseArrow_projection]
  apply (LevelSpace.mk_eq_mk (ι := D.rationalInvolution.finiteAdelicDiagonal)
    (CompactOpenLevel.inverseOpposite (V(j)).obj).subgroup _ _).mpr
  refine ⟨γ, 1, Subgroup.one_mem _, h₁, ?_⟩
  simpa only [mul_one, mul_assoc] using h₂

private theorem cmHarrisBettiCoefficientReduce_factors (O : Opens Sh) {i j : ℕᵒᵖ} (f : i ⟶ j)
    (t : Sec(O,i.unop)) :
    Function.FactorsThrough (fun x => (coeff).map f (t.1 (Q(O,i.unop) x))) (Q(O,j.unop)) := by
  intro x y he
  have hxy : q(j.unop) x.1 = q(j.unop) y.1 := congrArg Subtype.val he
  obtain ⟨γ, k, hk, h₁, h₂⟩ := (LevelSpace.mk_eq_mk
    (ι := D.rationalInvolution.finiteAdelicDiagonal)
    (CompactOpenLevel.inverseOpposite (V(j.unop)).obj).subgroup x.1 y.1).mp hxy
  have hkLevel := (CompactOpenLevel.mem_inverseOpposite (V(j.unop)).obj k).mp hk
  let a : U.obj.subgroup :=
    (⟨MulOpposite.op k⁻¹, cmHarrisCoefficientLevel_le D ρ p U m hm j.unop hkLevel⟩ : U.obj.subgroup)⁻¹
  have hka : MulOpposite.unop a.1 = k := by simp [a]
  have ha : a ∈ (V(j.unop)).obj.subgroup.subgroupOf U.obj.subgroup :=
    (V(j.unop)).obj.subgroup.inv_mem hkLevel
  have hd := cmHarrisBettiCoefficientProjection_equivariant D C ρ p U m hm O i.unop x y γ a h₁
    (by simpa only [hka] using h₂)
  change (coeff).map f (t.1 (Q(O,i.unop) x)) = (coeff).map f (t.1 (Q(O,i.unop) y))
  rw [← hd, t.property.2 a, cmHarrisBettiCoefficientAction_transition D ρ p U m hm]
  change _ = ((system).ρ j (QuotientGroup.mk a)).asHom _
  rw [(QuotientGroup.eq_one_iff a).2 ha, map_one]
  rfl

private def cmHarrisBettiCoefficientReduceFun (O : Opens Sh) {i j : ℕᵒᵖ} (f : i ⟶ j)
    (t : Sec(O,i.unop)) : LocallyConstant Fine(O,j.unop) (M(j.unop)) :=
  LocallyConstantQuotient.descend (Q(O,j.unop))
    (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O j.unop)
    ⟨fun x => (coeff).map f (t.1 (Q(O,i.unop) x)),
      (t.property.1.comp_continuous
        (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O i.unop).continuous).comp
          ((coeff).map f)⟩
    (cmHarrisBettiCoefficientReduce_factors D C ρ p U m hm O f t)

private theorem cmHarrisBettiCoefficientReduceFun_apply (O : Opens Sh) {i j : ℕᵒᵖ}
    (f : i ⟶ j) (t : Sec(O,i.unop)) (x : Up(O)) :
    cmHarrisBettiCoefficientReduceFun D C ρ p U m hm O f t (Q(O,j.unop) x) =
      (coeff).map f (t.1 (Q(O,i.unop) x)) := LocallyConstantQuotient.descend_apply _ _ _ _ x

private def cmHarrisBettiCoefficientReduceSec (O : Opens Sh) {i j : ℕᵒᵖ} (f : i ⟶ j)
    (t : Sec(O,i.unop)) : Sec(O,j.unop) := by
    let s := cmHarrisBettiCoefficientReduceFun D C ρ p U m hm O f t
    refine ⟨s, s.isLocallyConstant, ?_⟩
    intro a y
    obtain ⟨x, rfl⟩ :=
      (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O j.unop).surjective y
    have hk : MulOpposite.unop a.1 ∈ (Kf).subgroup := by
      rw [CompactOpenLevel.mem_inverseOpposite]
      simp
    let y : Up(O) := ⟨(x.1.1, x.1.2 * MulOpposite.unop a.1), by
      have he : cmHarrisComplexProjection D C U x.1 =
          cmHarrisComplexProjection D C U (x.1.1, x.1.2 * MulOpposite.unop a.1) := by
        apply (LevelSpace.mk_eq_mk (ι := D.rationalInvolution.finiteAdelicDiagonal)
          (Kf).subgroup x.1 _).2
        exact ⟨1, _, hk, by simp, by simp⟩
      change cmHarrisComplexProjection D C U (x.1.1, x.1.2 * MulOpposite.unop a.1) ∈ (O : Set Sh)
      rw [← he]
      exact x.2⟩
    have he (r : ℕ) : deck(O,r,a) (Q(O,r) x) = Q(O,r) y :=
      cmHarrisBettiCoefficientProjection_equivariant D C ρ p U m hm O r x y 1 a
        (by change x.1.1 = _; simp) (by change x.1.2 * _ = _; simp)
    change s (deck(O,j.unop,a) (Q(O,j.unop) x)) = act(j.unop,a) (s (Q(O,j.unop) x))
    dsimp only [s]
    rw [he j.unop, cmHarrisBettiCoefficientReduceFun_apply, cmHarrisBettiCoefficientReduceFun_apply,
      ← he i.unop, t.property.2 a, cmHarrisBettiCoefficientAction_transition D ρ p U m hm]

private theorem cmHarrisBettiCoefficientReduceSec_apply (O : Opens Sh) {i j : ℕᵒᵖ}
    (f : i ⟶ j) (t : Sec(O,i.unop)) (x : Up(O)) :
    (cmHarrisBettiCoefficientReduceSec D C ρ p U m hm O f t).1 (Q(O,j.unop) x) =
      (coeff).map f (t.1 (Q(O,i.unop) x)) :=
  cmHarrisBettiCoefficientReduceFun_apply D C ρ p U m hm O f t x

/-- The coefficient transition is reduction followed by descent to the coarser fine cover. -/
def cmHarrisBettiCoefficientReduce (O : Opens Sh) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    Sec(O,i.unop) →ₗ[R] Sec(O,j.unop) where
  toFun := cmHarrisBettiCoefficientReduceSec D C ρ p U m hm O f
  map_add' t t' := cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O j.unop fun x => by
    rw [Submodule.coe_add, Pi.add_apply, cmHarrisBettiCoefficientReduceSec_apply,
      cmHarrisBettiCoefficientReduceSec_apply, cmHarrisBettiCoefficientReduceSec_apply,
      Submodule.coe_add, Pi.add_apply, map_add]
  map_smul' r t := cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O j.unop fun x =>
    (cmHarrisBettiCoefficientReduceSec_apply D C ρ p U m hm O f (r • t) x).trans <|
      (map_smul ((coeff).map f).hom r (t.1 (Q(O,i.unop) x))).trans <|
        congrArg (r • ·) (cmHarrisBettiCoefficientReduceSec_apply D C ρ p U m hm O f t x).symm

@[simp] theorem cmHarrisBettiCoefficientReduce_apply (O : Opens Sh) {i j : ℕᵒᵖ} (f : i ⟶ j)
    (t : Sec(O,i.unop)) (x : Up(O)) :
    (cmHarrisBettiCoefficientReduce D C ρ p U m hm O f t).1 (Q(O,j.unop) x) =
      (coeff).map f (t.1 (Q(O,i.unop) x)) :=
  cmHarrisBettiCoefficientReduceSec_apply D C ρ p U m hm O f t x

/-- The inverse system of equivariant sections on the actual fine preimages of an open. -/
def cmHarrisBettiCoefficientSectionSystem (O : Opens Sh) : ℕᵒᵖ ⥤ ModuleCat.{0} R where
  obj j := ModuleCat.of R Sec(O,j.unop)
  map f := ModuleCat.ofHom (cmHarrisBettiCoefficientReduce D C ρ p U m hm O f)
  map_id j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    refine cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O j.unop fun x => ?_
    change (cmHarrisBettiCoefficientReduce D C ρ p U m hm O (𝟙 j) t).1 (Q(O,j.unop) x) =
      t.1 (Q(O,j.unop) x)
    rw [cmHarrisBettiCoefficientReduce_apply, CategoryTheory.Functor.map_id]
    rfl
  map_comp {i j k} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    refine cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O k.unop fun x => ?_
    change (cmHarrisBettiCoefficientReduce D C ρ p U m hm O (f ≫ g) t).1 (Q(O,k.unop) x) =
      (cmHarrisBettiCoefficientReduce D C ρ p U m hm O g
        (cmHarrisBettiCoefficientReduce D C ρ p U m hm O f t)).1 (Q(O,k.unop) x)
    rw [cmHarrisBettiCoefficientReduce_apply, cmHarrisBettiCoefficientReduce_apply,
      cmHarrisBettiCoefficientReduce_apply, CategoryTheory.Functor.map_comp,
      ConcreteCategory.comp_apply]

/-- Restriction of equivariant functions along the inclusion of the fine preimages. -/
def cmHarrisBettiCoefficientSectionsRestrict {O O' : Opens Sh} (h : O' ≤ O) (j : ℕ) :
    Sec(O,j) →ₗ[R] Sec(O',j) where
  toFun t := ⟨fun y => t.val (Set.inclusion (Set.preimage_mono h) y),
    t.property.1.comp_continuous (continuous_inclusion _),
    fun a y => t.property.2 a (Set.inclusion (Set.preimage_mono h) y)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cmHarrisBettiCoefficientSectionsRestrict_apply {O O' : Opens Sh}
    (h : O' ≤ O) (j : ℕ) (t : Sec(O,j)) (y : Fine(O',j)) :
    (cmHarrisBettiCoefficientSectionsRestrict D C ρ p U m hm h j t).val y =
      t.val (Set.inclusion (Set.preimage_mono h) y) := rfl

/-- Restriction on all finite stages commutes with reduction and descent. -/
def cmHarrisBettiCoefficientSectionSystemRestrict {O O' : Opens Sh} (h : O' ≤ O) :
    cmHarrisBettiCoefficientSectionSystem D C ρ p U m hm O ⟶
      cmHarrisBettiCoefficientSectionSystem D C ρ p U m hm O' where
  app j := ModuleCat.ofHom (cmHarrisBettiCoefficientSectionsRestrict D C ρ p U m hm h j.unop)
  naturality {i j} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    refine cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O' j.unop fun x => ?_
    let x' : Up(O) := Set.inclusion (Set.preimage_mono h) x
    change (cmHarrisBettiCoefficientReduce D C ρ p U m hm O f t).val (Q(O,j.unop) x') =
      (cmHarrisBettiCoefficientReduce D C ρ p U m hm O' f
        (cmHarrisBettiCoefficientSectionsRestrict D C ρ p U m hm h i.unop t)).val (Q(O',j.unop) x)
    rw [cmHarrisBettiCoefficientReduce_apply, cmHarrisBettiCoefficientReduce_apply]
    rfl

/-- Reduction of an integral section commutes with restriction of opens. -/
theorem cmHarrisBettiLatticeReduce_restrict {O O' : Opens Sh} (h : O' ≤ O) (j : ℕ)
    (s : cmHarrisIntegralBettiLocalSections D C ρ p U (O : Set Sh)) :
    cmHarrisBettiLatticeReduce D C ρ p U m hm O' j
        (cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U O h s) =
      cmHarrisBettiCoefficientSectionsRestrict D C ρ p U m hm h j
        (cmHarrisBettiLatticeReduce D C ρ p U m hm O j s) := by
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ :=
    (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O' j).surjective y
  let x' : Up(O) := Set.inclusion (Set.preimage_mono h) x
  change (cmHarrisBettiLatticeReduce D C ρ p U m hm O' j
    (cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U O h s)).val (Q(O',j) x) =
      (cmHarrisBettiLatticeReduce D C ρ p U m hm O j s).val (Q(O,j) x')
  rw [cmHarrisBettiLatticeReduce_apply, cmHarrisBettiLatticeReduce_apply]
  rfl

/-- Coefficient reduction of the `i`-th reduction of an integral section is its `j`-th reduction. -/
theorem cmHarrisBettiCoefficientReduce_latticeReduce (O : Opens Sh) {i j : ℕᵒᵖ} (f : i ⟶ j)
    (s : cmHarrisIntegralBettiLocalSections D C ρ p U (O : Set Sh)) :
    cmHarrisBettiCoefficientReduce D C ρ p U m hm O f
        (cmHarrisBettiLatticeReduce D C ρ p U m hm O i.unop s) =
      cmHarrisBettiLatticeReduce D C ρ p U m hm O j.unop s := by
  refine cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O j.unop fun x => ?_
  rw [cmHarrisBettiCoefficientReduce_apply, cmHarrisBettiLatticeReduce_apply,
    cmHarrisBettiLatticeReduce_apply]
  exact cmHarrisCoefficientDiagram_transition_mk D ρ p U m hm f _

/-- The open's integral Betti lattice sections reduce to this diagram. -/
def cmHarrisBettiLatticeReduceDiagram (O : Opens Sh) :
    (Functor.const ℕᵒᵖ).obj (ModuleCat.of R
      (cmHarrisIntegralBettiLocalSections D C ρ p U (O : Set Sh))) ⟶
      cmHarrisBettiCoefficientSectionSystem D C ρ p U m hm O where
  app j := ModuleCat.ofHom (cmHarrisBettiLatticeReduce D C ρ p U m hm O j.unop)
  naturality {i j} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    refine cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O j.unop fun x => ?_
    change (cmHarrisBettiLatticeReduce D C ρ p U m hm O j.unop t).1 (Q(O,j.unop) x) =
      (cmHarrisBettiCoefficientReduce D C ρ p U m hm O f
        (cmHarrisBettiLatticeReduce D C ρ p U m hm O i.unop t)).1 (Q(O,j.unop) x)
    simp only [cmHarrisBettiCoefficientReduce_apply, cmHarrisBettiLatticeReduce_apply,
      cmHarrisIntegralBettiRelativeReduction]
    exact (cmHarrisCoefficientDiagram_transition_mk D ρ p U m hm f _).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
