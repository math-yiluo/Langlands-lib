import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.Geometry.Building.Kottwitz.TorusCocharacterTower
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.GaloisCohomology.Field.RelativeInflation
import Langlands.Cohomology.Profinite.Cyclic.Profinite

/-! # Descent of the evaluation cup to geometric points -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open ClassFieldTheory.Local GaloisCohomology GaloisCohomology.Local Tate Multiplicative
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace CupDescent

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

private abbrev Lat := cocharacterLattice (baseChanged F K T)
private abbrev Pts := Additive (affinePoints T.toGrp (CommAlgCat.of F K))
private abbrev act (g : K ≃ₐ[F] K) : Pts F K T →+ Pts F K T :=
  (GaloisPoint.conjugate F K T.toGrp g).toAdditive
private abbrev unitAct (g : K ≃ₐ[F] K) : Additive Kˣ →+ Additive Kˣ :=
  (Units.map g.toMonoidHom).toAdditive

private def purePoint (x : Additive Kˣ) (ν : Lat F K T) : Pts F K T :=
  coefficientEvaluation F K T (x ⊗ₜ[ULift.{u} ℤ] ν)

open StarActionFiniteStage in
private theorem tower_eq (E : Type u) [Field E] [Algebra F E] [Algebra E K]
    [IsScalarTower F E K] (ν : Lat F E T) :
    Geometry.Building.Kottwitz.extendGeometricCocharacters F E K T ν =
      cocharacterLattice.towerExtension F E K T ν := by
  let b := algebraBaseMap F E
  let j := algebraBaseMap E K
  let c := algebraBaseMap F K
  let i := towerIsoOf b j T c Lie.algebraBaseMap_tower
  apply Additive.toMul.injective
  change _ = CommGroupScheme.groupHom (cocharacterLattice.baseChange j (baseChanged F E T) ν) ≫
    CommGroupScheme.groupHom i.inv
  unfold i
  rw [cocharacterLattice.groupHom_towerIsoOf_inv]
  rfl

private theorem extend_pure (E : Type u) [Field E] [Algebra F E] [Algebra E K]
    [IsScalarTower F E K] (x : Additive Eˣ) (ν : Lat F E T) :
    (GaloisPoint.relativeExtend F E K T.toGrp).toAdditive (purePoint F E T x ν) =
      purePoint F K T (unitInclusion E K x) (cocharacterLattice.towerExtension F E K T ν) := by
  rw [← tower_eq]
  exact congrArg Additive.ofMul
    (Geometry.Building.Kottwitz.relativeExtend_coefficientEvaluation_tmul F E K T x ν)

variable {T} {U : CommGroupScheme (Spec (CommRingCat.of F))}

private def push (f : T ⟶ U) : Pts F K T →+ Pts F K U :=
  (affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)).toAdditive

private def post (f : T ⟶ U) : Lat F K T →+ Lat F K U :=
  CommGroupScheme.postcompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) _

private theorem push_pure (f : T ⟶ U) (x : Additive Kˣ) (ν : Lat F K T) :
    push F K f (purePoint F K T x ν) = purePoint F K U x (post F K f ν) := by
  apply Additive.toMul.injective
  unfold purePoint
  rw [coefficientEvaluation_tmul, coefficientEvaluation_tmul]
  change affinePointsTarget _ _ _ (GaloisPointComparison.baseChangeCoeffEquiv F K T.toGrp _) =
    GaloisPointComparison.baseChangeCoeffEquiv F K U.toGrp _
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_map]
  congr 1

private theorem act_pure (g : K ≃ₐ[F] K) (x : Additive Kˣ) (ν : Lat F K T) :
    act F K T g (purePoint F K T x ν) =
      purePoint F K T (unitAct F K g x) (torusAction F K T g ν) :=
  (coefficientEvaluation_galois_tmul F K T g x ν).symm

private theorem act_push (f : T ⟶ U) (g : K ≃ₐ[F] K) (p : Pts F K T) :
    act F K U g (push F K f p) = push F K f (act F K T g p) := by
  apply Additive.toMul.injective
  change (_ ≫ p.toMul ≫ (CommGroupScheme.groupHom f).hom.hom) =
    (_ ≫ p.toMul) ≫ (CommGroupScheme.groupHom f).hom.hom
  rw [Category.assoc]

private theorem action_post (f : T ⟶ U) (g : K ≃ₐ[F] K) (ν : Lat F K T) :
    torusAction F K U g (post F K f ν) = post F K f (torusAction F K T g ν) :=
  cocharacterLattice.galoisRepresentation_postcompose F K f g ν

private theorem point_induction (hT : IsSplitTorus (baseChanged F K T).toGrp)
    {P : Pts F K T → Prop} (p : Pts F K T)
    (ht : ∀ x ν, P (purePoint F K T x ν))
    (ha : ∀ a b, P a → P b → P (a + b)) : P p := by
  obtain ⟨t, rfl⟩ := (coefficientPointEquiv F K T hT).surjective p
  induction t using TensorProduct.inductionOn with
  | tmul x ν => exact ht x ν
  | add a b h k => rw [map_add]; exact ha _ _ h k

private theorem contract_pure
    (b : Lat F K T →ₗ[ULift.{u} ℤ] ULift.{u} ℤ) (x : Additive Kˣ) (ν : Lat F K T) :
    contractRight (unitsRepresentation F K) (latticeRepresentation F K T) b
      (x ⊗ₜ[ULift.{u} ℤ] ν) = (b ν).down • x := by
  change b ν • x = _
  exact Int.cast_smul_eq_zsmul (ULift.{u} ℤ) (b ν).down x

/-- Contract an integer form against a point using the inverse tensor evaluation. -/
private def eval (hT : IsSplitTorus (baseChanged F K T).toGrp)
    (l : Lat F K T →+ ℤ) : Pts F K T →+ Additive Kˣ :=
  let b := ((ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
    l.toIntLinearMap).restrictScalars (ULift.{u} ℤ)
  (contractRight (unitsRepresentation F K) (latticeRepresentation F K T) b).toAddMonoidHom.comp
    (coefficientPointEquiv F K T hT).symm.toAddMonoidHom

private theorem eval_pure (hT : IsSplitTorus (baseChanged F K T).toGrp)
    (l : Lat F K T →+ ℤ) (x : Additive Kˣ) (ν : Lat F K T) :
    eval F K hT l (purePoint F K T x ν) = l ν • x := by
  let b := ((ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
    l.toIntLinearMap).restrictScalars (ULift.{u} ℤ)
  change contractRight (unitsRepresentation F K) (latticeRepresentation F K T) b
    ((coefficientPointEquiv F K T hT).symm
      (coefficientPointEquiv F K T hT (x ⊗ₜ[ULift.{u} ℤ] ν))) = _
  rw [LinearEquiv.symm_apply_apply, contract_pure]
  rfl

variable (T) in
/-- A geometric logarithm and its integral boundary, evaluated on translated
cocharacters to match the second argument of the cup. -/
private structure Boundary where
  split : IsSplitTorus (baseChanged F K T).toGrp
  L : Lat F K T →+ ℂ
  b : (K ≃ₐ[F] K) → Lat F K T →+ ℤ
  lc : IsLocallyConstant b
  value : ∀ g ν, (b g (torusAction F K T g ν) : ℂ) = L ν - L (torusAction F K T g ν)

variable {F K}

private def Boundary.pair (B : Boundary F K T) (g : K ≃ₐ[F] K) : Pts F K T →+ Additive Kˣ :=
  eval F K B.split (B.b g)

private theorem Boundary.cross (B : Boundary F K T) (g h : K ≃ₐ[F] K) (p : Pts F K T) :
    B.pair (g * h) (act F K T g p) =
      B.pair g (act F K T g p) + unitAct F K g (B.pair h p) := by
  unfold pair
  induction p using point_induction F K B.split with
  | ha a b ha hb => simp only [map_add, ha, hb]; abel
  | ht x ν =>
    obtain ⟨ν₀, rfl⟩ : ∃ ν₀, torusAction F K T h ν₀ = ν :=
      ⟨_, Representation.self_inv_apply _ _ _⟩
    have e : B.b (g * h) (torusAction F K T g (torusAction F K T h ν₀)) =
        B.b g (torusAction F K T g (torusAction F K T h ν₀)) + B.b h (torusAction F K T h ν₀) := by
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_add, B.value g, B.value h, ← Module.End.mul_apply, ← _root_.map_mul, B.value]
      abel
    rw [act_pure, eval_pure, eval_pure, eval_pure, e, add_zsmul, map_zsmul]

private theorem integer_diff {A : Type u} [AddCommGroup A] (L M : A →+ ℂ)
    (h : ∀ ν, periodExp (L ν) = periodExp (M ν)) :
    ∃ d : A →+ ℤ, ∀ ν, (d ν : ℂ) = L ν - M ν := by
  have hd (ν : A) : ∃ n : ℤ, (n : ℂ) = L ν - M ν := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h ν)
    refine ⟨n, ?_⟩
    apply mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
    rw [sub_mul, mul_comm (L ν), mul_comm (M ν), hn, add_sub_cancel_left]
  choose d h using hd
  refine ⟨{ toFun := d, map_zero' := ?_, map_add' := ?_ }, h⟩
  · apply Int.cast_injective (α := ℂ)
    rw [h, map_zero, map_zero, sub_self, Int.cast_zero]
  · intro x y
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_add, h, h, h, map_add, map_add]
    abel

private theorem compare_pair (f : T ⟶ U) (B : Boundary F K T) (C : Boundary F K U)
    (d : Lat F K T →+ ℤ) (hd : ∀ ν, (d ν : ℂ) = B.L ν - C.L (post F K f ν))
    (g : K ≃ₐ[F] K) (p : Pts F K T) :
    B.pair g (act F K T g p) - C.pair g (push F K f (act F K T g p)) =
      unitAct F K g (eval F K B.split d p) - eval F K B.split d (act F K T g p) := by
  unfold Boundary.pair
  induction p using point_induction F K B.split with
  | ha a b ha hb => simp only [map_add, add_sub_add_comm, ha, hb]
  | ht x ν =>
    have e : B.b g (torusAction F K T g ν) - C.b g (post F K f (torusAction F K T g ν)) =
        d ν - d (torusAction F K T g ν) := by
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_sub, Int.cast_sub, B.value, ← action_post, C.value, hd, hd, action_post]
      abel
    rw [act_pure, push_pure, eval_pure, eval_pure, eval_pure, eval_pure, map_zsmul,
      ← sub_smul, ← sub_smul, e]

private abbrev Coc (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K))

private def rep (z : Coc F K T) (g : K ≃ₐ[F] K) : Pts F K T := Additive.ofMul (z.val g)

private theorem rep_mul (z : Coc F K T) (g h : K ≃ₐ[F] K) :
    rep z (g * h) = rep z g + act F K T g (rep z h) :=
  congrArg Additive.ofMul (z.property g h)

private theorem rep_change (f : T ⟶ U) (z : Coc F K T) (t : Coc F K U)
    (hz : IsLocallyConstant z.val) (ht : IsLocallyConstant t.val)
    (he : torusH1Map F K f (lcClass z hz) = lcClass t ht) :
    ∃ a : Pts F K U, ∀ g, rep t g = -a + push F K f (rep z g) + act F K U g a := by
  let m := affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
  let z' : Coc F K U := mapCocycle m (fun σ x => by
    change (_ ≫ x) ≫ (CommGroupScheme.groupHom f).hom.hom =
      _ ≫ x ≫ (CommGroupScheme.groupHom f).hom.hom
    rw [Category.assoc]) z
  have eq : (Quotient.mk _ z' : TwistedConjugacy.H1 (K ≃ₐ[F] K)
      (affinePoints U.toGrp (CommAlgCat.of F K))) = Quotient.mk _ t := congrArg Subtype.val he
  obtain ⟨a, ha⟩ := Quotient.exact eq
  exact ⟨Additive.ofMul a, fun g => congrArg Additive.ofMul (ha g)⟩

private theorem act_mul (g h : K ≃ₐ[F] K) (a : Pts F K U) :
    act F K U (g * h) a = act F K U g (act F K U h a) :=
  congrArg Additive.ofMul (GaloisPoint.conjugate_mul F K U.toGrp g h a.toMul)

/-- Simultaneous changes of logarithm and point representative contribute two
terms to a single locally constant primitive. -/
private theorem primitive (f : T ⟶ U) (B : Boundary F K T) (C : Boundary F K U)
    (d : Lat F K T →+ ℤ) (hd : ∀ ν, (d ν : ℂ) = B.L ν - C.L (post F K f ν))
    (z : Coc F K T) (t : Coc F K U) (hz : IsLocallyConstant z.val) (ht : IsLocallyConstant t.val)
    (he : torusH1Map F K f (lcClass z hz) = lcClass t ht) :
    ∃ q : (K ≃ₐ[F] K) → Additive Kˣ, IsLocallyConstant q ∧ ∀ g h,
      B.pair g (act F K T g (rep z h)) - C.pair g (act F K U g (rep t h)) =
        unitAct F K g (q h) - q (g * h) + q g := by
  obtain ⟨a, ha⟩ := rep_change f z t hz ht he
  have hz' : IsLocallyConstant (rep z) := hz.comp Additive.ofMul
  have ht' : IsLocallyConstant (rep t) := ht.comp Additive.ofMul
  have hl : IsLocallyConstant (fun g => act F K U g a) := by
    have eq : (fun g => act F K U g a) =
        fun g => rep t g - (-a + push F K f (rep z g)) := by
      funext g
      rw [ha, add_sub_cancel_left]
    rw [eq]
    exact (ht'.prodMk hz').comp (fun p => p.1 - (-a + push F K f p.2))
  let D := eval F K B.split d
  refine ⟨fun g => D (rep z g) + C.pair g (act F K U g a), ?_, fun g h => ?_⟩
  · exact (hz'.comp D).add ((C.lc.prodMk hl).comp (fun p => eval F K C.split p.1 p.2))
  · dsimp only
    rw [ha h, rep_mul, act_mul, C.cross g h]
    simp only [map_add, map_neg, act_push]
    have hpair := compare_pair f B C d hd g (rep z h)
    change _ = unitAct F K g (D (rep z h)) - D (act F K T g (rep z h)) at hpair
    rw [sub_eq_iff_eq_add.mp hpair]
    abel

section Inflation

variable (F E K : Type u) [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [Algebra E K] [IsScalarTower F E K] [FiniteDimensional F E] [IsGalois F E]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "D₀" => latticeRepresentation F E T
local notation "A₀" => unitsRepresentation F E
local notation "ι₀" => cocharacterLattice.towerExtension F E K T

/-- Transport the finite logarithm across the cocharacter equivalence and pull
back its boundary along the continuous restriction of automorphisms. -/
private theorem lift_boundary (hs : IsSplitTorus (baseChanged F E T).toGrp)
    (κ : fixedDual (torusAction F K T)) (χ : fixedDual (integralAction D₀))
    (hχ : ∀ x : D₀, χ.val (ofAdd x) = κ.val (ofAdd (ι₀ x)))
    (b : (E ≃ₐ[F] E) → D₀ →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (hb : IsExponentialBoundary D₀ χ b) :
    ∃ B : Boundary F K T, (∀ ν, periodExp (B.L ν) = (κ.val (ofAdd ν) : ℂ)) ∧
      ∀ g ν, B.b g (ι₀ ν) = (b (g.restrictNormal E) ν).down := by
  obtain ⟨_, L, hL, hδ⟩ := hb
  let e : Lat F E T ≃+ Lat F K T :=
    AddEquiv.ofBijective ι₀ (cocharacterLattice.towerExtension_bijective F E K T hs)
  let l : Lat F K T →+ ℂ := L.comp e.symm.toAddMonoidHom
  let down : ULift.{u} ℤ →+ ℤ := (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toAddMonoidHom
  let b₀ : (E ≃ₐ[F] E) → Lat F K T →+ ℤ := fun s =>
    down.comp ((b s).toAddMonoidHom.comp e.symm.toAddMonoidHom)
  let b' := fun g : K ≃ₐ[F] K => b₀ (g.restrictNormal E)
  have el (ν : Lat F E T) : l (e ν) = L ν := congrArg L (e.symm_apply_apply ν)
  have eb (g : K ≃ₐ[F] K) (ν : Lat F E T) :
      b' g (e ν) = (b (g.restrictNormal E) ν).down :=
    congrArg (fun v => down (b (g.restrictNormal E) v)) (e.symm_apply_apply ν)
  have hs' : IsSplitTorus (baseChanged F K T).toGrp :=
    IsSplitTorus.of_iso (StarActionFiniteStage.groupTowerIsoOf (algebraBaseMap F E)
      (algebraBaseMap E K) (algebraBaseMap F K) Lie.algebraBaseMap_tower T.toGrp)
      (hs.baseChange (algebraBaseMap E K))
  have lc : IsLocallyConstant b' := (IsLocallyConstant.of_discrete b₀).comp_continuous
    (BrauerComparison.normalKrullRestriction F E K).continuous
  have value (g : K ≃ₐ[F] K) (ν : Lat F K T) :
      (b' g (torusAction F K T g ν) : ℂ) = l ν - l (torusAction F K T g ν) := by
    obtain ⟨x, rfl⟩ := e.surjective ν
    let s := g.restrictNormal E
    have h : e ((D₀).ρ s x) = torusAction F K T g (e x) :=
      cocharacterLattice.towerExtension_galois F E K T hs s g
        (fun a => (g.restrictNormal_commutes E a).symm) x
    rw [← h, eb, el, el, hδ s, Representation.inv_self_apply]
  refine ⟨⟨hs', l, b', lc, value⟩, ?_, eb⟩
  intro ν
  obtain ⟨x, rfl⟩ := e.surjective ν
  change periodExp (l (e x)) = (κ.val (ofAdd (ι₀ x)) : ℂ)
  rw [el, hL, hχ]

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem lift_contract (B : Boundary F K T) (g : K ≃ₐ[F] K)
    (b : D₀ →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (hb : ∀ ν, B.b g (ι₀ ν) = (b ν).down)
    (t : Additive Eˣ ⊗[ULift.{u} ℤ] Lat F E T) :
    unitInclusion E K (contractRight A₀ D₀ b t) =
      B.pair g ((GaloisPoint.relativeExtend F E K T.toGrp).toAdditive
        (coefficientEvaluation F E T t)) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x ν =>
    rw [contract_pure, map_zsmul]
    change _ = eval F K B.split (B.b g)
      ((GaloisPoint.relativeExtend F E K T.toGrp).toAdditive (purePoint F E T x ν))
    rw [extend_pure, eval_pure, hb]
    rfl

omit [FiniteDimensional F E] in
/-- Recover the translate in the second slot of the cup by subtracting two
cocycle values. This works in both coefficient groups. -/
private theorem lift_cup (B : Boundary F K T)
    (b : (E ≃ₐ[F] E) → D₀ →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (hb : ∀ g ν, B.b g (ι₀ ν) = (b (g.restrictNormal E) ν).down)
    (z : groupCohomology.cocycles₁ (A₀ ⊗ D₀)) (t : Coc F K T)
    (ht : ∀ g : K ≃ₐ[F] K, t.val g = GaloisPoint.relativeExtend F E K T.toGrp
      (coefficientEvaluation F E T (z (g.restrictNormal E))).toMul)
    (g h : K ≃ₐ[F] K) :
    unitInclusion E K (evaluationCup A₀ D₀ b z.val (g.restrictNormal E, h.restrictNormal E)) =
      B.pair g (act F K T g (rep t h)) := by
  let r : (K ≃ₐ[F] K) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  have et (s : K ≃ₐ[F] K) : rep t s = (GaloisPoint.relativeExtend F E K T.toGrp).toAdditive
      (coefficientEvaluation F E T (z.val (r s))) := congrArg Additive.ofMul (ht s)
  have e : (A₀ ⊗ D₀).ρ (r g) (z.val (r h)) = z.val (r (g * h)) - z.val (r g) := by
    rw [_root_.map_mul, (groupCohomology.mem_cocycles₁_iff z.val).mp z.property,
      add_sub_cancel_right]
  change unitInclusion E K (contractRight A₀ D₀ (b (r g)) ((A₀ ⊗ D₀).ρ (r g) (z.val (r h)))) = _
  rw [lift_contract F E K T B g (b (r g)) (hb g), e, map_sub, map_sub, ← et, ← et,
    rep_mul, add_sub_cancel_left]

end Inflation

open ProfiniteCohomology

section Continuous

variable [IsSepClosure F K]

private def readTwo (w : cocycles (unitsModule F K) 2) (g h : K ≃ₐ[F] K) : Additive Kˣ :=
  cochainOf (unitsModule F K) (cocycleι (unitsModule F K) 2 w) ![g, h]

private theorem class_eq (f : T ⟶ U) (B : Boundary F K T) (C : Boundary F K U)
    (hlog : ∀ ν, periodExp (B.L ν) = periodExp (C.L (post F K f ν)))
    (z : Coc F K T) (t : Coc F K U) (hz : IsLocallyConstant z.val) (ht : IsLocallyConstant t.val)
    (he : torusH1Map F K f (lcClass z hz) = lcClass t ht)
    (v w : cocycles (unitsModule F K) 2)
    (hv : ∀ g h, readTwo v g h = B.pair g (act F K T g (rep z h)))
    (hw : ∀ g h, readTwo w g h = C.pair g (act F K U g (rep t h))) :
    cohomologyπ (unitsModule F K) 2 v = cohomologyπ (unitsModule F K) 2 w := by
  obtain ⟨d, hd⟩ := integer_diff B.L (C.L.comp (post F K f)) hlog
  obtain ⟨q, hq, hδ⟩ := primitive f B C d hd z t hz ht he
  rw [← sub_eq_zero, ← map_sub, cohomologyπ_two_eq_zero_iff]
  refine ⟨q, hq, fun g h => ?_⟩
  rw [map_sub]
  change readTwo v g h - readTwo w g h = unitAct F K g (q h) - q (g * h) + q g
  rw [hv, hw, hδ]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Inflate the relative class, retaining a point representative and a logarithm
on the geometric lattice that compute the inflated cocycle. -/
private theorem geometric {κ : fixedDual (torusAction F K T)} {y : TorusH1 F K T} {v : ℂˣ}
    (hv : HasTorusValue F K T κ y v) :
    ∃ B : Boundary F K T, (∀ ν, periodExp (B.L ν) = (κ.val (ofAdd ν) : ℂ)) ∧
    ∃ (t : Coc F K T) (ht : IsLocallyConstant t.val), lcClass t ht = y ∧
    ∃ w : cocycles (unitsModule F K) 2,
      (∀ g h, readTwo w g h = B.pair g (act F K T g (rep t h))) ∧
      HasPhase (invariant F K (cohomologyπ (unitsModule F K) 2 w)) v := by
  obtain ⟨E, _, _, _, _, _, _, hs, s, hsplit, χ, hχ, b, hb, z, hy, c, hc, hv⟩ := hv
  obtain ⟨B, hL, hB⟩ := lift_boundary F E K T hs κ χ hχ b hb
  obtain ⟨t, ht, hrep, he⟩ := hsplit z
  obtain ⟨w, hw, hval⟩ := exists_cocycle_relativeToContinuous_H2π F E K c
  refine ⟨B, hL, t, ht, he.symm.trans hy, w, fun g h => ?_, ?_⟩
  · refine (hval ![g, h]).trans ?_
    change unitInclusion E K (c.val (g.restrictNormal E, h.restrictNormal E)) = _
    rw [hc]
    exact lift_cup F E K T B b hB z t hrep g h
  · rw [hw]
    exact hv

end Continuous

private theorem phase_unique {r : RationalModIntegers} {v w : ℂˣ}
    (hv : HasPhase r v) (hw : HasPhase r w) : v = w := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) r
  exact Units.ext ((hv q hq).symm.trans (hw q hq))

end CupDescent

open CupDescent in
/-- The evaluation cup descends through arbitrary finite Galois splitting fields
and is natural in the torus. -/
theorem torusCupDescent : TorusCupDescentStatement.{u} := by
  intro F K _ _ _ _ _ _ _ T U _ _ f κ κU hp y v w hv hw
  obtain ⟨B, hB, z, hz, hzy, a, ha, hpa⟩ := geometric hv
  obtain ⟨C, hC, t, ht, hty, b, hb, hpb⟩ := geometric hw
  have he : torusH1Map F K f (lcClass z hz) = lcClass t ht := by rw [hzy, hty]
  have hl (ν : Lat F K T) : periodExp (B.L ν) = periodExp (C.L (post F K f ν)) := by
    rw [hB, hC, hp]
    rfl
  rw [class_eq f B C hl z t hz ht he a b ha hb] at hpa
  exact phase_unique hpa hpb

end Langlands.Endoscopy.LocalDuality
