import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction
import Langlands.Correspondence.Laumon.TorsionGenericRankFiniteLowerStar
import Langlands.Correspondence.Laumon.FiniteGenericFibre
import Langlands.Correspondence.Laumon.GaloisTransportTopology
import Mathlib.FieldTheory.Galois.Profinite
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Forget
import WeilConjectures.SixFunctors.Finite.BaseChange
import WeilConjectures.RepresentationTheory.DiscreteModule.Induction

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Scheme Etale
open scoped AlgebraicGeometry.Etale

section DiscreteCoinduction

variable {H G : Type u} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup G] (j : H →* G)

omit [IsTopologicalGroup H] in
/-- Every equivariant function has open stabilizer when the image of the inducing group is open
of finite index and the inducing module is discrete. -/
private lemma coinducedAction_isDiscrete (hj : IsOpenMap j) [j.range.FiniteIndex]
    (N : DiscreteModule.{u + 1} H) : Action.IsDiscreteModule (coinducedAction j N.obj) := by
  intro f
  let V (c : Quotient (QuotientGroup.rightRel j.range)) : Subgroup G :=
    ((N.obj.stabilizer (f.1 c.out)).map j).comap (MulAut.conj c.out).toMonoidHom
  refine Subgroup.isOpen_mono (H₁ := ⨅ c, V c) ?_ ?_
  · intro g hg
    rw [Action.mem_stabilizer]
    apply Subtype.ext
    funext x
    change f.1 (x * g) = f.1 x
    let c : Quotient (QuotientGroup.rightRel j.range) := Quotient.mk _ x
    have hc : x * c.out⁻¹ ∈ j.range := DiscreteModule.mul_inv_cosetRep_mem x
    obtain ⟨h, hh⟩ := hc
    obtain ⟨h', hh', heq⟩ := Subgroup.mem_iInf.1 hg c
    change j h' = c.out * g * c.out⁻¹ at heq
    have hx : j h * c.out = x := by rw [hh]; simp
    have hcg : c.out * g = j h' * c.out := by rw [heq]; simp
    rw [← hx, mul_assoc, hcg, f.2 h, f.2 h, f.2 h']
    have hfix := Action.mem_stabilizer.mp (show h' ∈ N.obj.stabilizer (f.1 c.out) from hh')
    exact congrArg (N.obj.ρ h).asHom.hom hfix
  · rw [Subgroup.coe_iInf]
    apply isOpen_iInter_of_finite
    intro c
    have h : IsOpen (((N.obj.stabilizer (f.1 c.out)).map j : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]
      exact hj _ (N.isOpen_stabilizer _)
    exact h.preimage (show Continuous fun v : G ↦ c.out * v * c.out⁻¹ by fun_prop)

variable (hj : Continuous j) (hopen : IsOpenMap j) [j.range.FiniteIndex]

/-- Coinduction on discrete modules, with underlying action `coinducedAction`. -/
private def discreteCoinduced : DiscreteModule.{u + 1} H ⥤ DiscreteModule.{u + 1} G where
  obj N := ⟨coinducedAction j N.obj, coinducedAction_isDiscrete j hopen N⟩
  map φ := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun f := ⟨fun g ↦ φ.hom.hom.hom (f.1 g), fun h g ↦ by
            dsimp only
            rw [f.2 h g, Action.hom_comm_apply]⟩
          map_zero' := by ext g; exact map_zero φ.hom.hom.hom
          map_add' f f' := by ext g; exact map_add φ.hom.hom.hom (f.1 g) (f'.1 g) }
      comm _ := rfl }

/-- The adjunct of `φ` sends `x` to the function `g ↦ φ(g • x)`. -/
private def discreteCoinducedLift {M : DiscreteModule.{u + 1} G} {N : DiscreteModule.{u + 1} H}
    (φ : (DiscreteModule.res.{u + 1} j hj).obj M ⟶ N) : M ⟶ (discreteCoinduced j hopen).obj N := by
  let φ₀ : M.obj.V ⟶ N.obj.V := φ.hom.hom
  exact ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun x := ⟨fun g ↦ φ₀.hom ((M.obj.ρ g).asHom.hom x), fun h g ↦ by
            dsimp only
            rw [Action.ρ_mul_apply]
            exact Action.hom_comm_apply φ.hom h ((M.obj.ρ g).asHom.hom x)⟩
          map_zero' := by ext g; simp
          map_add' _ _ := by ext g; simp }
      comm g := AddCommGrpCat.ext fun x ↦ Subtype.ext (funext fun y ↦ by
        change φ₀.hom ((M.obj.ρ y).asHom.hom ((M.obj.ρ g).asHom.hom x)) =
          φ₀.hom ((M.obj.ρ (y * g)).asHom.hom x)
        rw [Action.ρ_mul_apply]) }

/-- Evaluation at `1` on coinduced functions is equivariant for the restricted action. -/
private def discreteCoinducedEval (N : DiscreteModule.{u + 1} H) :
    (DiscreteModule.res.{u + 1} j hj).obj ((discreteCoinduced j hopen).obj N) ⟶ N :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun f := f.1 1
          map_zero' := rfl
          map_add' _ _ := rfl }
      comm h := AddCommGrpCat.ext fun f ↦ by
        change f.1 (1 * j h) = (N.obj.ρ h).asHom.hom (f.1 1)
        rw [one_mul, ← f.2 h 1, mul_one] }

private def resDiscreteCoinducedAdjunction :
    DiscreteModule.res.{u + 1} j hj ⊣ discreteCoinduced j hopen :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N :=
        { toFun := discreteCoinducedLift j hj hopen
          invFun F := (DiscreteModule.res.{u + 1} j hj).map F ≫ discreteCoinducedEval j hj hopen N
          left_inv φ := by
            ext x
            change φ.hom.hom.hom ((M.obj.ρ 1).asHom.hom x) = φ.hom.hom.hom x
            erw [map_one, End.one_asHom]
            rfl
          right_inv F := by
            ext x
            apply Subtype.ext
            funext g
            change (F.hom.hom.hom ((M.obj.ρ g).asHom.hom x)).1 1 = (F.hom.hom.hom x).1 g
            rw [Action.hom_comm_apply]
            change (F.hom.hom.hom x).1 (1 * g) = _
            rw [one_mul] }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

end DiscreteCoinduction

section ChangeOfPoint

variable {X : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  [IsSepClosed Ω] [IsSepClosed Ω'] {s : Spec (.of Ω) ⟶ X} {t : Spec (.of Ω') ⟶ X}

/-- An isomorphism of source fields over the base scheme identifies the étale points by
precomposition. -/
private def precompEtalePointIso (a : Spec (.of Ω') ≅ Spec (.of Ω)) (ha : a.hom ≫ s = t) :
    pointSmallEtale s ≅ pointSmallEtale t :=
  let b : Over.mk t ≅ Over.mk s := Over.isoMk a ha
  GrothendieckTopology.Point.isoMk (Functor.isoWhiskerLeft (Etale.forget X) (coyoneda.mapIso b.op))

end ChangeOfPoint

section FieldRestriction

variable {K L ΩK ΩL : Type u} [Field K] [Field L] [Field ΩK] [Field ΩL] [Algebra K L]
  [Algebra K ΩK] [Algebra L ΩL] [IsSepClosed ΩK] [IsSepClosed ΩL]
  (τ : ΩL ≃+* ΩK)
  (hτ : ∀ a : K, τ (algebraMap L ΩL (algebraMap K L a)) = algebraMap K ΩK a)

local notation "g" => Scheme.specAlgebraMap K L
local notation "sK" => Scheme.specAlgebraMap K ΩK
local notation "sL" => Scheme.specAlgebraMap L ΩL
local notation "j" => galoisTransportHom τ hτ
local notation "a" => Scheme.Spec.mapIso τ.symm.toCommRingCatIso.op

omit [IsSepClosed ΩK] [IsSepClosed ΩL] in
include hτ in
private lemma specIso_comp_specAlgebraMap : (a).hom ≫ sK = sL ≫ g := by
  change Spec.map (CommRingCat.ofHom τ.symm.toRingHom) ≫ sK = sL ≫ g
  simp only [specAlgebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext x
  change τ.symm (algebraMap K ΩK x) = algebraMap L ΩL (algebraMap K L x)
  rw [← hτ x, RingEquiv.symm_apply_apply]

omit [IsSepClosed ΩK] [IsSepClosed ΩL] in
private lemma specIso_comp_galoisOverHom (σ : Gal(ΩL/L)) :
    (a).hom ≫ (galoisOverHom (j σ)).left = (galoisOverHom σ).left ≫ (a).hom := by
  change Spec.map (CommRingCat.ofHom τ.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (j σ).toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.symm.toRingHom)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext x
  change τ.symm (τ (σ (τ.symm x))) = σ (τ.symm x)
  exact τ.symm_apply_apply _

/-- The stalk of the pullback on the spectrum of `L` identifies with the stalk on the
spectrum of `K` by the chosen isomorphism of separable closures. -/
private def fieldPullbackStalkIso :
    (galoisPoint K ΩK).sheafFiber (A := AddCommGrpCat.{u + 1}) ≅ (g)^*[AddCommGrpCat.{u + 1}] ⋙ (galoisPoint L ΩL).sheafFiber :=
  (pointSmallEtale sK).uliftSheafFiberIso AddCommGrpCat.{u + 1} ≪≫
    GrothendieckTopology.Point.sheafFiberIso (precompEtalePointIso a (specIso_comp_specAlgebraMap τ hτ)) ≪≫
    (Etale.upperStarCompSheafFiberIso AddCommGrpCat.{u + 1} g sL).symm ≪≫
    Functor.isoWhiskerLeft _ ((pointSmallEtale sL).uliftSheafFiberIso AddCommGrpCat.{u + 1}).symm

private def fieldPullbackLift (W : (Spec (.of K)).Etale) (x : (galoisPoint K ΩK).fiber.obj W) :
    (galoisPoint L ΩL).fiber.obj ((g).Etale.obj W) :=
  ULift.up <| (pointSmallEtaleFiberEtaleIso g sL).inv.app W
    ((precompEtalePointIso a (specIso_comp_specAlgebraMap τ hτ)).inv.hom.app W x.down)

private lemma fieldPullbackStalkIso_germ (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (W : (Spec (.of K)).Etale) (x : (galoisPoint K ΩK).fiber.obj W) :
    (galoisPoint K ΩK).toPresheafFiber W x F.obj ≫ (fieldPullbackStalkIso τ hτ).hom.app F =
      ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app F).hom.app (op W) ≫
        (galoisPoint L ΩL).toPresheafFiber ((g).Etale.obj W) (fieldPullbackLift τ hτ W x)
          ((g)^*[AddCommGrpCat.{u + 1}].obj F).obj := by
  obtain ⟨x⟩ := x
  let e := precompEtalePointIso a (specIso_comp_specAlgebraMap τ hτ)
  let x' := e.inv.hom.app W x
  change ((pointSmallEtale sK).ulift.{u + 1}).toPresheafFiber W (ULift.up x) F.obj ≫
    ((pointSmallEtale sK).uliftSheafFiberIso AddCommGrpCat.{u + 1}).hom.app F ≫
    (GrothendieckTopology.Point.sheafFiberIso e).hom.app F ≫
    (Etale.upperStarCompSheafFiberIso AddCommGrpCat.{u + 1} g sL).inv.app F ≫
    ((pointSmallEtale sL).uliftSheafFiberIso AddCommGrpCat.{u + 1}).inv.app
      ((g)^*[AddCommGrpCat.{u + 1}].obj F) = _
  erw [← Category.assoc,
    GrothendieckTopology.Point.toPresheafFiber_uliftSheafFiberIso_hom_app]
  erw [GrothendieckTopology.Point.toPresheafFiber_sheafFiberIso_inv_app_assoc e.symm]
  change (pointSmallEtale (sL ≫ g)).toPresheafFiber W x' F.obj ≫
      (Etale.upperStarCompSheafFiberIso AddCommGrpCat.{u + 1} g sL).inv.app F ≫ _ = _
  have h := Etale.unit_app_toPresheafFiber_upperStarCompSheafFiberIso_hom AddCommGrpCat.{u + 1} g F sL W x'
  erw [← Category.assoc, ← Iso.app_hom] at h
  erw [← Category.assoc, ← (Iso.eq_comp_inv _).2 h, Category.assoc]
  congr 1
  exact ((Iso.eq_comp_inv _).2
    ((pointSmallEtale sL).toPresheafFiber_uliftSheafFiberIso_hom_app AddCommGrpCat.{u + 1}
      ((g)^*[AddCommGrpCat.{u + 1}].obj F) ((g).Etale.obj W)
      ((pointSmallEtaleFiberEtaleIso g sL).inv.app W x'))).symm

private lemma fieldPullbackLift_act (W : (Spec (.of K)).Etale)
    (x : (galoisPoint K ΩK).fiber.obj W) (σ : Gal(ΩL/L)) :
    fieldPullbackLift τ hτ W ((galoisPointAct K ΩK (j σ)).asHom.app W x) =
      (galoisPointAct L ΩL σ).asHom.app ((g).Etale.obj W) (fieldPullbackLift τ hτ W x) := by
  apply ULift.ext
  apply Over.OverMorphism.ext
  let e := precompEtalePointIso a (specIso_comp_specAlgebraMap τ hτ)
  let x' := e.inv.hom.app W x.down
  let xσ' := e.inv.hom.app W (galoisOverHom (j σ) ≫ x.down)
  change ((pointSmallEtaleFiberEtaleIso g sL).inv.app W xσ').left =
    (galoisOverHom σ).left ≫ ((pointSmallEtaleFiberEtaleIso g sL).inv.app W x').left
  apply pullback.hom_ext
  · erw [pointSmallEtaleFiberEtaleIso_inv_app_left_fst, Category.assoc,
      pointSmallEtaleFiberEtaleIso_inv_app_left_fst]
    change (a).hom ≫ ((galoisOverHom (j σ)).left ≫ x.down.left) =
      (galoisOverHom σ).left ≫ ((a).hom ≫ x.down.left)
    simp only [← Category.assoc, specIso_comp_galoisOverHom τ hτ σ]
  · erw [pointSmallEtaleFiberEtaleIso_inv_app_left_snd, Category.assoc,
      pointSmallEtaleFiberEtaleIso_inv_app_left_snd]
    exact (Over.w (galoisOverHom σ)).symm

set_option maxHeartbeats 600000 in
private lemma fieldPullbackStalkIso_comm
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1}) (σ : Gal(ΩL/L)) :
    (galoisPoint K ΩK).presheafFiberAct (galoisPointAct K ΩK) F.obj (j σ) ≫
        (fieldPullbackStalkIso τ hτ).hom.app F =
      (fieldPullbackStalkIso τ hτ).hom.app F ≫
        (galoisPoint L ΩL).presheafFiberAct (galoisPointAct L ΩL)
          ((g)^*[AddCommGrpCat.{u + 1}].obj F).obj σ := by
  apply (galoisPoint K ΩK).presheafFiber_hom_ext (P := F.obj)
  intro W x
  erw [GrothendieckTopology.Point.toPresheafFiber_presheafFiberAct_assoc,
    fieldPullbackStalkIso_germ τ hτ, reassoc_of% fieldPullbackStalkIso_germ τ hτ F W x]
  let P := ((g)^*[AddCommGrpCat.{u + 1}].obj F).obj
  let W' := (g).Etale.obj W
  let unit : F.obj.obj (op W) ⟶ P.obj (op W') :=
    ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app F).hom.app (op W)
  let germ (y : (galoisPoint L ΩL).fiber.obj W') := (galoisPoint L ΩL).toPresheafFiber W' y P
  let act := (galoisPoint L ΩL).presheafFiberAct (galoisPointAct L ΩL) P σ
  let x' := fieldPullbackLift τ hτ W x
  change unit ≫ germ (fieldPullbackLift τ hτ W ((galoisPointAct K ΩK (j σ)).asHom.app W x)) =
    (unit ≫ germ x') ≫ act
  calc
    _ = unit ≫ germ ((galoisPointAct L ΩL σ).asHom.app W' x') :=
      congrArg (fun y ↦ unit ≫ germ y) (fieldPullbackLift_act τ hτ W x σ)
    _ = unit ≫ (germ x' ≫ act) :=
      congrArg (unit ≫ ·)
        ((galoisPoint L ΩL).toPresheafFiber_presheafFiberAct (galoisPointAct L ΩL) P σ W' x').symm
    _ = _ := (Category.assoc unit (germ x') act).symm

variable [Algebra.IsSeparable K ΩK] [Algebra.IsSeparable L ΩL]

local notation "EK" => Scheme.etaleSheafEquivDiscreteModule K ΩK
local notation "EL" => Scheme.etaleSheafEquivDiscreteModule L ΩL

/-- In the field equivalences, pullback is restriction along the homomorphism
obtained by conjugating automorphisms by the chosen isomorphism of closures. -/
private def fieldPullbackResIso (hj : Continuous j) :
    (EK).functor ⋙ DiscreteModule.res.{u + 1} j hj ≅
      (g)^*[AddCommGrpCat.{u + 1}] ⋙ (EL).functor :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
    (Action.mkIso ((fieldPullbackStalkIso τ hτ).app F)
      (fieldPullbackStalkIso_comm τ hτ F))) (by
    intro F F' φ
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    exact (fieldPullbackStalkIso τ hτ).hom.naturality φ)

variable [FiniteDimensional K L] [IsGalois K ΩK]

omit [IsSepClosed ΩK] [IsSepClosed ΩL] [Algebra.IsSeparable K ΩK] in
/-- The transported Galois homomorphism is continuous and open in the Krull topologies. -/
private lemma galoisTransport_continuous_open : Continuous j ∧ IsOpenMap j := by
  have ho := isOpen_range_galoisTransportHom τ hτ
  let : CompactSpace (j).range :=
    isCompact_iff_compactSpace.mp ((j).range.isClosed_of_isOpen ho).isCompact
  let e : (j).range ≃ₜ Gal(ΩL/L) :=
    (continuous_rangeInverse_galoisTransportHom τ hτ).homeoOfEquivCompactToT2
      (f := (MonoidHom.ofInjective (galoisTransportHom_injective τ hτ)).symm.toEquiv)
  exact ⟨continuous_subtype_val.comp e.symm.continuous,
    ho.isOpenMap_subtype_val.comp e.symm.isOpenMap⟩

/-- The direct image on spectra of fields corresponds to coinduction of the stalk action. -/
private def fieldLowerStarCoinducedIso
    (F : Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u + 1}) :
    ((EK).functor.obj ((g)_*[AddCommGrpCat.{u + 1}].obj F)).obj ≅
      coinducedAction j ((EL).functor.obj F).obj := by
  let hj := (galoisTransport_continuous_open τ hτ).1
  let hopen := (galoisTransport_continuous_open τ hτ).2
  let adj₁ := (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).comp
    (EL).toAdjunction
  let adj₂ := ((EK).toAdjunction.comp (resDiscreteCoinducedAdjunction j hj hopen)).ofNatIsoLeft
    (fieldPullbackResIso τ hτ hj)
  let e := (adj₁.rightAdjointUniq adj₂).app ((EL).functor.obj F)
  exact (Action.IsDiscreteModule.ι).mapIso
    ((EK).functor.mapIso ((g)_*[AddCommGrpCat.{u + 1}].mapIso
          ((EL).unitIso.app F) ≪≫ e) ≪≫
      (EK).counitIso.app ((discreteCoinduced j hopen).obj ((EL).functor.obj F)))

end FieldRestriction

/-- The cartesian generic fibre square remains cartesian after restricting the finite
morphism to a nonempty open of the target and its preimage. -/
private lemma isPullback_curveGenericPoint_morphismRestrict
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] (U : X.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)]
    (hgen : f (genericPoint Y) = genericPoint X) :
    IsPullback (Spec.map (f.functionFieldMap hgen)) (curveGenericPoint Y (f ⁻¹ᵁ U))
      (curveGenericPoint X U) (f ∣_ U) := by
  refine IsPullback.of_bot ?_ (curveGenericPoint_comp_morphismRestrict f U hgen).symm
    (isPullback_morphismRestrict f U)
  simpa only [curveGenericPoint, Scheme.Opens.fromSpecStalkOfMem_ι] using
    isPullback_specMap_functionFieldMap f hgen

set_option maxHeartbeats 600000 in
/-- The generic Galois module of a finite étale direct image is coinduced from that of the
original sheaf, with respect to the chosen identification of separable closures. -/
theorem torsionGenericModuleFiniteLowerStar : TorsionGenericModuleFiniteLowerStarStatement.{u} := by
  intro X Y _ _ f _ U _ _ _ hgen τ hτ Λ _ G
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.functionField Y.functionField :=
    Scheme.Hom.finiteDimensional_functionField f hgen
  let A := AddCommGrpCat.{u + 1}
  let g := Scheme.specAlgebraMap X.functionField Y.functionField
  let ηX := curveGenericPoint X U
  let ηY := curveGenericPoint Y (f ⁻¹ᵁ U)
  let V := (sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) A)).obj G
  let F := (ηY)^*[A].obj V
  let EX := Scheme.etaleSheafEquivDiscreteModule X.functionField (SeparableClosure X.functionField)
  let EY := Scheme.etaleSheafEquivDiscreteModule Y.functionField (SeparableClosure Y.functionField)
  have sq : IsPullback ηY g (f ∣_ U) ηX :=
    (isPullback_curveGenericPoint_morphismRestrict f U hgen).flip
  have : IsFinite (f ∣_ U) := MorphismProperty.of_isPullback (isPullback_morphismRestrict f U).flip
    (P := @IsFinite) inferInstance
  have := Etale.isIso_baseChangeMap_of_isFinite A sq
  let e₀ := (asIso (Etale.upperStarForget₂Comparison Λ ηX
    ((f ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G))).symm
  let e₁ := asIso ((Etale.baseChangeMap A sq.toCommSq).app V)
  let e₂ := asIso (Etale.upperStarForget₂Comparison Λ ηY G)
  let e₃ := fieldLowerStarCoinducedIso τ hτ F
  let eX := (Action.IsDiscreteModule.ι).mapIso (EX.functor.mapIso (e₀ ≪≫ e₁))
  exact ⟨eX ≪≫ e₃ ≪≫
    ((Action.IsDiscreteModule.ι).mapIso
      ((discreteCoinduced (galoisTransportHom τ hτ)
        (galoisTransport_continuous_open τ hτ).2).mapIso (EY.functor.mapIso e₂)))⟩

end Langlands.Henniart.Laumon
