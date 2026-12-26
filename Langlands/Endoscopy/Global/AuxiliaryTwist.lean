import Langlands.Endoscopy.Global.AuxiliaryCocycle
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData

/-! # Automorphic character of a change of auxiliary embedding -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (dualAct cocharacterMap)
open Multiplicative

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached.Hom

open CanonicalExtension

variable {F : Type} [Field F] [NumberField F]
  {S : Setting F} {D : S.Datum} {R : Realization D}
  {pair : GlobalTorusPairingFamily F S.W} {C A B : R.QuasiSplitAuxiliary}
  {P : Attached pair C} {Q : Attached pair A} {U : Attached pair B}
  {h : Hom P Q}

omit [NumberField F] in
theorem pullback_comp {T V W : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : T ⟶ V) (f : V ⟶ W) (z : DualTorus F W) :
    (z.comp (cocharacterMap F (AlgebraicClosure F) f).toMultiplicative).comp
        (cocharacterMap F (AlgebraicClosure F) k).toMultiplicative =
      z.comp (cocharacterMap F (AlgebraicClosure F) (k ≫ f)).toMultiplicative := by
  refine MonoidHom.ext fun y => ?_
  change z (ofAdd ((toAdd y ≫ (CommGroupScheme.baseChange
    (algebraBaseMap F (AlgebraicClosure F))).map k) ≫ (CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).map f)) =
    z (ofAdd (toAdd y ≫ (CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).map (k ≫ f)))
  rw [Category.assoc, Functor.map_comp]

theorem adelic_comp {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (i : G ⟶ H) (q : H ⟶ J) (x : AdelicGroupPoints F G) :
    AdelicGroupPoints.map F G J (i ≫ q) x =
      AdelicGroupPoints.map F H J q (AdelicGroupPoints.map F G H i x) := by
  simp only [AdelicGroupPoints.map_apply, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

/-- A realization of the comparison cocycle on the torus quotient by
the derived group. The matrix identity uses the dual of the restriction
of the quotient map to a maximal torus. -/
structure Cocenter (h : Hom P Q) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus T.toGrp
  q : C.group.G ⟶ T.toGrp
  quotient : ∃ (J : GroupScheme (Spec (CommRingCat.of F))) (d : J ⟶ C.group.G),
    IsDerivedSubgroup d ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q
  a : Choice F C.group.G
  c : S.W → DualTorus F T
  cocycle : IsContinuousDualCocycle F S.projection.toMonoidHom T c
  realizes : ∀ w, h.ratio w = (C.dualModel C.index).embed a
    ((c w).comp (cocharacterMap F (AlgebraicClosure F)
      (show a.torus ⟶ T from Additive.ofMul (a.inclusion ≫ q))).toMultiplicative)

namespace Cocenter

variable (L : Cocenter h)

/-- Direct parameter convention for the character on the finer group. -/
def character : AdelicGroupPoints F C.group.G →ₜ* ℂˣ :=
  (pair L.T L.c).comp (AdelicGroupPoints.map F C.group.G L.T.toGrp L.q)

theorem automorphic {M : S.WeilModel} (hn : M.Normalized pair)
    (x : RationalGroupPoints F C.group.G) :
    L.character (AdelicGroupPoints.rational F C.group.G x) = 1 := by
  have he : AdelicGroupPoints.map F _ _ L.q (AdelicGroupPoints.rational F C.group.G x) =
      AdelicGroupPoints.rational F L.T.toGrp
        (C.group.G.affinePointsTarget L.q (CommAlgCat.of F F) x) :=
    (DFunLike.congr_fun (AdelicGroupPoints.rational_naturality F C.group.G L.q) x).symm
  exact (congrArg (pair L.T L.c) he).trans (hn.automorphic _ L.torus _ L.cocycle _)

variable {V : CommGroupScheme (Spec (CommRingCat.of F))} {i : V.toGrp ⟶ C.group.G}

/-- Restriction to a central torus agrees with projecting the ratio. -/
theorem projection (hi : IsCentral i)
    (J : CentralDualProjection S.projection.toMonoidHom (C.dualModel C.index) i) (w : S.W) :
    J.map (CentralTwist.value h.cocycle w) =
      (L.c w).comp (cocharacterMap F (AlgebraicClosure F)
        (show V ⟶ L.T from Additive.ofMul (i ≫ L.q))).toMultiplicative := by
  have hred := C.group.reductive
  have := hred.smooth
  have := hred.isAffineHom
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : V.toGrp ⟶ L.a.torus.toGrp, k₀ ≫ L.a.inclusion = i :=
    ⟨_, relativeMaximalTorusCentralFactor_comp hred.isReductive L.a.isMaximal.1.relativeTorus
      L.a.inclusion L.a.isMaximal.2.1 L.a.isMaximal.isFibrewiseMaximalTorus i hi⟩
  let k : V ⟶ L.a.torus := Additive.ofMul k₀
  let f : L.a.torus ⟶ L.T := Additive.ofMul (L.a.inclusion ≫ L.q)
  let z := (L.c w).comp (cocharacterMap F (AlgebraicClosure F) f).toMultiplicative
  have hz : ((C.dualModel C.index).embed L.a z, (1 : S.W)) ∈ C.weilL.group := by
    rw [show (C.dualModel C.index).embed L.a z = h.ratio w from (L.realizes w).symm]
    exact (CentralTwist.value h.cocycle w).property
  have he : CentralTwist.value h.cocycle w = ⟨_, hz⟩ := Subtype.ext (Prod.ext (L.realizes w) rfl)
  have hk : k ≫ f = (show V ⟶ L.T from Additive.ofMul (i ≫ L.q)) :=
    congrArg Additive.ofMul ((Category.assoc k₀ L.a.inclusion L.q).symm.trans
      (congrArg (· ≫ L.q) hk₀))
  rw [he]
  exact (J.torus L.a k hk₀ z hz).trans ((pullback_comp k f (L.c w)).trans (by rw [hk]))

theorem restrict_character {M : S.WeilModel} (hn : M.Normalized pair) (hV : IsTorus V.toGrp)
    (hi : IsCentral i)
    (J : CentralDualProjection S.projection.toMonoidHom (C.dualModel C.index) i)
    (x : AdelicGroupPoints F V.toGrp) :
    pair V (fun w => J.map (CentralTwist.value h.cocycle w)) x =
      L.character (AdelicGroupPoints.map F _ _ i x) := by
  simp only [L.projection hi J]
  refine (hn.natural V L.T hV L.torus (Additive.ofMul (i ≫ L.q)) _ L.cocycle x).trans ?_
  exact congrArg (pair L.T L.c) (adelic_comp i L.q x)

theorem kernel {M : S.WeilModel} (hn : M.Normalized pair) (x : C.toAuxiliary.KernelPoints) :
    C.kernelCharacter.character x =
      L.character (AdelicGroupPoints.map F _ _ (C.extension.globalKernel.embed C.index) x) *
        A.kernelCharacter.character (AdelicGroupPoints.map F _ _
          (CommGroupScheme.groupHom h.kernelMap) x) := by
  refine (h.character_eq hn x).trans ?_
  exact congrArg (· * A.kernelCharacter.character (AdelicGroupPoints.map F _ _
    (CommGroupScheme.groupHom h.kernelMap) x))
    (L.restrict_character hn C.extension.globalKernel.induced.isTorus
      (C.extension.globalKernel.central C.index) P.proj x)

end Cocenter

variable {Z : GlobalCentralTorus S.G}
  {X : C.toAuxiliary.Central Z} {Y : A.toAuxiliary.Central Z}
  {e : Z.Z.toGrp ⟶ S.twist.star.G}
  {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
  {I : X.TorusProjection} {I' : Y.TorusProjection}

set_option maxHeartbeats 700000 in
/-- Continuity and the cocycle law for any parameter realizing the
canonical extension, by taking a quotient of projection cocycles. -/
theorem extension_cocycle {b : S.W → DualTorus F Y.torus.Z}
    (hb : Y.IsExtensionParameter I' J b) :
    IsContinuousDualCocycle F S.projection.toMonoidHom Y.torus.Z b := by
  let f := fun x : D.datum.group => I'.map (A.toAuxiliary.embeddingPoint x) *
    ((J.map ⟨x.1, D.datum.le x.2⟩).comp
      (cocharacterMap F (AlgebraicClosure F) Y.project).toMultiplicative)⁻¹
  apply D.isContinuousDualCocycle_of_factors f b
  · intro x y
    have hj : J.map ⟨(x * y).1, D.datum.le (x * y).2⟩ =
        J.map ⟨x.1, D.datum.le x.2⟩ * dualAct S.projection.toMonoidHom (dualGalois F Z.Z)
          x.1.2 (J.map ⟨y.1, D.datum.le y.2⟩) :=
      J.cocycle ⟨x.1, D.datum.le x.2⟩ ⟨y.1, D.datum.le y.2⟩
    unfold f
    rw [A.toAuxiliary.embeddingPoint_mul, I'.cocycle, A.toAuxiliary.embeddingPoint_snd,
      hj, MonoidHom.mul_comp, dualAct_mul, dualAct_inv, dualAct_comp]
    refine MonoidHom.ext fun m => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · intro y
    have he : (fun x : D.datum.group => (f x (ofAdd y) : ℂ)) = fun x =>
        (I'.map (A.toAuxiliary.embeddingPoint x) (ofAdd y) : ℂ) *
          ((J.map ⟨x.1, D.datum.le x.2⟩
            (ofAdd (cocharacterMap F (AlgebraicClosure F) Y.project y)) : ℂ))⁻¹ := by
      funext x
      simp only [f, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
        Units.val_inv_eq_inv_val]
      rfl
    rw [he]
    exact ((I'.continuous y).comp
      (A.toAuxiliary.continuous.subtype_mk _ : Continuous A.toAuxiliary.embeddingPoint)).mul
      (Continuous.inv₀ ((J.continuous _).comp
        (continuous_subtype_val.subtype_mk fun x : D.datum.group => D.datum.le x.2))
        fun _ => Units.ne_zero _)
  · intro x
    unfold f
    rw [hb x]
    exact mul_inv_cancel_right (G := DualTorus F Y.torus.Z) _ _

/-- Comparison of inverse images of the same central torus, with
compatible dual projections for the standard map. -/
structure CentralMap (h : Hom P Q) (X : C.toAuxiliary.Central Z) (Y : A.toAuxiliary.Central Z)
    (I : X.TorusProjection) (I' : Y.TorusProjection) where
  k : X.torus.Z ⟶ Y.torus.Z
  embed : CommGroupScheme.groupHom k ≫ Y.torus.embed A.index = X.torus.embed C.index ≫ h.map
  project : k ≫ Y.project = X.project
  dual : ∀ x, I.map (h.lmap x) = (I'.map x).comp
    (cocharacterMap F (AlgebraicClosure F) k).toMultiplicative

namespace CentralMap

variable (d : CentralMap h X Y I I') (L : Cocenter h)

set_option maxHeartbeats 700000 in
theorem parameter {a : S.W → DualTorus F X.torus.Z} {b : S.W → DualTorus F Y.torus.Z}
    (ha : X.IsExtensionParameter I J a) (hb : Y.IsExtensionParameter I' J b) :
    a = (fun w => I.map (CentralTwist.value h.cocycle w)) *
      (fun w => (b w).comp (cocharacterMap F (AlgebraicClosure F) d.k).toMultiplicative) := by
  apply ha.unique
  intro x
  change I.map (C.lEmbedding x) = _
  rw [← h.adjusted_embedding, h.adjusted_apply]
  erw [I.cocycle, d.dual, dualAct_one_left]
  have hw : (A.lEmbedding x).1.2 = x.1.2 := A.lies_over x
  have hb' := hb x
  change I'.map (A.lEmbedding x) = _ at hb'
  erw [hw, hb', MonoidHom.mul_comp, pullback_comp d.k Y.project, d.project, Pi.mul_apply, mul_assoc]
  rfl

set_option maxHeartbeats 700000 in
theorem extended {M : S.WeilModel} (hn : M.Normalized pair)
    (hx : X.IsCanonicalExtension pair I J X.extendedCharacter)
    (hy : Y.IsCanonicalExtension pair I' J Y.extendedCharacter)
    (x : AdelicGroupPoints F X.torus.Z.toGrp) :
    X.extendedCharacter.character x =
      L.character (AdelicGroupPoints.map F _ _ (X.torus.embed C.index) x) *
        Y.extendedCharacter.character (AdelicGroupPoints.map F _ _
          (CommGroupScheme.groupHom d.k) x) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  have hbc := extension_cocycle hb
  have hr : IsContinuousDualCocycle F S.projection.toMonoidHom X.torus.Z
      (fun w => I.map (CentralTwist.value h.cocycle w)) := by
    erw [funext (L.projection (X.torus.central C.index) I)]
    exact L.cocycle.pullback (Additive.ofMul (X.torus.embed C.index ≫ L.q))
  rw [hax, hby, d.parameter ha hb, hn.mul _ X.torus.induced.isTorus _ _ hr (hbc.pullback d.k)]
  exact congrArg₂ (· * ·)
    (L.restrict_character hn X.torus.induced.isTorus (X.torus.central C.index) I x)
    (hn.natural _ _ X.torus.induced.isTorus Y.torus.induced.isTorus d.k _ hbc x)

theorem target {M : S.WeilModel} (hn : M.Normalized pair)
    (hx : X.IsCanonicalExtension pair I J X.extendedCharacter)
    (hy : Y.IsCanonicalExtension pair I' J Y.extendedCharacter)
    {ζ : Z.Character} {α : X.torus.Character} {β : Y.torus.Character}
    (hα : X.IsTargetCharacter ζ α) (hβ : Y.IsTargetCharacter ζ β)
    (x : AdelicGroupPoints F X.torus.Z.toGrp) :
    α.character x = L.character (AdelicGroupPoints.map F _ _ (X.torus.embed C.index) x) *
      β.character (AdelicGroupPoints.map F _ _ (CommGroupScheme.groupHom d.k) x) := by
  rw [hα, hβ, d.extended L hn hx hy, mul_assoc, ← d.project]
  exact congrArg (fun z => L.character (AdelicGroupPoints.map F _ _ (X.torus.embed C.index) x) *
    (Y.extendedCharacter.character (AdelicGroupPoints.map F _ _ (CommGroupScheme.groupHom d.k) x)
    * ζ.character z)) (adelic_comp (CommGroupScheme.groupHom d.k)
      (CommGroupScheme.groupHom Y.project) x)

end CentralMap

namespace Cocenter

variable (L : Cocenter h)

/-- On a comparison with trivial ratio use the zero class on the same
cocenter. -/
def trivial (ht : h.ratio = 1) : Cocenter h where
  T := L.T
  torus := L.torus
  q := L.q
  quotient := L.quotient
  a := L.a
  c := 1
  cocycle := by
    refine ⟨fun w w' => ?_, fun _ => continuous_const⟩
    simp only [Pi.one_apply, dualAct_one_right]
    exact (one_mul (M := DualTorus F L.T) _).symm
  realizes w := by
    rw [ht]
    exact (map_one ((C.dualModel C.index).embed L.a)).symm

theorem trivial_character {M : S.WeilModel} (hn : M.Normalized pair) (ht : h.ratio = 1)
    (x : AdelicGroupPoints F C.group.G) : (L.trivial ht).character x = 1 := by
  let y := AdelicGroupPoints.map F _ _ L.q x
  have hc : IsContinuousDualCocycle F S.projection.toMonoidHom L.T 1 := (L.trivial ht).cocycle
  have he := hn.mul L.T L.torus 1 1 hc hc y
  rw [one_mul (M := S.W → DualTorus F L.T)] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

/-- The action on functions before imposing the local test space
conditions. -/
def pull (f : AdelicGroupPoints F A.group.G → ℂ) (x : AdelicGroupPoints F C.group.G) : ℂ :=
  ((L.character x)⁻¹ : ℂˣ).val * f (AdelicGroupPoints.map F _ _ h.map x)

set_option maxHeartbeats 600000 in
theorem pull_central (d : CentralMap h X Y I I') {M : S.WeilModel} (hn : M.Normalized pair)
    (hx : X.IsCanonicalExtension pair I J X.extendedCharacter)
    (hy : Y.IsCanonicalExtension pair I' J Y.extendedCharacter)
    {ζ : Z.Character} {α : X.torus.Character} {β : Y.torus.Character}
    (hα : X.IsTargetCharacter ζ α) (hβ : Y.IsTargetCharacter ζ β)
    (f : AdelicGroupPoints F A.group.G → ℂ)
    (hf : ∀ z y, f (AdelicGroupPoints.map F _ A.group.G (Y.torus.embed A.index) z * y) =
      ((β.character z)⁻¹ : ℂˣ).val * f y)
    (z : AdelicGroupPoints F X.torus.Z.toGrp) (x : AdelicGroupPoints F C.group.G) :
    L.pull f (AdelicGroupPoints.map F _ C.group.G (X.torus.embed C.index) z * x) =
      ((α.character z)⁻¹ : ℂˣ).val * L.pull f x := by
  let kz := AdelicGroupPoints.map F _ _ (CommGroupScheme.groupHom d.k) z
  have he : AdelicGroupPoints.map F _ _ h.map
      (AdelicGroupPoints.map F _ C.group.G (X.torus.embed C.index) z) =
      AdelicGroupPoints.map F _ A.group.G (Y.torus.embed A.index) kz :=
    (adelic_comp (X.torus.embed C.index) h.map z).symm.trans
      ((congrArg (fun g => AdelicGroupPoints.map F _ _ g z) d.embed.symm).trans
        (adelic_comp (CommGroupScheme.groupHom d.k) (Y.torus.embed A.index) z))
  have ht : α.character z = L.character (AdelicGroupPoints.map F _ C.group.G
      (X.torus.embed C.index) z) * β.character kz := d.target L hn hx hy hα hβ z
  unfold pull
  rw [ht, map_mul, map_mul, he, hf kz, mul_inv, mul_inv, Units.val_mul, Units.val_mul]
  exact mul_mul_mul_comm _ _ _ _

variable {k : Hom Q U} {l : Hom P U}

/-- Compatibility of three cocenter presentations with composition. The
last equation gives the product law on the quotient parameters. -/
structure Composite (L : Cocenter h) (N : Cocenter k) (V : Cocenter l) where
  map : l.map = h.map ≫ k.map
  standard : l.lmap = h.lmap.comp k.lmap
  first : V.T ⟶ L.T
  second : V.T ⟶ N.T
  q_first : V.q ≫ CommGroupScheme.groupHom first = L.q
  q_second : V.q ≫ CommGroupScheme.groupHom second = h.map ≫ N.q
  parameter : V.c =
    (fun w => (L.c w).comp (cocharacterMap F (AlgebraicClosure F) first).toMultiplicative) *
      (fun w => (N.c w).comp (cocharacterMap F (AlgebraicClosure F) second).toMultiplicative)

variable {L} {N : Cocenter k} {V : Cocenter l}

theorem Composite.character (d : Composite L N V) {M : S.WeilModel} (hn : M.Normalized pair)
    (x : AdelicGroupPoints F C.group.G) :
    V.character x = L.character x * N.character (AdelicGroupPoints.map F _ _ h.map x) := by
  change pair V.T V.c (AdelicGroupPoints.map F _ _ V.q x) = _
  rw [d.parameter, hn.mul _ V.torus _ _ (L.cocycle.pullback d.first) (N.cocycle.pullback d.second),
    hn.natural _ _ V.torus L.torus d.first _ L.cocycle,
    hn.natural _ _ V.torus N.torus d.second _ N.cocycle]
  change pair L.T L.c (AdelicGroupPoints.map F _ _ (CommGroupScheme.groupHom d.first)
    (AdelicGroupPoints.map F _ _ V.q x)) * pair N.T N.c
      (AdelicGroupPoints.map F _ _ (CommGroupScheme.groupHom d.second)
        (AdelicGroupPoints.map F _ _ V.q x)) = _
  rw [← adelic_comp, ← adelic_comp, d.q_first, d.q_second, adelic_comp]
  rfl

theorem Composite.pull (d : Composite L N V) {M : S.WeilModel} (hn : M.Normalized pair)
    (f : AdelicGroupPoints F B.group.G → ℂ) : V.pull f = L.pull (N.pull f) := by
  funext x
  unfold Cocenter.pull
  rw [d.character hn, d.map, adelic_comp, mul_inv, Units.val_mul, mul_assoc]

end Cocenter

/-- Lifting the central ratio to the dual of the cocenter of a group
with simply connected derived group. -/
def CocenterStatement {F : Type} [Field F] [NumberField F] : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D)
    (pair : GlobalTorusPairingFamily F S.W) (C A : R.QuasiSplitAuxiliary)
    (P : Attached pair C) (Q : Attached pair A) (h : Hom P Q), Nonempty (Cocenter h)


end Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached.Hom
