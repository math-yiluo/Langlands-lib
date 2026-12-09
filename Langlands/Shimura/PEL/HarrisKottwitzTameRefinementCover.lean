import Langlands.Shimura.PEL.HarrisKottwitzTameRefinementFibres
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof
import Langlands.AlgebraicGeometry.FiniteEtale.TestFixedFiberEquivalence

/-! # The finite étale cover of tame refinements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped FintypeCatDiscrete

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p} {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    (η : X.AwayLevel hAway compatibility W) (f : U ⟶ W)

/-- Level structures on the fixed tuple with specified coarse level. -/
abbrev AwayLevelRefinements :=
  {ξ : X.AwayLevel hAway compatibility U // ξ.translate f = η}

/-- A finite étale cover with its fibres identified, compatibly with paths, with
the refinements of `η` on the fixed tuple `X`. -/
structure TameRefinementCover where
  cover : Cover S
  fibreEquiv (a : HarrisGeometricPoint S) : Fiber a.hom cover ≃ TameRefinementFibre η f a
  fibreEquiv_path {a b : HarrisGeometricPoint S}
      (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
      (x : Fiber a.hom cover) :
    fibreEquiv b (γ.hom.app cover x) =
      TameRefinementFibre.transport η f a γ (fibreEquiv a x)

namespace TameRefinementCover

private def choosePath [ConnectedSpace S] (a b : HarrisGeometricPoint S) :
    fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers :=
  Classical.choice (geometricPathExists a.hom b.hom a.finiteFibers b.finiteFibers)

private def alongPath {a b : HarrisGeometricPoint S} {Y : Cover S}
    (e : Fiber a.hom Y ≃ TameRefinementFibre η f a)
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers) :
    Fiber b.hom Y ≃ TameRefinementFibre η f b :=
  let ev : Fiber a.hom Y ≃ Fiber b.hom Y := FintypeCat.equivEquivIso.symm (γ.app Y)
  (ev.symm.trans e).trans
    { toFun := TameRefinementFibre.transport η f a γ
      invFun := TameRefinementFibre.transport η f b γ.symm
      left_inv := fun q => by rw [← TameRefinementFibre.transport_trans]; simp
      right_inv := fun q => by rw [← TameRefinementFibre.transport_trans]; simp }

/-- On a connected locally Noetherian base, realize the finite continuous action
by the geometric finite étale equivalence, then transport its identification
to every geometric point. -/
def ofLevel [ConnectedSpace S] : TameRefinementCover η f := by
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  let Γ := FundamentalGroup a.hom a.finiteFibers
  let Q := TameRefinementFibre η f a
  letI : Fintype Q := Fintype.ofFinite Q
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  let : ContinuousSMul Γ Q := TameRefinementFibre.continuousSMul_discrete η f a
  let B : ContAction FintypeCat.{0} Γ :=
    ⟨Action.FintypeCat.ofMulAction Γ (FintypeCat.of Q), inferInstanceAs (ContinuousSMul Γ Q)⟩
  let F := continuousActionFunctor a.hom a.finiteFibers
  let : F.IsEquivalence := geometricContinuousActionEquivalence a.hom a.finiteFibers
  let Y := F.objPreimage B
  let i := F.objObjPreimageIso B
  let e : Fiber a.hom Y ≃ Q := FintypeCat.equivEquivIso.symm
    ((forget₂ (ContAction FintypeCat Γ) FintypeCat).mapIso i)
  have he (g : Γ) (x : Fiber a.hom Y) : e (g • x) = g • e x :=
    ConcreteCategory.congr_hom (i.hom.hom.comm g) x
  let β (b : HarrisGeometricPoint S) := choosePath a b
  refine ⟨Y, fun b => alongPath η f e (β b), ?_⟩
  intro b c γ x
  let g : Γ := Aut.of ((β b ≪≫ γ) ≪≫ (β c).symm)
  have hg : (β c).inv.app Y (γ.hom.app Y x) = g • ((β b).inv.app Y x) := by
    change _ = g.asIso.hom.app Y ((β b).inv.app Y x)
    simp [g]
  change TameRefinementFibre.transport η f a (β c)
      (e ((β c).inv.app Y (γ.hom.app Y x))) =
    TameRefinementFibre.transport η f b γ
      (TameRefinementFibre.transport η f a (β b) (e ((β b).inv.app Y x)))
  rw [hg, he]
  change TameRefinementFibre.transport η f a (β c)
      (TameRefinementFibre.transport η f a g.asIso (e ((β b).inv.app Y x))) = _
  rw [← TameRefinementFibre.transport_trans, ← TameRefinementFibre.transport_trans]
  have hγ : g.asIso ≪≫ β c = β b ≪≫ γ := by simp [g]
  rw [hγ]

variable {T : Scheme.{0}} [IsLocallyNoetherian T]
    {t : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (b : T ⟶ S) (hb : b ≫ s = t)

private def pullbackFibreEquiv (a : HarrisGeometricPoint T) :
    TameRefinementFibre η f (a.comp b) ≃
      TameRefinementFibre (η.pullbackOver b hb) f a := by
  let e := X.awayTateComparison b hb a
  have hl : (e : _ → _) ∘ e.symm = id := funext e.apply_symm_apply
  have hr : (e.symm : _ → _) ∘ e = id := funext e.symm_apply_apply
  refine
    { toFun := fun q => ⟨TameOrbit.postcomp e.symm q.val, ?_⟩
      invFun := fun q => ⟨TameOrbit.postcomp e q.val, ?_⟩
      left_inv := fun q => Subtype.ext (by
        change TameOrbit.postcomp e (TameOrbit.postcomp e.symm q.val) = q.val
        rw [TameOrbit.postcomp_comp, hl, TameOrbit.postcomp_id])
      right_inv := fun q => Subtype.ext (by
        change TameOrbit.postcomp e.symm (TameOrbit.postcomp e q.val) = q.val
        rw [TameOrbit.postcomp_comp, hr, TameOrbit.postcomp_id]) }
  · rw [← TameOrbit.postcomp_translate, q.property]
    rfl
  · rw [← TameOrbit.postcomp_translate, q.property]
    change TameOrbit.postcomp e (TameOrbit.postcomp e.symm (η.orbit (a.comp b))) = _
    rw [TameOrbit.postcomp_comp, hl, TameOrbit.postcomp_id]

private theorem pullbackFibreEquiv_path {a a' : HarrisGeometricPoint T}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (q : TameRefinementFibre η f (a.comp b)) :
    pullbackFibreEquiv η f b hb a' (TameRefinementFibre.transport η f (a.comp b)
      (pathPushforward b (a.comp b).finiteFibers (a'.comp b).finiteFibers γ) q) =
    TameRefinementFibre.transport (η.pullbackOver b hb) f a γ
      (pullbackFibreEquiv η f b hb a q) := by
  apply Subtype.ext
  change TameOrbit.postcomp (X.awayTateComparison b hb a').symm
      (TameOrbit.postcomp (X.awayPath _) q.val) =
    TameOrbit.postcomp ((X.pullbackOver b hb).awayPath γ)
      (TameOrbit.postcomp (X.awayTateComparison b hb a).symm q.val)
  rw [TameOrbit.postcomp_comp, TameOrbit.postcomp_comp, awayPath_pullback]

variable {η f} (R : TameRefinementCover η f)

private def testPoint (a : HarrisGeometricPoint T) (k : Over.mk b ⟶ R.cover.obj) :
    TameRefinementFibre (η.pullbackOver b hb) f a :=
  pullbackFibreEquiv η f b hb a (R.fibreEquiv (a.comp b) (testFiberPoint b a.hom k))

private theorem testPoint_transport {a a' : HarrisGeometricPoint T}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (k : Over.mk b ⟶ R.cover.obj) :
    TameRefinementFibre.transport (η.pullbackOver b hb) f a γ (R.testPoint b hb a k) =
      R.testPoint b hb a' k := by
  let γ' := pathPushforward b (a.comp b).finiteFibers (a'.comp b).finiteFibers γ
  let x : Fiber (a.comp b).hom R.cover := testFiberPoint b a.hom k
  have htest := pathPushforward_testFiberPoint b
    (a.comp b).finiteFibers (a'.comp b).finiteFibers γ k
  have he := R.fibreEquiv_path (a := a.comp b) (b := a'.comp b) γ' x
  exact (pullbackFibreEquiv_path η f b hb γ (R.fibreEquiv (a.comp b) x)).symm.trans
    (congrArg (pullbackFibreEquiv η f b hb a')
      (he.symm.trans (congrArg (R.fibreEquiv (a'.comp b)) htest)))

/-- A lift to the finite étale cover determines a compatible fine level on the
pulled-back tuple. -/
def homRefinement (k : Over.mk b ⟶ R.cover.obj) :
    AwayLevelRefinements (η.pullbackOver b hb) f :=
  ⟨{ orbit a := (R.testPoint b hb a k).val
     represented a := TameRefinementFibre.represented _ _ _ (R.testPoint b hb a k)
     transport γ := congrArg Subtype.val (R.testPoint_transport b hb γ k) },
    AwayLevel.ext_orbit (fun a => (R.testPoint b hb a k).property)⟩

/-- The pulled-back tuple equipped with the refinement given by a lift. -/
def homTuple (k : Over.mk b ⟶ R.cover.obj) :
    WithAwayLevel (Dat := Dat) (P := P) (s := t) hAway compatibility U :=
  ⟨X.pullbackOver b hb, (R.homRefinement b hb k).val⟩

theorem homTuple_translate (k : Over.mk b ⟶ R.cover.obj) :
    (R.homTuple b hb k).translate f =
      (WithAwayLevel.mk X η).pullbackOver b hb := by
  change WithAwayLevel.mk (X.pullbackOver b hb) ((R.homRefinement b hb k).val.translate f) =
    WithAwayLevel.mk (X.pullbackOver b hb) (η.pullbackOver b hb)
  exact congrArg (WithAwayLevel.mk (X.pullbackOver b hb)) (R.homRefinement b hb k).property

/-- Compose a lift of a test scheme to the refinement cover with a map of tests. -/
def compLift {B : Scheme.{0}} (c : B ⟶ T) (k : Over.mk b ⟶ R.cover.obj) :
    Over.mk (c ≫ b) ⟶ R.cover.obj :=
  Over.homMk (c ≫ k.left) ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) (Over.w k)))

private theorem fibreEquiv_testRestrict {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {v w : Spec (CommRingCat.of Ω) ⟶ S} (e : v = w)
    (r : Over.mk w ⟶ Over.mk v) (hr : r.left = 𝟙 _)
    {x : Fiber v R.cover} {y : Fiber w R.cover} (hxy : x.left = y.left) :
    TameOrbit.postcomp (Tate.rationalTestRestrict X.abelian (fun m => m.Coprime p) r)
      (R.fibreEquiv ⟨Ω, v⟩ x).val = (R.fibreEquiv ⟨Ω, w⟩ y).val := by
  subst w
  have hr' : r = 𝟙 (Over.mk v) := Over.OverMorphism.ext hr
  have hxy' : x = y := Over.OverMorphism.ext hxy
  have hmap : Tate.rationalTestRestrict X.abelian (fun m => m.Coprime p) (𝟙 (Over.mk v)) =
      LinearMap.id := GroupScheme.Tate.rationalTestRestrict_id X.abelian.toGrp _
  rw [hr', hxy', hmap]
  exact TameOrbit.postcomp_id _

/-- The actual comparison for successive base change carries the refinement of
the composite lift to the pullback of the refinement of the original lift. -/
def homTupleCompIso {B : Scheme.{0}} [IsLocallyNoetherian B]
    {u : B ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (c : B ⟶ T) (hc : c ≫ t = u) (k : Over.mk b ⟶ R.cover.obj) :
    WithAwayLevel.Iso
      (R.homTuple (c ≫ b)
        ((Category.assoc c b s).trans ((congrArg (fun q => c ≫ q) hb).trans hc))
        (R.compLift b c k))
      ((R.homTuple b hb k).pullbackOver c hc) where
  tupleIso := HarrisKottwitzPrimeLocalTuple.pullbackCompIso X b c hb hc
  orbit_eq a := by
    let hd := (Category.assoc c b s).trans ((congrArg (fun q => c ≫ q) hb).trans hc)
    let d := X.awayTateComparison (c ≫ b) hd a
    let l := X.awayTateComparison b hb (a.comp c)
    let j := (X.pullbackOver b hb).awayTateComparison c hc a
    let r := (Over.mapComp c b).inv.app (Over.mk a.hom)
    let orders := fun m : ℕ => m.Coprime p
    let m : X.AwayTate (a.comp (c ≫ b)) →ₗ[ℚ] X.AwayTate ((a.comp c).comp b) :=
      Tate.rationalTestRestrict X.abelian orders r
    let e := HarrisKottwitzPrimeLocalTuple.pullbackCompIso X b c hb hc
    let x := testFiberPoint (c ≫ b) a.hom (R.compLift b c k)
    let y := testFiberPoint b (a.comp c).hom k
    change TameOrbit.postcomp (e.awayMap a)
      (TameOrbit.postcomp d.symm (R.fibreEquiv (a.comp (c ≫ b)) x).val) =
        TameOrbit.postcomp j.symm
          (TameOrbit.postcomp l.symm (R.fibreEquiv ((a.comp c).comp b) y).val)
    have he : e.awayMap a ∘ d.symm = j.symm ∘ l.symm ∘ m := by
      funext v
      apply j.injective
      apply l.injective
      simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
      let Ebc := AbelianScheme.baseChangeCompIso b c X.abelian
      let v' := d.symm v
      let v'' := Tate.rationalMap (Over.mk a.hom) orders Ebc.hom v'
      have hi := GroupScheme.Tate.rationalBaseChange_base_comp X.abelian.toGrp b c
        (Over.mk a.hom) orders v''
      change l (j v'') = m (d (Tate.rationalMap (Over.mk a.hom) orders Ebc.inv v'')) at hi
      have hv : Tate.rationalMap (Over.mk a.hom) orders Ebc.inv v'' = v' := by
        change ((Tate.rationalMap (Over.mk a.hom) orders Ebc.inv).comp
          (Tate.rationalMap (Over.mk a.hom) orders Ebc.hom)) v' = _
        rw [← Tate.rationalMap_comp, Ebc.hom_inv_id, Tate.rationalMap_id]
        rfl
      rw [hv] at hi
      change l (j (Tate.rationalHomMap (Over.mk a.hom) orders
        (homPToHom0 p _ _ (homToHomP p Ebc.hom)) v')) = m v
      rw [homPToHom0_homToHomP, homToHom0_apply, Tate.rationalHomMap_tmul, one_smul]
      exact hi.trans (congrArg m (d.apply_symm_apply v))
    rw [TameOrbit.postcomp_comp, he, ← TameOrbit.postcomp_comp (l.symm ∘ m) j.symm,
      ← TameOrbit.postcomp_comp m l.symm]
    have hxy : x.left = y.left := (Category.assoc a.hom c k.left).symm
    exact congrArg (fun q => TameOrbit.postcomp j.symm (TameOrbit.postcomp l.symm q))
      (R.fibreEquiv_testRestrict (Category.assoc a.hom c b).symm r rfl hxy)

variable [ConnectedSpace T]

private def fixedFiberEquiv (a : HarrisGeometricPoint T) :
    (Over.mk b ⟶ R.cover.obj) ≃ {x : Fiber (a.comp b).hom R.cover //
      ∀ g : FundamentalGroup a.hom a.finiteFibers,
        fundamentalGroupMap b a.hom (a.comp b).hom rfl a.finiteFibers
          (a.comp b).finiteFibers g • x = x} :=
  testHomFixedFiberEquiv b a.hom (a.comp b).hom rfl a.finiteFibers
    (a.comp b).finiteFibers R.cover

private theorem fixedFiberEquiv_val (a : HarrisGeometricPoint T)
    (k : Over.mk b ⟶ R.cover.obj) :
    (R.fixedFiberEquiv b a k).val = testFiberPoint b a.hom k :=
  Over.OverMorphism.ext (testHomFixedFiberEquiv_apply b a.hom (a.comp b).hom rfl
    a.finiteFibers (a.comp b).finiteFibers R.cover k)

/-- Lifts of a connected test scheme to the finite étale cover are exactly the
compatible refinements of the pulled-back level. -/
def testHomEquiv : (Over.mk b ⟶ R.cover.obj) ≃ AwayLevelRefinements (η.pullbackOver b hb) f :=
  Equiv.ofBijective (R.homRefinement b hb) (by
    let a : HarrisGeometricPoint T := Classical.arbitrary _
    constructor
    · intro k l hkl
      apply (R.fixedFiberEquiv b a).injective
      apply Subtype.ext
      rw [R.fixedFiberEquiv_val, R.fixedFiberEquiv_val]
      apply (R.fibreEquiv (a.comp b)).injective
      apply (pullbackFibreEquiv η f b hb a).injective
      apply Subtype.ext
      exact congrArg (fun q : AwayLevelRefinements (η.pullbackOver b hb) f =>
        q.val.orbit a) hkl
    · intro ξ
      let q : TameRefinementFibre (η.pullbackOver b hb) f a :=
        ⟨ξ.val.orbit a, congrArg (fun level => level.orbit a) ξ.property⟩
      let e := pullbackFibreEquiv η f b hb a
      let x := (R.fibreEquiv (a.comp b)).symm (e.symm q)
      have hx (g : FundamentalGroup a.hom a.finiteFibers) :
          fundamentalGroupMap b a.hom (a.comp b).hom rfl a.finiteFibers
            (a.comp b).finiteFibers g • x = x := by
        apply (R.fibreEquiv (a.comp b)).injective
        have hpath := R.fibreEquiv_path
          (pathPushforward b (a.comp b).finiteFibers (a.comp b).finiteFibers g.asIso) x
        have hact : R.fibreEquiv (a.comp b) x = e.symm q := Equiv.apply_symm_apply _ _
        rw [pathPushforward_aut] at hpath
        change R.fibreEquiv (a.comp b) (fundamentalGroupMap b a.hom (a.comp b).hom rfl
          a.finiteFibers (a.comp b).finiteFibers g • x) = _ at hpath
        rw [hpath, hact]
        apply e.injective
        change pullbackFibreEquiv η f b hb a (TameRefinementFibre.transport η f (a.comp b)
          (pathPushforward b (a.comp b).finiteFibers (a.comp b).finiteFibers g.asIso)
          (e.symm q)) = e (e.symm q)
        rw [pullbackFibreEquiv_path]
        simpa only [e, Equiv.apply_symm_apply] using Subtype.ext (ξ.val.transport g.asIso)
      let k := (R.fixedFiberEquiv b a).symm ⟨x, hx⟩
      have hk : testFiberPoint b a.hom k = x := by
        rw [← R.fixedFiberEquiv_val, Equiv.apply_symm_apply]
      have horbit : (R.homRefinement b hb k).val.orbit a = ξ.val.orbit a := by
        change (pullbackFibreEquiv η f b hb a (R.fibreEquiv (a.comp b)
          (testFiberPoint b a.hom k))).val = q.val
        rw [hk]
        exact congrArg Subtype.val ((congrArg e (Equiv.apply_symm_apply _ _)).trans
          (e.apply_symm_apply q))
      refine ⟨k, Subtype.ext (AwayLevel.ext_orbit (fun a' => ?_))⟩
      let γ := choosePath a a'
      rw [← (R.homRefinement b hb k).val.transport γ, ← ξ.val.transport γ, horbit])

end TameRefinementCover

namespace WithAwayLevel

variable {η f}
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}
    {y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U}

private def Iso.refinementFibre (e : Iso (y.translate f) x) (a : HarrisGeometricPoint S) :
    TameRefinementFibre x.level f a :=
  ⟨TameOrbit.postcomp (e.tupleIso.awayMap a) (y.level.orbit a), by
    rw [← TameOrbit.postcomp_translate]
    exact e.orbit_eq a⟩

/-- A specified coarse isomorphism carries the fine level to a refinement on
the target tuple. -/
def Iso.moveRefinement (e : Iso (y.translate f) x) : AwayLevelRefinements x.level f :=
  ⟨{ orbit a := (e.refinementFibre a).val
     represented a := TameRefinementFibre.represented _ _ _ (e.refinementFibre a)
     transport {a a'} γ := by
       change TameOrbit.postcomp (x.tuple.awayPath γ)
         (TameOrbit.postcomp (e.tupleIso.awayMap a) (y.level.orbit a)) =
           TameOrbit.postcomp (e.tupleIso.awayMap a') (y.level.orbit a')
       have hn : x.tuple.awayPath γ ∘ e.tupleIso.awayMap a =
           e.tupleIso.awayMap a' ∘ y.tuple.awayPath γ := by
         funext v
         exact Tate.rationalTransport_homMap torsionFiniteEtale (fun m => m.Coprime p)
           (awayIndex_isUnit s) (homPToHom0 p _ _ e.tupleIso.iso.hom) γ v
       rw [TameOrbit.postcomp_comp, hn, ← TameOrbit.postcomp_comp, y.level.transport] },
    AwayLevel.ext_orbit (fun a => (e.refinementFibre a).property)⟩

/-- The specified coarse isomorphism is an isomorphism at the transported fine
level. -/
def Iso.moveRefinementIso (e : Iso (y.translate f) x) :
    Iso y ⟨x.tuple, e.moveRefinement.val⟩ where
  tupleIso := e.tupleIso
  orbit_eq _ := rfl

end WithAwayLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
