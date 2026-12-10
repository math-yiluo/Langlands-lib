import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AbelianScheme.PrimeLocalizedEtaleHomDescent
import Langlands.CategoryTheory.Renard.ProgeneratorChange
import Langlands.Shimura.PEL.HarrisKottwitzTameConnectedCech

/-! # Descent of the prime-local order action -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Descent Langlands.Shimura.PEL
open Langlands.Renard.ProgeneratorTransport (endRingEquivOfIso)
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

private theorem canonicalOverlap_onTest {B S T : Scheme.{0}} (q : S ⟶ B) (A : AbelianScheme B)
    (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    pullHom (pullback.lift a b hab) (pullback.lift_fst a b hab) (pullback.lift_snd a b hab)
      (canonicalOverlap q A.toGrp).hom = groupHom (baseChangeSquareIso q q a b hab A).hom := by
  let E := pullbackComparison q b (b ≫ q) rfl A.toGrp
  apply (cancel_mono E.hom).mp
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hl := pullHom_canonicalOverlap_fst q A.toGrp (pullback.lift a b hab) a b
      (pullback.lift_fst a b hab) (pullback.lift_snd a b hab)
    have hr := ConnectedEtaleRationalHomDescent.hom_baseChangeSquareIso_fst q q a b hab A
    simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc, E,
      pullbackComparison_hom_fst]
    change _ = hom (baseChangeSquareIso q q a b hab A).hom ≫
      pullback.fst ((baseChange q).obj A).X.hom b ≫ pullback.fst A.X.hom q
    exact hl.trans hr.symm
  · exact (Over.w (_ ≫ E.hom).hom.hom).trans (Over.w (_ ≫ E.hom).hom.hom).symm

private theorem endomorphism_square {𝒞 : Type*} [Category 𝒞]
    {A B X Y : 𝒞} (k : A ≅ X) (l : B ≅ Y) {d : A ⟶ B} {e : X ⟶ Y}
    {f : A ⟶ A} {g : B ⟶ B} {u : X ⟶ X} {v : Y ⟶ Y}
    (hk : f ≫ k.hom = k.hom ≫ u) (hl : g ≫ l.hom = l.hom ≫ v)
    (hd : k.hom ≫ e = d ≫ l.hom) (he : u ≫ e = e ≫ v) : f ≫ d = d ≫ g := by
  apply (cancel_mono l.hom).mp
  calc
    (f ≫ d) ≫ l.hom = (f ≫ k.hom) ≫ e := by simp only [Category.assoc, hd]
    _ = k.hom ≫ e ≫ v := by rw [hk, Category.assoc, he]
    _ = (k.hom ≫ e) ≫ v := (Category.assoc _ _ _).symm
    _ = (d ≫ g) ≫ l.hom := by rw [hd, Category.assoc, ← hl, ← Category.assoc]

private theorem compP_eq_comp {p : ℕ} [Fact p.Prime] {T : Scheme.{0}}
    {A B C : AbelianScheme T} (f : HomP p A B) (g : HomP p B C) :
    @CategoryStruct.comp (PrimeToPCategory p T) _
      (CoefficientExtension.of A) (CoefficientExtension.of B) (CoefficientExtension.of C) f g =
        compP p A B C f g := rfl

section SingleCover

variable {p : ℕ} [Fact p.Prime] {B S : Scheme.{0}} (q : S ⟶ B) [Etale q] [Surjective q]

omit [Etale q] in
private theorem singleCover_surj (y : B) : ∃ (_ : PUnit.{1}) (z : S), q z = y := by
  obtain ⟨z, hz⟩ := Surjective.surj (f := q) y
  exact ⟨PUnit.unit, z, hz⟩

/-- Pullback along the surjective étale morphism detects equality of prime-local maps. -/
theorem eq_of_baseChangeHomP_eq {A₁ A₂ : AbelianScheme B} {f g : HomP p A₁ A₂}
    (hfg : baseChangeHomP p q f = baseChangeHomP p q g) : f = g := by
  let 𝒰 : Scheme.Cover.{0} (Scheme.precoverage @Etale) B :=
    Scheme.Cover.mkOfCovers (P := @Etale) PUnit.{1} (fun _ => S) (fun _ => q) (singleCover_surj q)
      (fun _ => ‹Etale q›)
  refine eq_of_baseChangeHomP_family_eq (p := p) (f := f) (g := g) 𝒰 ?_
  intro i
  dsimp only [𝒰, Scheme.Cover.mkOfCovers]
  with_reducible_and_instances exact hfg

private theorem exists_descendedAction [IsLocallyNoetherian S] {A : AbelianScheme B}
    {O : Type} [Ring O] [Algebra (PrimeLocalIntegers p) O]
    (β : O →ₐ[PrimeLocalIntegers p] EndP p ((baseChange q).obj A))
    (hb : ∀ r : O, PrimeLocalizedEtaleHomCompatible (fun _ : PUnit.{1} => q) (fun _ => (β r).asHom)) :
    ∃ α : O →ₐ[PrimeLocalIntegers p] EndP p A, (baseChangeEndP p q A).comp α = β := by
  let lift (r : O) : EndP p A := End.of
    (descendPrimeLocalizedEtaleHom (fun _ => q) (fun _ => ‹Etale q›)
      (singleCover_surj q) (fun _ => (β r).asHom) (hb r))
  let F := baseChangeEndP p q A
  have ha (r : O) : F (lift r) = β r := by
    apply End.ext
    exact baseChangeHomP_descendPrimeLocalizedEtaleHom (fun _ => q) (fun _ => inferInstance)
      (singleCover_surj q) (fun _ => (β r).asHom) (hb r) PUnit.unit
  have hi : Function.Injective F := by
    intro f g hfg
    apply End.ext
    exact eq_of_baseChangeHomP_eq q (congrArg End.asHom hfg)
  let α : O →ₐ[PrimeLocalIntegers p] EndP p A :=
    { toFun := lift
      map_zero' := hi (by rw [ha, map_zero, map_zero])
      map_one' := hi (by rw [ha, map_one, map_one])
      map_add' := fun r s => hi (by rw [map_add, ha, ha, ha, map_add])
      map_mul' := fun r s => hi (by rw [map_mul, ha, ha, ha, map_mul])
      commutes' := fun r => hi ((ha _).trans ((β.commutes r).trans (F.commutes r).symm)) }
  refine ⟨α, AlgHom.ext fun r => ?_⟩
  exact ha r

end SingleCover

namespace TameInvariantModel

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
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {B S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {u : B ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {W : TameLevel D p}
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}
    {q : S ⟶ B} (hq : q ≫ u = s)
    (M : TameInvariantModel x) (hcov : x.ConnectedOverlapCompatible hq)
    (hW : TameLevelSufficientlySmall D p W)
    {A₀ : AbelianScheme B} (e : (baseChange q).obj A₀ ≅ M.abelian)

local notation "loc" B:arg => (CoefficientExtension.of B : PrimeToPCategory p _)

set_option allowUnsafeReducibility true in
attribute [local reducible] primeToPBaseChange CoefficientExtension.lift CoefficientExtension.inclusion

/-- The descended abelian scheme is identified with the given one up to prime-to-`p`
isogeny over the cover. -/
def comparisonIso : loc ((baseChange q).obj A₀) ≅ loc x.tuple.abelian :=
  (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso e ≪≫ M.iso

/-- Conjugate the order action by the comparison on the cover. -/
def coverOrderAction : Dat.order →ₐ[PrimeLocalIntegers p] EndP p ((baseChange q).obj A₀) where
  __ := (endRingEquivOfIso (M.comparisonIso e).symm).toRingHom.comp x.tuple.action.toRingHom
  commutes' r := by
    apply End.ext
    let k := M.comparisonIso e
    change (k.symm.conj (x.tuple.action (algebraMap (PrimeLocalIntegers p) Dat.order r))).asHom = _
    rw [AlgHom.commutes, Iso.conj_apply_asHom, endP_algebraMap, endP_algebraMap]
    have hscalar (Y : AbelianScheme S) :
        (r ⊗ₜ[ℤ] 𝟙 Y : HomP p Y Y) = r • idP p Y := by
      change _ = (r * 1) ⊗ₜ[ℤ] 𝟙 Y
      rw [mul_one]
    change compP p _ _ _ k.hom
      (compP p _ _ _ (r ⊗ₜ[ℤ] 𝟙 x.tuple.abelian) k.inv) =
        r ⊗ₜ[ℤ] 𝟙 ((baseChange q).obj A₀)
    rw [← compP_assoc, hscalar, hscalar, map_smul, compP_idP, map_smul, LinearMap.smul_apply]
    change r • (k.hom ≫ k.inv) = r • (𝟙 _)
    rw [Iso.hom_inv_id]

/-- The order action on the cover intertwines the comparison with the given action. -/
theorem coverOrderAction_intertwines (r : Dat.order) :
    compP p _ _ _ (M.coverOrderAction e r).asHom (M.comparisonIso e).hom =
      compP p _ _ _ (M.comparisonIso e).hom (x.tuple.action r).asHom := by
  let k := M.comparisonIso e
  change (k.symm.conj (x.tuple.action r)).asHom ≫ k.hom = k.hom ≫ (x.tuple.action r).asHom
  simp only [Iso.conj_apply_asHom, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

variable [Etale q]
    (he : Compatible (canonicalDatum q A₀.toGrp) (M.connectedTestIsos hq hcov hW).datum
      (groupHom e.hom))

include he in
private theorem actual_comparison_onTest {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T]
    (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    (baseChange a).map e.hom ≫ (M.actualOverlapIso hq hcov a b hab).hom =
      (baseChangeSquareIso q q a b hab A₀).hom ≫ (baseChange b).map e.hom := by
  let z := pullback.lift a b hab
  let ha : z ≫ fst q = a := pullback.lift_fst _ _ _
  let hb : z ≫ snd q = b := pullback.lift_snd _ _ _
  let F := M.connectedTestIsos hq hcov hW
  have h : (GroupScheme.baseChange (fst q)).map (groupHom e.hom) ≫ F.overlap.hom =
      (canonicalOverlap q A₀.toGrp).hom ≫ (GroupScheme.baseChange (snd q)).map (groupHom e.hom) := he
  have h' := congrArg (pullHom z ha hb) h
  have hF := congrArg Iso.hom (F.overlap_onTest z ha hb hab)
  change pullHom z ha hb F.overlap.hom = groupHom (M.actualOverlapIso hq hcov a b hab).hom at hF
  rw [pullHom_comp z ha ha hb, pullHom_comp z ha hb hb, pullHom_map, pullHom_map, hF,
    canonicalOverlap_onTest q A₀ a b hab] at h'
  exact Additive.toMul.injective h'

include he in
/-- The prime-local comparison identifies the two pullbacks from the base on each
connected test with the overlap isomorphism of tuples. -/
theorem comparisonIso_onTest {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T]
    (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    compP p _ _ _ (baseChangeHomP p a (M.comparisonIso e).hom)
      (overlapHom hq hcov a b hab) =
    compP p _ _ _ (homToHomP p (baseChangeSquareIso q q a b hab A₀).hom)
      (baseChangeHomP p b (M.comparisonIso e).hom) := by
  have hk : (M.comparisonIso e).hom = compP p _ _ _ (homToHomP p e.hom) M.iso.hom := rfl
  have hs := congrArg (homToHomP p) (M.actual_comparison_onTest hq hcov hW e he a b hab)
  rw [← compP_homToHomP, ← compP_homToHomP] at hs
  rw [hk, baseChangeHomP_compP, baseChangeHomP_compP, baseChangeHomP_homToHomP,
    baseChangeHomP_homToHomP, compP_assoc, ← M.actualOverlapIso_hom hq hcov a b hab,
    ← compP_assoc, hs, compP_assoc]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
include he in
private theorem coverOrderAction_compatible (r : Dat.order) {T : Scheme.{0}}
    [IsLocallyNoetherian T] [ConnectedSpace T]
    (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    compP p _ _ _ (baseChangeHomP p a (M.coverOrderAction e r).asHom)
      (homToHomP p (baseChangeSquareIso q q a b hab A₀).hom) =
    compP p _ _ _ (homToHomP p (baseChangeSquareIso q q a b hab A₀).hom)
      (baseChangeHomP p b (M.coverOrderAction e r).asHom) := by
  let Q := (baseChange q).obj A₀
  let X := x.tuple.abelian
  let k₀ : loc Q ≅ loc X := M.comparisonIso e
  let f₀ := (M.coverOrderAction e r).asHom
  let g₀ := (x.tuple.action r).asHom
  let F (t : T ⟶ S) := primeToPBaseChange p t
  let k (t : T ⟶ S) : (F t).obj (loc Q) ≅ (F t).obj (loc X) := (F t).mapIso k₀
  let f (t : T ⟶ S) := (F t).map (X := loc Q) (Y := loc Q) f₀
  let g (t : T ⟶ S) := (F t).map (X := loc X) (Y := loc X) g₀
  let d : (F a).obj (loc Q) ⟶ (F b).obj (loc Q) :=
    homToHomP p (baseChangeSquareIso q q a b hab A₀).hom
  let j : (F a).obj (loc X) ⟶ (F b).obj (loc X) := overlapHom hq hcov a b hab
  have h₀ : f₀ ≫ k₀.hom = k₀.hom ≫ g₀ := M.coverOrderAction_intertwines e r
  have hact (t : T ⟶ S) : f t ≫ (k t).hom = (k t).hom ≫ g t :=
    ((F t).map_comp f₀ k₀.hom).symm.trans
      ((congrArg (fun z : loc Q ⟶ loc X => (F t).map z) h₀).trans ((F t).map_comp k₀.hom g₀))
  have hd := M.comparisonIso_onTest hq hcov hW e he a b hab
  have hj := overlapHom_intertwines hq hcov a b hab r
  have hkl : (k a).hom ≫ j = d ≫ (k b).hom := by
    dsimp only [k, k₀, F, Functor.mapIso_hom, primeToPBaseChange, CoefficientExtension.lift, j, d,
      Functor.comp_obj, Q, X]
    dsimp only [baseChangeHomP] at hd
    simp only [← compP_eq_comp] at hd
    with_reducible_and_instances exact hd
  have hgab : g a ≫ j = j ≫ g b := by
    dsimp only [g, g₀, F, primeToPBaseChange, CoefficientExtension.lift, j,
      Functor.comp_obj, X]
    dsimp only [baseChangeHomP] at hj
    simp only [← compP_eq_comp] at hj
    with_reducible_and_instances exact hj
  have hr : f a ≫ d = d ≫ f b := by
    with_reducible_and_instances
      exact @endomorphism_square (PrimeToPCategory p T) _ ((F a).obj (loc Q)) ((F b).obj (loc Q))
        ((F a).obj (loc X)) ((F b).obj (loc X)) (k a) (k b) d j (f a) (f b) (g a) (g b)
        (hact a) (hact b) hkl hgab
  simp only [← compP_eq_comp]
  dsimp only [f, f₀, F, d, baseChangeHomP, primeToPBaseChange, CoefficientExtension.lift,
    Functor.comp_obj, Q] at hr ⊢
  with_reducible_and_instances exact hr

variable [Surjective q]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
include he in
/-- The prime-local order action descends, as witnessed by the comparison with the
original action on the cover. -/
theorem exists_descendedOrderAction :
    ∃ α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p A₀,
      (baseChangeEndP p q A₀).comp α = M.coverOrderAction e := by
  refine exists_descendedAction (p := p) (A := A₀) (O := Dat.order) q (M.coverOrderAction e) ?_
  dsimp only [PrimeLocalizedEtaleHomCompatible]
  intro r i j T _ _ a b hab
  have hh := M.coverOrderAction_compatible hq hcov hW e he r a b hab
  with_reducible_and_instances exact hh

end TameInvariantModel

#print axioms canonicalOverlap_onTest
#print axioms endomorphism_square
#print axioms compP_eq_comp
#print axioms TameInvariantModel.coverOrderAction_intertwines
#print axioms TameInvariantModel.actual_comparison_onTest
#print axioms TameInvariantModel.comparisonIso_onTest
#print axioms TameInvariantModel.coverOrderAction_compatible
#print axioms singleCover_surj
#print axioms eq_of_baseChangeHomP_eq
#print axioms exists_descendedAction
#print axioms TameInvariantModel.exists_descendedOrderAction

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
