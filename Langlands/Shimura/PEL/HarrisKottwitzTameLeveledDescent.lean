import Langlands.Shimura.PEL.HarrisKottwitzTameLevelDescent
import Langlands.Shimura.PEL.HarrisKottwitzTameTupleDescent

/-! # Descent of tame leveled prime-local tuples -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    [IsLocallyNoetherian B] [IsFinite q] [Etale q]
    {Y : HarrisKottwitzPrimeLocalTuple Dat P u}
    (ξ : (Y.pullbackOver q hq).AwayLevel hAway compatibility W)

local notation "orders" => (fun m : ℕ => Nat.Coprime m p)

omit [NumberField K] [IsTotallyComplex K] [IsLocallyNoetherian S] [IsLocallyNoetherian B]
  [IsFinite q] [Etale q] in
include hq in
private theorem overlap_base_eq {T : Scheme.{0}} {a b : T ⟶ S} (hab : a ≫ q = b ≫ q) :
    b ≫ s = a ≫ s := by rw [← hq, ← Category.assoc, ← Category.assoc, hab]

omit [IsLocallyNoetherian B] in
private theorem orbitAtLift_pullback_test {T : Scheme.{0}}
    [IsLocallyNoetherian T] (z : HarrisGeometricPoint T) (c : Spec (.of z.Ω) ⟶ B) (v : T ⟶ S)
    {t : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))} (hv : v ≫ s = t)
    (e : (z.hom ≫ v) ≫ q = c) :
    ξ.orbitAtLift ⟨z.Ω, c⟩ (Over.homMk (z.hom ≫ v) e) =
      TameOrbit.postcomp
        (Tate.rationalTestEq Y.abelian orders e ∘ Y.awayTateComparison q hq (z.comp v) ∘
          (Y.pullbackOver q hq).awayTateComparison v hv z)
        ((ξ.pullbackOver v hv).orbit z) := by
  let C₁ := (Y.pullbackOver q hq).awayTateComparison v hv z
  let C₂ := Y.awayTateComparison q hq (z.comp v)
  let C₃ := Tate.rationalTestEq Y.abelian orders e
  let η := ξ.orbit (z.comp v)
  rw [AwayLevel.orbitAtLift_eq_postcomp, AwayLevel.pushedOrbit]
  change TameOrbit.postcomp C₃ (TameOrbit.postcomp C₂ η) =
    TameOrbit.postcomp (C₃ ∘ C₂ ∘ C₁) (TameOrbit.postcomp C₁.symm η)
  have he : (C₃ ∘ C₂ ∘ C₁) ∘ C₁.symm = C₃ ∘ C₂ := by
    funext w
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
  rw [TameOrbit.postcomp_comp, TameOrbit.postcomp_comp, he]

omit [IsLocallyNoetherian B] in
private theorem orbitAtLift_eq_of_overlap (c : HarrisGeometricPoint B) (v w : Fiber c.hom (cover q))
    (i : WithAwayLevel.Iso
      ((⟨Y.pullbackOver q hq, ξ⟩ : WithAwayLevel (Dat := Dat) (P := P) (s := s)
        hAway compatibility W).pullbackOver (S := S) (T := Spec (.of c.Ω)) v.left rfl)
      ((⟨Y.pullbackOver q hq, ξ⟩ : WithAwayLevel (Dat := Dat) (P := P) (s := s)
        hAway compatibility W).pullbackOver (S := S) (T := Spec (.of c.Ω)) w.left
        (overlap_base_eq hq ((Over.w v).trans (Over.w w).symm))))
    (hi : i.tupleIso.iso.hom = homToHomP p
      (baseChangeSquareIso q q v.left w.left ((Over.w v).trans (Over.w w).symm) Y.abelian).hom) :
    ξ.orbitAtLift c v = ξ.orbitAtLift c w := by
  let a : Spec (.of c.Ω) ⟶ S := v.left
  let b : Spec (.of c.Ω) ⟶ S := w.left
  let hab : a ≫ q = b ≫ q := (Over.w v).trans (Over.w w).symm
  let hb : b ≫ s = a ≫ s := overlap_base_eq hq hab
  let z : HarrisGeometricPoint (Spec (.of c.Ω)) := ⟨c.Ω, 𝟙 _⟩
  let X := Y.pullbackOver q hq
  let square := baseChangeSquareIso q q a b hab Y.abelian
  let ea : (z.hom ≫ a) ≫ q = c.hom :=
    (congrArg (fun f => f ≫ q) (Category.id_comp a)).trans (Over.w v)
  let eb : (z.hom ≫ b) ≫ q = c.hom :=
    (congrArg (fun f => f ≫ q) (Category.id_comp b)).trans (Over.w w)
  let va : Fiber c.hom (cover q) := Over.homMk (z.hom ≫ a) ea
  let wb : Fiber c.hom (cover q) := Over.homMk (z.hom ≫ b) eb
  have hva : va = v := Over.OverMorphism.ext (Category.id_comp a)
  have hwb : wb = w := Over.OverMorphism.ext (Category.id_comp b)
  rw [← hva, ← hwb]
  let ca := X.awayTateComparison a rfl z
  let cb := X.awayTateComparison b hb z
  let fa := Y.awayTateComparison q hq (z.comp a)
  let fb := Y.awayTateComparison q hq (z.comp b)
  let Fa := Tate.rationalTestEq Y.abelian orders ea ∘ fa ∘ ca
  let Fb := Tate.rationalTestEq Y.abelian orders eb ∘ fb ∘ cb
  have hiMap : i.tupleIso.awayMap z = Tate.rationalMap (Over.mk z.hom) orders square.hom := by
    unfold PrimeToPIso.awayMap
    rw [hi]
    change Tate.rationalHomMap (Over.mk z.hom) orders
      (homPToHom0 p _ _ (homToHomP p square.hom)) = _
    rw [homPToHom0_homToHomP, homToHom0_apply, Tate.rationalHomMap_tmul, one_smul]
  have hF : Fa = Fb ∘ i.tupleIso.awayMap z := by
    funext y
    have hs := Tate.rationalBaseChange_chart_square Y.abelian orders q q a b hab z.hom
      (Iso.refl _) (Iso.refl _) square (by simp [square]) y
    simp only [Iso.refl_inv, Tate.rationalMap_id, LinearMap.id_apply] at hs
    let ec := (Category.assoc z.hom a q).trans
      ((congrArg (z.hom ≫ ·) hab).trans (Category.assoc z.hom b q).symm)
    change Tate.rationalTestEq Y.abelian orders ec (fa (ca y)) =
      fb (cb (Tate.rationalMap (Over.mk z.hom) orders square.hom y)) at hs
    change Tate.rationalTestEq Y.abelian orders ea (fa (ca y)) =
      Tate.rationalTestEq Y.abelian orders eb (fb (cb (i.tupleIso.awayMap z y)))
    rw [hiMap]
    exact (Tate.rationalTestEq_trans Y.abelian orders ec eb (fa (ca y))).symm.trans
      (congrArg (Tate.rationalTestEq Y.abelian orders eb) hs)
  calc
    ξ.orbitAtLift c va = TameOrbit.postcomp Fa ((ξ.pullbackOver a rfl).orbit z) :=
      orbitAtLift_pullback_test hq ξ z c.hom a rfl ea
    _ = TameOrbit.postcomp Fb ((ξ.pullbackOver b hb).orbit z) := by
      rw [hF, ← TameOrbit.postcomp_comp]
      exact congrArg (TameOrbit.postcomp Fb) (i.orbit_eq z)
    _ = ξ.orbitAtLift c wb := (orbitAtLift_pullback_test hq ξ z c.hom b hb eb).symm

namespace TameInvariantModel

variable (M : TameInvariantModel x) (hcov : x.ConnectedOverlapCompatible hq)
    (hW : TameLevelSufficientlySmall D p W) [ConnectedSpace S] [Surjective q]

set_option maxHeartbeats 3600000 in
include hcov hW in
/-- The descended PEL tuple carries an away level inducing the prescribed level
on the connected finite étale cover. -/
theorem exists_leveledDescent (pol : M.RayPolarization) :
    ∃ y : WithAwayLevel (Dat := Dat) (P := P) (s := u) hAway compatibility W,
      Nonempty (WithAwayLevel.Iso (y.pullbackOver q hq) x) := by
  obtain ⟨Y, k, hk⟩ := M.exists_tupleDescent hq hcov hW pol
  let ξ := k.symm.transportLevel x.level
  let m : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W := ⟨_, ξ⟩
  let i₀ : WithAwayLevel.Iso x m := ⟨k.symm, fun a => rfl⟩
  let i : WithAwayLevel.Iso m x := i₀.symm
  have hξ (c : HarrisGeometricPoint B) (v w : Fiber c.hom (cover q)) :
      ξ.orbitAtLift c v = ξ.orbitAtLift c w := by
    let a : Spec (.of c.Ω) ⟶ S := v.left
    let b : Spec (.of c.Ω) ⟶ S := w.left
    let hab : a ≫ q = b ≫ q := (Over.w v).trans (Over.w w).symm
    let hb := overlap_base_eq hq hab
    let ia := i.pullbackOver a rfl
    let ib := i.pullbackOver b hb
    let j := ((ia.trans (overlapIso hq hcov a b hab)).trans ib.symm)
    refine orbitAtLift_eq_of_overlap hq ξ c v w j ?_
    have hs := hk _ a b hab
    let Y₀ := (baseChange q).obj Y.abelian
    let X₀ := x.tuple.abelian
    let Ya := (baseChange a).obj Y₀
    let Yb := (baseChange b).obj Y₀
    let Xa := (baseChange a).obj X₀
    let Xb := (baseChange b).obj X₀
    let ka : HomP p Ya Xa := baseChangeHomP p a k.iso.hom
    let kb : HomP p Yb Xb := baseChangeHomP p b k.iso.hom
    let kb' : HomP p Xb Yb := baseChangeHomP p b k.iso.inv
    let d : HomP p Ya Yb := homToHomP p (baseChangeSquareIso q q a b hab Y.abelian).hom
    let z : HomP p Xa Xb := overlapHom hq hcov a b hab
    have hs' : compP p Ya Xa Xb ka z = compP p Ya Yb Xb d kb := hs
    have hkb : compP p Yb Xb Yb kb kb' = idP p Yb := by
      dsimp only [Yb, Xb, Y₀, X₀, kb, kb']
      rw [← baseChangeHomP_compP]
      have he : compP p _ _ _ k.iso.hom k.iso.inv = idP p ((baseChange q).obj Y.abelian) :=
        k.iso.hom_inv_id
      rw [he, baseChangeHomP_idP]
    have hf : compP p Ya Xb Yb (compP p Ya Xa Xb ka z) kb' = d := by
      rw [hs', compP_assoc, hkb, compP_idP]
    dsimp only [j, ia, ib, i, i₀, WithAwayLevel.Iso.trans, WithAwayLevel.Iso.symm,
      WithAwayLevel.Iso.pullbackOver, PrimeToPIso.trans, PrimeToPIso.symm, PrimeToPIso.pullbackOver,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      primeToPBaseChange, CoefficientExtension.lift, CategoryStruct.comp,
      CoefficientExtension.instCategory, Functor.comp_obj, CoefficientExtension.inclusion,
      WithAwayLevel.pullbackOver, HarrisKottwitzPrimeLocalTuple.pullbackOver, a, b]
    dsimp only [Ya, Yb, Xa, Xb, Y₀, X₀, ka, kb', d, z, overlapHom, baseChangeHomP,
      CoefficientExtension.inclusion, a, b] at hf
    simp only [compP, CoefficientExtension.compLinear_apply] at hf
    with_reducible_and_instances exact hf
  let y : WithAwayLevel (Dat := Dat) (P := P) (s := u) hAway compatibility W := ⟨Y, ξ.descend hξ⟩
  have hy : y.pullbackOver q hq = m := by
    dsimp only [y, m, WithAwayLevel.pullbackOver]
    exact congrArg (WithAwayLevel.mk (Y.pullbackOver q hq)) (ξ.pullback_descend hξ)
  exact ⟨y, ⟨hy.symm ▸ i⟩⟩

end TameInvariantModel

#print axioms overlap_base_eq
#print axioms orbitAtLift_pullback_test
#print axioms orbitAtLift_eq_of_overlap
#print axioms TameInvariantModel.exists_leveledDescent

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
