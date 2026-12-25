import Langlands.Ngo.Counting.CompletedOrbitClass
import Langlands.Ngo.Counting.CompletedActionProof
import Langlands.Ngo.Counting.CompletedSectionsProof
import Langlands.Ngo.Counting.CompletedTorusWeightsProof
import Langlands.Ngo.Counting.TransporterClassProof
import Langlands.Ngo.LieOrbital

/-! # The class of a completed transporter -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit MulAction
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy Endoscopy.LocalDuality

universe u v

namespace CompletedOrbitClass

private theorem transfer {Γ B X A H Y T P : Type*}
    [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (Fr : Γ)
    [Group B] [MulDistribMulAction Γ B] [MulAction Γ X] [MulAction B X]
    [SMulDistribClass Γ B X] (x : fixedPoints Γ X)
    (h : ∀ b : B, IsLocallyConstant (fun (σ : Γ) => σ • b))
    [CommGroup A] [MulDistribMulAction Γ A] (E : A ≃* isotropy B x)
    (hE : ∀ (σ : Γ) a, (E (σ • a)).val = σ • (E a).val) (hv : TrivialOnInertia I A)
    [Group H] (σ : H ≃* H) (J : fixedGroup I B →* H)
    (hJ : ∀ u : fixedGroup I B, ∃ v : fixedGroup I B, v.val = Fr • u.val ∧ J v = σ (J u))
    [MulAction H Y] (f : fixedPoints Γ X → Y) (y : Y) (hy : f x = y)
    (hact : ∀ (u : fixedGroup I B) (q : fixedPoints Γ X),
      u.val • x.val = q.val → J u • y = f q)
    [CommGroup T] (j : fixedGroup I A →* T) (c : T ≃* stabilizer H y)
    (hc : ∀ (a : fixedGroup I A) (u : fixedGroup I B),
      u.val = (E a.val).val → J u = (c (j a)).val)
    (ρ : T ≃* T) (hρ : ∀ a, (c (ρ a)).val = σ (c a).val)
    [CommGroup P] (s : P ≃* P) (φ : T →* P) (hφ : ∀ a, φ (ρ a) = s (φ a))
    (e : LocallyConstantH1 Γ A ≃* CommGroup.torsion (TwistCoinvariants s))
    (he : IsFrobeniusComparison I Fr j s φ e) (p : Transporter B x) :
    ∃ (z : Cocycle Γ A) (hz : IsLocallyConstant z.val),
      (∀ δ₁, (E (z.val δ₁)).val = p.val⁻¹ * (δ₁ • p.val)) ∧
      ∀ (q : fixedPoints Γ X) (g : H), p.val • x.val = q.val → g • y = f q →
        ∀ a : T, g⁻¹ * σ g = (c a).val → (e (lcClass z hz)).val = twistClass s (φ a) := by
  subst y
  have hι : ∀ (δ₁ : Γ) a, E.symm (δ₁ • a) = δ₁ • E.symm a := by
    intro δ₁ a
    apply E.injective
    rw [E.apply_symm_apply]
    apply Subtype.ext
    rw [hE, E.apply_symm_apply]
    rfl
  let d := transporterCocycle B x p
  have hd : IsLocallyConstant d.val := IsLocallyConstant.desc _ Subtype.val
    ((h p.val).comp (fun a => p.val⁻¹ * a)) Subtype.val_injective
  refine ⟨mapCocycle E.symm.toMonoidHom hι d, hd.comp E.symm, ?_, ?_⟩
  · intro δ₁
    exact congrArg Subtype.val (E.apply_symm_apply (d.val δ₁))
  let ψ := φ.comp c.symm.toMonoidHom
  have hψ (a : T) : ψ (c a) = φ a := congrArg φ (c.symm_apply_apply a)
  have ht := transporterClass Γ I Fr B X x h A E.symm hι hv H σ J hJ Y f hact T j P s φ ψ
    (by
      intro b
      obtain ⟨a, rfl⟩ := c.surjective b
      exact ⟨c (ρ a), hρ a, by rw [hψ, hψ, hφ]⟩) (by
      intro a u b hu ha
      refine ⟨c (j a), (hc a u ?_).symm, hψ _⟩
      rw [ha, E.apply_symm_apply, hu]) e he
  intro q g hp hg a ha
  rw [← hψ a]
  exact ht p g (hg.trans (congrArg f (Subtype.ext hp.symm))) (c a) ha

set_option maxHeartbeats 2200000 in
private theorem agrees (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])
    (T : CommGroupScheme (Spec (.of F))) (hT : IsTorus T.toGrp) :
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    let A := affinePoints T.toGrp (CommAlgCat.of F K)
    TrivialOnInertia I A →
    ∀ j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp),
      IsCompletedPointMap F T.toGrp j →
      ∀ (P : Type v) [CommGroup P] (s : P ≃* P) (φ : rationalPoints (baseChanged F L T.toGrp) →* P),
        (∀ a, φ (rationalConjugate F L T.toGrp τ a) = s (φ a)) →
        ∀ e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s),
          IsFrobeniusComparison I Fr j s φ e → AgreesOnTransporters F K L τ T s φ e := by
  intro K I L τ A hv j hj P _ s φ hφ e he G _ _ Z _ b x t B
  let := galoisOnSections K Z
  let := actionOnSections K b
  intro E p
  let H := G.affinePoints (CommAlgCat.of F L)
  let σ := MulDistribMulAction.toMulEquiv H τ
  let := galoisOnSections L Z
  let := actionOnSections L b
  obtain ⟨i, hi, _⟩ := (completedPointDescent F G).1
  let J := (baseChangeCoeffEquiv F L G).toMonoidHom.comp i
  have hJ (u : fixedGroup I B) : ∃ v : fixedGroup I B, v.val = Fr • u.val ∧ J v = σ (J u) := by
    obtain ⟨v, hv₁, hv₂⟩ := (((completedPointDescent F G).2 i hi).2.1 Fr hFr).1 u
    exact ⟨v, hv₁, (congrArg (baseChangeCoeffEquiv F L G) hv₂).trans
      (baseChangeCoeffEquiv_rationalConjugate F L G τ _)⟩
  obtain ⟨hK, f, ⟨hf, _⟩, _⟩ := completedSections F Fr hFr K Z
  let c := (baseChangeCoeffEquiv F L T.toGrp).trans (coefficientStabilizerEquiv L b x t)
  have ht := @transfer Gal(K/F) B (cover F K ⟶ Z) A H (cover F L ⟶ Z)
    (rationalPoints (baseChanged F L T.toGrp)) P _ _ I Fr _ _
    (galoisOnSections K Z) (actionOnSections K b) (galoisOnSections_distrib K b)
    (fixedSection K x) (GaloisPoint.conjugate_isLocallyConstant F K G) _ _ E
    (coefficientStabilizerEquiv_conjugate K b x t) hv _ σ J hJ (actionOnSections L b)
    (fun q => (f q).val) (fixedSection L x).val (hf x) (by
      intro u q hq
      obtain ⟨y, rfl⟩ := hK.2 q
      exact (((completedAction F G Z b x y i hi).1 u).mp hq).trans (hf y).symm)
    _ j c (fun a u hu => (((completedAction F G Z b x x i hi).2 T hT t).1 j hj a u).mp hu)
    (rationalConjugate F L T.toGrp τ) (by
      intro a
      change (coefficientStabilizerEquiv L b x t (baseChangeCoeffEquiv F L T.toGrp
        (rationalConjugate F L T.toGrp τ a))).val = _
      rw [baseChangeCoeffEquiv_rationalConjugate]
      exact coefficientStabilizerEquiv_conjugate L b x t τ (baseChangeCoeffEquiv F L T.toGrp a)) _ s φ hφ e he p
  obtain ⟨z, hz, hE, h⟩ := ht
  exact ⟨z, hz, hE, fun y g hp hg => h (fixedSection K y) g hp (hg.trans (hf y).symm)⟩

open Endoscopy.Weighted Representation Multiplicative

set_option maxHeartbeats 1600000 in
private theorem assemble (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F))
    (T : CommGroupScheme (Spec (.of F))) (hT : IsTorus T.toGrp)
    (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : L ≃ₐ[F] L) (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)) :
    let K := SeparableClosure F
    let I := separableInertia F
    let A := affinePoints T.toGrp (CommAlgCat.of F K)
    let Y := torusAction F K T
    let C := Multiplicative (Coinvariants (Y.comp I.subtype))
    let s := picardAut M L τ hτ
    let φ := picardClass M L
    ∀ (J : (fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp)) → Prop),
    (∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
       (D : IntegralModel.BoundedTorusModel T) (e : PicardPoints D.neutral L ≃* C)
       (b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s))
       (c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants),
       let q := e.toMonoidHom.comp (neutralProjection M D hM L)
       J j ∧ IsKottwitzComponentMap F T hT j φ q ∧ IsFrobeniusComparison I Fr j s φ b ∧
       (∀ p x, q p = ofAdd (Coinvariants.mk (Y.comp I.subtype) x) →
         c (twistClass s p) = ofAdd (Coinvariants.mk Y x)) ∧
       IsTwistCharacterComparison F K T s b c) →
    (∀ j, J j →
      ∀ (P : Type u) [CommGroup P] (s : P ≃* P) (φ : rationalPoints (baseChanged F L T.toGrp) →* P),
        (∀ a, φ (rationalConjugate F L T.toGrp τ a) = s (φ a)) →
        ∀ e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s),
          IsFrobeniusComparison I Fr j s φ e → AgreesOnTransporters F K L τ T s φ e) →
    ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
      (b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s))
      (c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants),
      J j ∧ IsFrobeniusComparison I Fr j s φ b ∧ IsTwistCharacterComparison F K T s b c ∧
      AgreesOnTransporters F K L τ T s φ b := by
  intro K I A Y C s φ J hw ha
  obtain ⟨j, _, _, b, c, hj, _, hb, _, hc⟩ := hw
  exact ⟨j, b, c, hj, hb, hc, ha j hj _ s φ (fun a => (picardAut_class M L τ hτ a).symm) b hb⟩

end CompletedOrbitClass

set_option maxHeartbeats 1900000 in
/-- The completed Picard comparison carries every locally constant transporter
class to the twist of its completed Frobenius coboundary. -/
theorem completedOrbitClass : CompletedOrbitClassStatement.{u} := by
  intro F _ _ _ _ Fr hFr K L I τ
  have hw := completedTorusWeights F Fr hFr
  refine ⟨hw.choose, ?_⟩
  intro T hT M _ hM s A
  have hp := hw.choose_spec T hT M hM
  have hv := ((completedTorusComparison F Fr hFr).choose_spec T hT M hM).1
  have ha := CompletedOrbitClass.agrees.{u,u} F Fr hFr T hT hv
  have ht := CompletedOrbitClass.assemble F Fr T hT M hM L τ hw.choose
    (IsCompletedPointMap F T.toGrp) (by with_reducible exact hp) (by with_reducible exact ha)
  with_reducible exact ht

end Langlands.Ngo.Counting
