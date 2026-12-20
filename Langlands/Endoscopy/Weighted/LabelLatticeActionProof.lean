import Langlands.Endoscopy.Weighted.LabelLatticeAction
import Langlands.Endoscopy.Weighted.LabelFreenessProof
import Langlands.Endoscopy.Weighted.LabelMassProof
import Langlands.Endoscopy.Weighted.TameInertiaCriterionProof
import Langlands.Endoscopy.Weighted.StableLabel

/-! # Recovering the integral lattice action from the graded stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable

universe u v w s t

private theorem inverse_label {D : BasedDatum} {k : Type*} [Field k]
    {l : ToralLabel D k} {a b : D.X ≃ₗ[ℤ] D.X} {f : ℚ → k →ₗ[ℤ] k}
    (he : changeLabel (b * a) f l = l) : weylLabel b⁻¹ l = changeLabel a f l := by
  have h : changeLabel (b * a) f l = weylLabel b (changeLabel a f l) := by
    simp only [changeLabel, weylLabel, List.map_map]
    rfl
  rw [h] at he
  calc
    _ = weylLabel b⁻¹ (weylLabel b (changeLabel a f l)) := congrArg (weylLabel b⁻¹) he.symm
    _ = _ := by rw [← weylLabel_mul, inv_mul_cancel, weylLabel_one]

section

variable {D : BasedDatum.{u,v,w}} {S : Set D.I}
    {k : Type t} [Field k] [Finite k] {F : Type s} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {X : ToralPoint D B.tameField} {l : ToralLabel D (AlgebraicClosure k)}

private theorem fixed_label (hsec : TameEquivarianceStatement.{s,t})
    (halg : ToralAlgorithmStatement.{u,v,w,s,t})
    (hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    (hl : HasToralLabel P.graded X l) {τ : TameOperator k} {σ : Gal(B.tameField/F)}
    (hs : τ.Realizes B σ) (a : D.datum.Aut) (b : leviWeyl D S)
    (hf : ∀ x, X ((b.val * a.weightEquiv) x) = σ (X x)) :
    changeLabel (b.val * a.weightEquiv) τ.onGrade l = l := by
  have hb := leviWeyl_le S b.property
  rw [leviWeyl_univ] at hb
  obtain ⟨v, hv⟩ := hb
  change v.val.weightEquiv = b.val at hv
  have hy := hl.change hsec hs (v.val * a)
  have hmul : (v.val * a).weightEquiv = v.val.weightEquiv * a.weightEquiv :=
    map_mul (RootPairing.Equiv.weightHom D.datum) v.val a
  rw [hmul, hv] at hy
  have hx : changePoint (b.val * a.weightEquiv) (tameValues (B := B) σ) X = X := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (b.val * a.weightEquiv).surjective x
    rw [changePoint, LinearMap.comp_apply, weylPoint_apply, LinearEquiv.symm_apply_apply]
    exact (hf y).symm
  rw [hx] at hy
  obtain ⟨m, _, _, huniq⟩ := halg P.graded hu X hl.1
  exact (huniq _ hy).trans (huniq _ hl).symm

end

theorem labelLatticeAction {D : BasedDatum.{u,v,w}} (S : Set D.I)
    {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type t} [Field k] [Finite k] {F : Type s} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)
    (π : Gal(SeparableClosure F/F) →* Γ) (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (X : ToralPoint D B.tameField) (l : ToralLabel D (AlgebraicClosure k))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (e : D.X ≃ₗ[ℤ] geometricCharacters T) :
    LabelLatticeActionStatement S ρ P π π₀ X l e := by
  intro hop hsec halg hu hm hl hc a
  obtain ⟨hn, hreal, hcoord⟩ := hop B
  let r : Gal(SeparableClosure F/F) →* Gal(B.tameField/F) :=
    AlgEquiv.restrictNormalHom B.tameField
  have hr (g : Gal(SeparableClosure F/F)) (x : B.tameField) :
      g x.val = (r g x).val := (AlgEquiv.restrictNormalHom_apply B.tameField g x).symm
  have hext (τ : TameOperator k) : ∃ g, τ.Realizes B (r g) := by
    obtain ⟨σ, hs, _⟩ := hreal τ
    have hsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
    obtain ⟨g, rfl⟩ := hsurj σ
    exact ⟨g, hs⟩
  have hdet := (labelFreeness l).1 P.graded X hl.2
  have hfree := (labelFreeness.{s} l).2.2 hu hdet S
  have huniq {τ : TameOperator k} {b c : leviWeyl D S}
      (hb : changeLabel (a τ b) τ.onGrade l = l)
      (hc' : changeLabel (a τ c) τ.onGrade l = l) : b = c := by
    apply inv_injective
    apply hfree
    exact (inverse_label hb).trans (inverse_label hc').symm
  have hex (τ : TameOperator k) (g : Gal(SeparableClosure F/F)) (σ : Gal(B.tameField/F))
      (hs : τ.Realizes B σ) (hg : ∀ x : B.tameField, g x.val = (σ x).val) :
      ∃ b : leviWeyl D S, changeLabel (a τ b) τ.onGrade l = l ∧
        latticeAction e g = (a τ b).toLinearMap := by
    obtain ⟨⟨w, hw, he⟩, hx⟩ := hc g
    rw [hm g τ σ hs hg] at he
    refine ⟨⟨w, hw⟩, fixed_label hsec halg hu hl hs _ _ ?_, he⟩
    intro x
    rw [he] at hx
    exact Subtype.ext ((hx x).trans (hg (X x)))
  have hiff (τ : TameOperator k) (g : Gal(SeparableClosure F/F)) (σ : Gal(B.tameField/F))
      (hs : τ.Realizes B σ) (hg : ∀ x : B.tameField, g x.val = (σ x).val)
      (b : leviWeyl D S) : changeLabel (a τ b) τ.onGrade l = l ↔
        latticeAction e g = (a τ b).toLinearMap := by
    obtain ⟨c, hc', he⟩ := hex τ g σ hs hg
    constructor
    · intro hb
      rwa [huniq hb hc']
    · intro hb
      have hbc : a τ b = a τ c :=
        LinearEquiv.ext fun x => LinearMap.congr_fun (hb.symm.trans he) x
      rwa [hbc]
  have hid : (1 : D.datum.Aut).weightEquiv = 1 := map_one (RootPairing.Equiv.weightHom D.datum)
  have him : Set.range (fun g : separableInertia F => latticeAction e g.val) = labelInertia S l := by
    ext f
    constructor
    · rintro ⟨⟨g, hi⟩, rfl⟩
      obtain ⟨τ, hs, _⟩ := hcoord (r g)
      have hγ := (tameInertiaCriterion B τ g _ hs (hr g)).2.mp hi
      obtain ⟨b, hb, he⟩ := hex τ g _ hs (hr g)
      have ha : a τ b = b.val := by simp [a, hγ, hid]
      rw [ha] at hb he
      exact ⟨τ, b, hγ, hb, he.symm⟩
    · rintro ⟨τ, b, hγ, hb, rfl⟩
      obtain ⟨g, hs⟩ := hext τ
      have hi := (tameInertiaCriterion B τ g _ hs (hr g)).2.mpr hγ
      have h := hiff τ g _ hs (hr g) b
      have ha : a τ b = b.val := by simp [a, hγ, hid]
      rw [ha] at h
      exact ⟨⟨g, hi⟩, h.mp hb⟩
  have hfixed : torusInertiaFixed e = labelInertiaFixed S l := by
    rw [labelInertiaFixed, ← him]
    exact (iInf_range' (fun a : Module.End ℤ D.X => (a.baseChange ℚ).eqLocus LinearMap.id)
      (fun g : separableInertia F => latticeAction e g.val)).symm
  have hmass : reductionMass e = labelMass S l := by
    rw [reductionMass, labelMass, hfixed, A.card]
  refine ⟨?_, hiff, him, hfixed, hmass, ?_⟩
  · intro τ
    obtain ⟨g, hs⟩ := hext τ
    obtain ⟨b, hb, _⟩ := hex τ g _ hs (hr g)
    exact ⟨b, hb, fun _ hc' => huniq hc' hb⟩
  · intro z hz
    obtain ⟨m, _, horb⟩ := orbitLabel_of_algorithm (P := P.graded) halg hu S hl.1
    have hle := (horb (labelOrbit S l)).mp ⟨X, l, rfl, rfl, hl⟩
    rw [← (horb z).mp hz, hle, (labelMassInvariant S l).2, hmass]

end Langlands.Endoscopy.Weighted
