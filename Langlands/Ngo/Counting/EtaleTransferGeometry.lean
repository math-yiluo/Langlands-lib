import Langlands.Ngo.Counting.EtaleTransfer
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import WeilConjectures.SixFunctors.ProEtale.GaloisCoverTrace

/-! # Geometric deck translations of an equivariant kernel torsor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting.EtaleTransfer

open Langlands.GroupScheme GaloisPoint

universe u

section Fibre

variable {A B : Scheme.{u}} {Ω : Type u} [Field Ω] (f : A ⟶ B) (y : Spec (.of Ω) ⟶ B)

private abbrev Lifts := {x : Spec (.of Ω) ⟶ A // x ≫ f = y}

private def sectionOfLift (x : Lifts f y) : Spec (.of Ω) ⟶ pullback f y :=
  pullback.lift x.val (𝟙 _) (by rw [x.property, Category.id_comp])

private lemma finiteLifts [IsFinite f] : Finite (Lifts f y) := by
  have := Langlands.AlgebraicGeometry.FiniteEtale.finite_sections_of_isFinite (pullback.snd f y)
  refine Finite.of_injective (fun x : Lifts f y ↦
    (⟨sectionOfLift f y x, pullback.lift_snd ..⟩ :
      {s : Spec (.of Ω) ⟶ pullback f y // s ≫ pullback.snd f y = 𝟙 _})) ?_
  intro x z e
  apply Subtype.ext
  simpa only [sectionOfLift, pullback.lift_fst] using
    congrArg (fun s ↦ s.val ≫ pullback.fst f y) e

/-- A family of lifts of a geometric point through an étale morphism is
Zariski locally a fixed lift, even on nonreduced tests. -/
private lemma locallyLift [Etale f] [IsSepClosed Ω] {T : Scheme.{u}}
    (a : T ⟶ A) (v : T ⟶ Spec (.of Ω)) (ha : a ≫ f = v ≫ y) :
    ∃ U : Lifts f y → T.Opens, (∀ t, ∃ x, t ∈ U x) ∧
      ∀ x, (U x).ι ≫ a = (U x).ι ≫ v ≫ x.val := by
  let d := pullback.lift a v ha
  have hi (x : Lifts f y) : IsOpenImmersion (sectionOfLift f y x) := by
    have : IsOpenImmersion (sectionOfLift f y x ≫ pullback.snd f y) := by
      rw [sectionOfLift, pullback.lift_snd]
      infer_instance
    exact FormallyUnramified.isOpenImmersion_of_comp (pullback.snd f y) _
  let U := fun x ↦ d ⁻¹ᵁ (sectionOfLift f y x).opensRange
  refine ⟨U, ?_, ?_⟩
  · intro t
    obtain ⟨s, hs, ht⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (pullback.snd f y)
      (𝟙 (Spec (.of Ω))) (d t) (Subsingleton.elim _ _)
    let x : Lifts f y := ⟨s ≫ pullback.fst f y, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩
    have e : sectionOfLift f y x = s := by
      apply pullback.hom_ext
      · exact pullback.lift_fst ..
      · rw [sectionOfLift, pullback.lift_snd, hs]
    exact ⟨x, default, by rw [e, ht]⟩
  · intro x
    have hr : Set.range ((U x).ι ≫ d) ⊆ Set.range (sectionOfLift f y x) := by
      rintro _ ⟨t, rfl⟩
      exact t.2
    have eq := IsOpenImmersion.lift_fac (sectionOfLift f y x) ((U x).ι ≫ d) hr
    have h₁ := eq =≫ pullback.fst f y
    have h₂ := eq =≫ pullback.snd f y
    simp only [sectionOfLift, d, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      Category.comp_id] at h₁ h₂
    rw [← h₁, h₂, Category.assoc]

end Fibre

variable {k : Type u} [Field k] {Q' Q : CommGroupScheme (Spec (.of k))}
    (f : Q'.toGrp ⟶ Q.toGrp)

private abbrev base (k : Type u) [Field k] := Spec.algebraMap k (AlgebraicClosure k)

private def kernelEquiv : (geometricHom k Q' Q f).ker ≃
    Lifts f.hom.hom.left (1 : Over.mk (base k) ⟶ Q.X).left where
  toFun p := ⟨p.val.left, congrArg (fun t ↦ t.left)
    (show p.val ≫ f.hom.hom = (1 : Over.mk (base k) ⟶ Q.X) from p.property)⟩
  invFun p := ⟨Over.homMk p.val (by
    rw [← Over.w f.hom.hom]
    exact (Category.assoc p.val f.hom.hom.left Q.X.hom).symm.trans
      ((p.property =≫ Q.X.hom).trans (Over.w (1 : Over.mk (base k) ⟶ Q.X)))), Over.OverMorphism.ext p.property⟩
  left_inv p := Subtype.ext (Over.OverMorphism.ext rfl)
  right_inv p := Subtype.ext rfl

theorem finiteKernel [IsFinite f.hom.hom.left] : Finite (geometricHom k Q' Q f).ker := by
  have := finiteLifts f.hom.hom.left (1 : Over.mk (base k) ⟶ Q.X).left
  exact Finite.of_equiv _ (kernelEquiv f).symm

theorem surjective [Etale f.hom.hom.left] [Surjective f.hom.hom.left] :
    Function.Surjective (geometricHom k Q' Q f) := by
  intro y
  obtain ⟨x, hx⟩ := f.hom.hom.left.surjective (y.left (default : Spec (.of (AlgebraicClosure k))))
  obtain ⟨z, hz, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f.hom.hom.left
    (Ω := AlgebraicClosure k) y.left x hx
  refine ⟨Over.homMk z ?_, Over.OverMorphism.ext hz⟩
  rw [← Over.w f.hom.hom]
  exact (Category.assoc z f.hom.hom.left Q.X.hom).symm.trans ((hz =≫ Q.X.hom).trans (Over.w y))

variable {Y' Y : Over (Spec (.of k))} (b' : SchemeAction Q'.toGrp Y')
    (b : SchemeAction Q.toGrp Y) (r : Y' ⟶ Y)

/-- Equivariance after base change, with the homomorphism on geometric points. -/
theorem translationComm (hr : IsActionMap b' b f r) (p : geometricPoints k Q') :
    (geometricTranslation k Q' b' p).hom ≫ (geometricBaseChange k (AlgebraicClosure k)).map r =
      (geometricBaseChange k (AlgebraicClosure k)).map r ≫
        (geometricTranslation k Q b (geometricHom k Q' Q f p)).hom := by
  change Over.mk (base k) ⟶ Q'.X at p
  change b'.relativeTranslation (base k) p ≫ (Over.pullback (base k)).map r =
    (Over.pullback (base k)).map r ≫ b.relativeTranslation (base k) (p ≫ f.hom.hom)
  apply ((Over.mapPullbackAdj (base k)).homEquiv _ Y).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, b.relativeTranslation_apply,
    ← Category.id_comp (b'.relativeTranslation (base k) p), b'.relativeTranslation_apply,
    hr _ _ _, Category.assoc]
  rw [← Adjunction.homEquiv_naturality_right_symm, Category.id_comp]

theorem translationOne : (geometricTranslation k Q b 1).hom = 𝟙 _ :=
  b.relativeTranslation_one (base k)

theorem translationMul (a c : geometricPoints k Q') :
    (geometricTranslation k Q' b' a).hom ≫ (geometricTranslation k Q' b' c).hom =
      (geometricTranslation k Q' b' (a * c)).hom := by
  rw [mul_comm]
  exact b'.relativeTranslation_comp (base k) a c

/-- The transporter in the kernel, before choosing its local constant values. -/
private lemma transporter (ht : IsKernelTorsor b' f r) {T : Over (Spec (.of (AlgebraicClosure k)))}
    (a z : T ⟶ (Over.pullback (base k)).obj Y')
    (e : a ≫ (Over.pullback (base k)).map r = z ≫ (Over.pullback (base k)).map r) :
    ∃ d : (Over.map (base k)).obj T ⟶ Q'.X, d ≫ f.hom.hom = 1 ∧
      ∀ (U : T.left.Opens) (p : Over.mk (base k) ⟶ Q'.X),
        U.ι ≫ d.left = U.ι ≫ T.hom ≫ p.left →
        U.ι ≫ z.left = U.ι ≫ a.left ≫ (geometricTranslation k Q' b' p).hom.left := by
  let adj := Over.mapPullbackAdj (base k)
  let A := (adj.homEquiv _ Y').symm a
  let Z := (adj.homEquiv _ Y').symm z
  have he : A ≫ r = Z ≫ r := by
    unfold A Z
    rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg (adj.homEquiv _ Y).symm e
  obtain ⟨d, ⟨hd, hd'⟩, -⟩ := (ht.2.2 _ A).2 Z he
  refine ⟨d, hd, ?_⟩
  intro U p hp
  let V : Over (Spec (.of (AlgebraicClosure k))) := Over.mk (U.ι ≫ T.hom)
  let i : V ⟶ T := Over.homMk U.ι rfl
  have e' : (Over.map (base k)).map i ≫ d = SchemeAction.parameter (base k) V ≫ p := by
    apply Over.OverMorphism.ext
    exact hp.trans (Category.assoc U.ι T.hom p.left).symm
  have hz : i ≫ z = (i ≫ a) ≫ b'.relativeTranslation (base k) p := by
    apply (adj.homEquiv V Y').symm.injective
    unfold adj
    rw [b'.relativeTranslation_apply (base k) p (i ≫ a), Adjunction.homEquiv_naturality_left_symm,
      Adjunction.homEquiv_naturality_left_symm]
    change (Over.map (base k)).map i ≫ Z = b'.act (SchemeAction.parameter (base k) V ≫ p)
      ((Over.map (base k)).map i ≫ A)
    rw [← hd', b'.naturality, e']
  exact (congrArg (fun t ↦ t.left) hz).trans (Category.assoc U.ι a.left _)

/-- The deck transformations cover the geometric kernel pair. -/
theorem galois [Etale f.hom.hom.left] (ht : IsKernelTorsor b' f r) :
    ProEtale.IsGaloisAction ((geometricBaseChange k (AlgebraicClosure k)).map r).left
      (fun p : (geometricHom k Q' Q f).ker ↦ (geometricTranslation k Q' b' p.val).hom.left) := by
  intro T a z e
  let F := Over.pullback (base k)
  let V : Over (Spec (.of (AlgebraicClosure k))) := Over.mk (a ≫ (F.obj Y').hom)
  let A : V ⟶ F.obj Y' := Over.homMk a rfl
  let Z : V ⟶ F.obj Y' := Over.homMk z (by
    change z ≫ (F.obj Y').hom = a ≫ (F.obj Y').hom
    have he : a ≫ (F.map r).left = z ≫ (F.map r).left := e
    rw [← Over.w (F.map r), ← Category.assoc, ← he, Category.assoc])
  obtain ⟨d, hd, hact⟩ := transporter f b' r ht A Z (Over.OverMorphism.ext e)
  have hd' : d.left ≫ f.hom.hom.left = V.hom ≫ (1 : Over.mk (base k) ⟶ Q.X).left := by
    have h : d ≫ f.hom.hom = SchemeAction.parameter (base k) V ≫ 1 := by
      rw [hd, MonObj.comp_one]
    exact congrArg (fun t ↦ t.left) h
  obtain ⟨U, hU, he⟩ := locallyLift _ _ d.left V.hom hd'
  refine ⟨fun p ↦ U (kernelEquiv f p), ?_, fun p ↦ hact _ p.val (he _)⟩
  intro t
  obtain ⟨x, hx⟩ := hU t
  obtain ⟨p, rfl⟩ := (kernelEquiv f).surjective x
  exact ⟨p, hx⟩

end Langlands.Ngo.Counting.EtaleTransfer
