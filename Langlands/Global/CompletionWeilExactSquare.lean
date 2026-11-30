import Langlands.Global.CompletionWeilExactSquareStatement
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap
import Langlands.Global.CompletionWeilTransport
import Langlands.VirtualRepresentation.Weil.GaloisConjugationExact

/-!
# Completion squares on continuous exact Weil classes

This module proves `Global.CompletionWeilExactSquareStatement` as
`Global.completionWeilExactSquare`.

* `VirtualRepresentation.ExactGrothendieckGroup.continuousRestrict_comp` is the
  contravariant composition law of `continuousRestrict`, with three independent group
  universes.
* `Weil.Local.continuousRestrict_extensionWeilMap_comp`: for p-adic embeddings
  `F → E → L` in independent universes, restricting a continuous exact class of `W_F` to
  `W_E` and then to `W_L` agrees with restricting it along `F → L`. The two Weil maps
  `W_L → W_F` differ by `galoisConjugationWeil F κ`, where `κ` compares the composite and
  the direct chosen closure isomorphisms (the construction of
  `FiniteGaloisTower.towerCorrection`, here for fields in different universes), and this
  conjugation acts trivially by `continuousRestrict_galoisConjugationWeil`.
* `Global.continuousRestrict_completionWeilTransport_square` applies the composition law to
  the two triangles `F_v → K → M` and `F_v → E_w → M`, whose composites agree by the
  hypothesis of the square.
-/

noncomputable section

set_option autoImplicit false

universe u uF uE uL uW

namespace Langlands.VirtualRepresentation.ExactGrothendieckGroup

/-- Restriction of continuous exact classes is contravariant in the continuous group
homomorphism: restricting along `a` and then along `b` is restricting along `a.comp b`. -/
theorem continuousRestrict_comp {G : Type uF} {H : Type uE} {J : Type uL}
    [Group G] [Group H] [Group J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J] (a : H →ₜ* G) (b : J →ₜ* H) :
    (continuousRestrict.{uE, uL, uW} b).comp (continuousRestrict a) =
      continuousRestrict (a.comp b) :=
  restrict_comp a.toMonoidHom _ _ b.toMonoidHom _ _ _ _

end Langlands.VirtualRepresentation.ExactGrothendieckGroup

namespace Langlands.Weil.Local

open VirtualRepresentation VirtualRepresentation.ExactGrothendieckGroup

set_option maxHeartbeats 500000 in
/-- Restriction on continuous exact classes respects composition of
p-adic embeddings, including when the three fields have different universes. -/
theorem continuousRestrict_extensionWeilMap_comp
    {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (E : PadicField.{uE} p)
    (L : PadicField.{uL} p) (f : F.Carrier →ₐ[Padic p] E.Carrier)
    (g : E.Carrier →ₐ[Padic p] L.Carrier)
    (x : ExactGrothendieckGroup
      (fun A : FiniteRepresentation.{0, uF, uW} ℂ (localWeilGroup F) => A.IsContinuous)) :
    continuousRestrict (extensionWeilMap E L g) (continuousRestrict (extensionWeilMap F E f) x) =
      continuousRestrict (extensionWeilMap F L (g.comp f)) x := by
  let d := (extensionClosureEquiv F E f).trans (extensionClosureEquiv E L g)
  let e := extensionClosureEquiv F L (g.comp f)
  let κ : Field.absoluteGaloisGroup F.Carrier :=
    AlgEquiv.ofRingEquiv (f := e.trans d.symm) (fun a => by
      change d.symm (e (algebraMap F.Carrier (AlgebraicClosure F.Carrier) a)) = _
      rw [RingEquiv.symm_apply_eq]
      change extensionClosureEquiv F L (g.comp f) (algebraMap F.Carrier _ a) =
        extensionClosureEquiv E L g (extensionClosureEquiv F E f (algebraMap F.Carrier _ a))
      simp only [extensionClosureEquiv_apply, extensionClosureLift_algebraMap, AlgHom.comp_apply])
  have hκ (z : AlgebraicClosure F.Carrier) : d (AlgEquiv.toAlgHom κ z) = e z :=
    d.apply_symm_apply (e z)
  have hd (σ : Field.absoluteGaloisGroup L.Carrier) (z : AlgebraicClosure F.Carrier) :
      d (AlgEquiv.toAlgHom (extensionGaloisMap F E f (extensionGaloisMap E L g σ)) z) =
        AlgEquiv.toAlgHom σ (d z) := by
    change extensionClosureLift E L g
      (extensionClosureLift F E f
        (AlgEquiv.toAlgHom (extensionGaloisMap F E f (extensionGaloisMap E L g σ)) z)) = _
    rw [extensionClosureLift_galoisMap, extensionClosureLift_galoisMap]
    rfl
  have hG (σ : Field.absoluteGaloisGroup L.Carrier) :
      extensionGaloisMap F E f (extensionGaloisMap E L g σ) =
        κ * extensionGaloisMap F L (g.comp f) σ * κ⁻¹ := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨y, rfl⟩ := κ.surjective z
    apply d.injective
    change d (AlgEquiv.toAlgHom (extensionGaloisMap F E f (extensionGaloisMap E L g σ))
        (AlgEquiv.toAlgHom κ y)) =
      d (AlgEquiv.toAlgHom κ (AlgEquiv.toAlgHom (extensionGaloisMap F L (g.comp f) σ)
        (AlgEquiv.toAlgHom (κ⁻¹ * κ) y)))
    rw [hd, inv_mul_cancel, hκ, hκ]
    exact (extensionClosureLift_galoisMap F L (g.comp f) σ y).symm
  let a := extensionWeilMap F E f
  let b := extensionWeilMap E L g
  let c := extensionWeilMap F L (g.comp f)
  let j : localWeilGroup F →ₜ* localWeilGroup F := galoisConjugationWeil F κ
  have hW : a.comp b = j.comp c := by
    apply ContinuousMonoidHom.ext
    intro y
    apply localProjection_injective F
    change localProjection F (extensionWeilMap F E f (extensionWeilMap E L g y)) =
      localProjection F (galoisConjugationWeil F κ (extensionWeilMap F L (g.comp f) y))
    simp only [localProjection_extensionWeilMap, localProjection_galoisConjugationWeil, hG]
  change continuousRestrict b (continuousRestrict a x) = continuousRestrict c x
  change ((continuousRestrict b).comp (continuousRestrict a)) x = continuousRestrict c x
  rw [continuousRestrict_comp, hW, ← continuousRestrict_comp]
  change continuousRestrict c (continuousRestrict j x) = continuousRestrict c x
  rw [continuousRestrict_galoisConjugationWeil F κ, LinearMap.id_apply]

end Langlands.Weil.Local

namespace Langlands.Global

open NumberField Weil.Local CompletionPadic
open ClassFieldTheory.Global.RelativeWeilGroup
open VirtualRepresentation VirtualRepresentation.ExactGrothendieckGroup

set_option maxHeartbeats 500000 in
/-- Transport around a commuting square of completion isomorphisms and a local
embedding gives the same restriction of every continuous exact Weil class. -/
theorem continuousRestrict_completionWeilTransport_square
    {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : FinitePlace F) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal]
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uF} p) (M : PadicField.{uE} p)
    (hp : residuePrime v = p) (hq : residuePrime w = p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (β : letI := (padicFieldAt w hq).algebra
      M.Carrier ≃ₐ[Padic p] (padicFieldAt w hq).Carrier)
    (f : K.Carrier →ₐ[Padic p] M.Carrier)
    (h : ∀ a : K.Carrier, AdelicFunctoriality.FiniteExtension.completionMap v w (α a) = β (f a))
    (x : ExactGrothendieckGroup
      (fun A : FiniteRepresentation.{0, u, uW} ℂ (localWeilGroup (padicField v)) =>
        A.IsContinuous)) :
    continuousRestrict (extensionWeilMap K M f)
        (continuousRestrict (completionWeilTransport v hp K α) x) =
      continuousRestrict (completionWeilTransport w hq M β)
        (continuousRestrict ((completionWeilMap v w).comp
          (padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm) x) := by
  subst p
  let J := padicField v
  let D := towerPadicField v w
  let := J.algebra
  let := D.algebra
  let a : J.Carrier →ₐ[Padic (residuePrime v)] K.Carrier := α.symm.toAlgHom
  let b : D.Carrier →ₐ[Padic (residuePrime v)] M.Carrier := β.symm.toAlgHom
  let c := completionPadicAlgHom v w
  have hab : f.comp a = b.comp c := by
    apply AlgHom.ext
    intro z
    apply β.injective
    change β (f (α.symm z)) = β (β.symm (c z))
    rw [AlgEquiv.apply_symm_apply, ← h, AlgEquiv.apply_symm_apply]
    rfl
  let t := padicFieldAtWeilEquiv w (residuePrime_eq v w)
  let s : localWeilGroup (padicField w) →ₜ* localWeilGroup D := t.symm
  let r : localWeilGroup D →ₜ* localWeilGroup (padicField w) := t
  let W := completionWeilMap v w
  let B := extensionWeilMap D M b
  have heq : (W.comp s).comp (r.comp B) = W.comp B := by
    apply ContinuousMonoidHom.ext
    intro z
    change W (t.symm (t (B z))) = W (B z)
    rw [ContinuousMulEquiv.symm_apply_apply]
  change continuousRestrict (extensionWeilMap K M f)
      (continuousRestrict (extensionWeilMap J K a) x) =
    continuousRestrict (r.comp B) (continuousRestrict (W.comp s) x)
  rw [continuousRestrict_extensionWeilMap_comp, hab]
  calc
    _ = continuousRestrict B (continuousRestrict W x) :=
      (continuousRestrict_extensionWeilMap_comp J D M c b x).symm
    _ = _ := by
      change ((continuousRestrict B).comp (continuousRestrict W)) x =
        ((continuousRestrict (r.comp B)).comp (continuousRestrict (W.comp s))) x
      rw [continuousRestrict_comp, continuousRestrict_comp, heq]

/-- The comparison of the two restrictions in a completion square. -/
theorem completionWeilExactSquare : CompletionWeilExactSquareStatement.{u, uF, uE, uW} := by
  intro F E _ _ _ _ _ v w _ p _ K M hp hq α β f h x
  exact continuousRestrict_completionWeilTransport_square v w K M hp hq α β f h x

end Langlands.Global
