import Langlands.AlgebraicGeometry.Modules.StalkPullback
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Length
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Restriction to a completion for a finite-length stalk -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.Defect
open Modules

private lemma completion_tensor {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsLocalRing A] {M : Type u} [AddCommGroup M] [Module A M]
    (h : IsFiniteLength A M) (e : AdicCompletion (maximalIdeal A) A ≃+* B)
    (he : ∀ a, e (algebraMap A _ a) = algebraMap A B a) :
    Function.Bijective (fun m : M => (1 : B) ⊗ₜ[A] m) := by
  obtain ⟨hn, ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  have : Module.Finite A M := inferInstance
  let I := maximalIdeal A
  have : IsPrecomplete I M := by
    let s : ℕ →o (Submodule A M)ᵒᵈ :=
      ⟨fun n => I ^ n • (⊤ : Submodule A M),
       fun _ _ h => Submodule.smul_mono_left (Ideal.pow_le_pow_right h)⟩
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes s
    refine ⟨fun f hf => ⟨f n, fun m => ?_⟩⟩
    rcases le_total m n with l|l
    · exact hf l
    · have eq : I ^ n • (⊤ : Submodule A M) = I ^ m • (⊤ : Submodule A M) := hn m l
      rw [← eq]
      exact (hf l).symm
  have : IsAdicComplete I M := IsAdicComplete.mk
  let i := (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).symm
  let j := TensorProduct.congr (AlgEquiv.ofRingEquiv (f := e) he).toLinearEquiv
    (LinearEquiv.refl A M)
  have eq : (fun m : M => (1 : B) ⊗ₜ[A] m) = j ∘ i ∘ AdicCompletion.of I M := by
    funext m
    simp [i, j]
  rw [eq]
  exact j.bijective.comp (i.bijective.comp (AdicCompletion.of_bijective I M))

variable {B : Type u} [CommRing B] [IsLocalRing B] {S D : Scheme.{u}}

private lemma closed_germ_bijective (M : (Spec (.of B)).Modules) :
    Function.Bijective (M.presheaf.germ ⊤ (closedPoint B) trivial) := by
  constructor
  · intro a b hab
    obtain ⟨U, hU, i, j, hij⟩ := M.presheaf.germ_eq (U := ⊤) (V := ⊤)
      (closedPoint B) trivial trivial a b hab
    obtain rfl : U = ⊤ := closed_point_mem_iff.mp hU
    rw [Subsingleton.elim i.op (𝟙 _), Subsingleton.elim j.op (𝟙 _), M.presheaf.map_id] at hij
    exact hij
  · intro a
    obtain ⟨U, hU, b, hb⟩ := M.presheaf.exists_germ_eq a
    obtain rfl : U = ⊤ := closed_point_mem_iff.mp hU
    exact ⟨b, hb⟩

private lemma pullback_unit_germ (d : D ⟶ S) (x : D) (M : S.Modules) (s : Γ(M, ⊤)) :
    letI := (d.stalkMap x).hom.toAlgebra
    let η := (Scheme.Modules.pullbackPushforwardAdjunction d).unit.app M
    StalkPullback.pullbackStalkTensorEquiv d x M
        (((Scheme.Modules.pullback d).obj M).presheaf.germ ⊤ x trivial (η.app ⊤ s)) =
      (1 : D.presheaf.stalk x) ⊗ₜ[S.presheaf.stalk (d x)]
        (show stalk M (d x) from M.presheaf.germ ⊤ (d x) trivial s) := by
  let := (d.stalkMap x).hom.toAlgebra
  let adj₁ := ((Scheme.Modules.pullbackPushforwardAdjunction d).comp
    (StalkAdjunction.adjunction x)).ofNatIsoRight (StalkPullback.skyscraperPushforwardIso d x)
  let adj₂ := (StalkAdjunction.adjunction (d x)).comp
    (ModuleCat.extendRestrictScalarsAdj (d.stalkMap x).hom)
  have eq := Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ M
  let N := (ModuleCat.extendScalars (d.stalkMap x).hom).obj ((stalkFunctor (d x)).obj M)
  let P := (ModuleCat.restrictScalars (d.stalkMap x).hom).obj N
  have e := congrArg (fun k : M ⟶ StalkAdjunction.skyscraper (d x) P =>
    k.app ⊤ s ⟨trivial⟩) eq
  exact congrArg (Langlands.Scheme.Modules.extendScalarsAlgebraEquiv
    (S.presheaf.stalk (d x)) (D.presheaf.stalk x) ((stalkFunctor (d x)).obj M)) e

/-- On a completed local base the pullback of a module with finite-length stalk
has global sections identified with that stalk, compatibly with germs. -/
theorem completed_germ [IsLocallyNoetherian S] (d : Spec (.of B) ⟶ S) (M : S.Modules)
    (hd : let A := S.presheaf.stalk (d (closedPoint B))
          ∃ e : AdicCompletion (maximalIdeal A) A ≃+* B,
            ∀ a, e (algebraMap A _ a) = (Scheme.stalkClosedPointTo d).hom a)
    (h : IsFiniteLength (S.presheaf.stalk (d (closedPoint B))) (stalk M (d (closedPoint B)))) :
    ∃ i : stalk M (d (closedPoint B)) ≃ Γ((Scheme.Modules.pullback d).obj M, ⊤),
      ∀ s : Γ(M, ⊤), i (M.presheaf.germ ⊤ _ trivial s) =
        ((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app M).app ⊤ s := by
  let x := closedPoint B
  let A := S.presheaf.stalk (d x)
  let R := (Spec (.of B)).presheaf.stalk x
  let := (d.stalkMap x).hom.toAlgebra
  obtain ⟨e, he⟩ := hd
  let j := (stalkClosedPointIso (.of B)).commRingCatIsoToRingEquiv
  have h' : ∀ a, (e.trans j.symm) (algebraMap A _ a) = algebraMap A R a := by
    intro a
    exact (congrArg j.symm (he a)).trans (j.symm_apply_apply _)
  let i := Equiv.ofBijective _ (completion_tensor (A := A) (B := R) h (e.trans j.symm) h')
  let t := (StalkPullback.pullbackStalkTensorEquiv d x M).toEquiv
  let g := Equiv.ofBijective _ (closed_germ_bijective ((Scheme.Modules.pullback d).obj M))
  refine ⟨i.trans (g.trans t).symm, fun s => ?_⟩
  exact (g.trans t).symm_apply_eq.mpr (pullback_unit_germ d x M s).symm

end Langlands.AlgebraicGeometry.Defect
