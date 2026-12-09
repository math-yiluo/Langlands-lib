import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Artinian.Module

/-! # Finiteness of the Weyl group of a θ-stable Cartan -/

noncomputable section

set_option autoImplicit false

open Polynomial

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

private theorem finite_aeval_roots {B : Type u} [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ B] [IsReduced B] {p : ℝ[X]} (hp : p.Monic) :
    Finite {x : B // aeval x p = 0} := by
  have : IsArtinianRing B := IsArtinianRing.of_finite ℝ B
  let K (i : MaximalSpectrum B) := B ⧸ i.asIdeal
  let (i : MaximalSpectrum B) : Field (K i) := Ideal.Quotient.field i.asIdeal
  let e : B ≃ₐ[ℝ] (∀ i, K i) := (IsArtinianRing.equivPi B).restrictScalars ℝ
  let S (i : MaximalSpectrum B) := {x : K i //
    (p.map (algebraMap ℝ (K i))).IsRoot x}
  have (i : MaximalSpectrum B) : Finite (S i) :=
    (finite_setOfPred_isRoot (hp.map (algebraMap ℝ (K i))).ne_zero).to_subtype
  let f (x : {x : B // aeval x p = 0}) (i : MaximalSpectrum B) : S i :=
    ⟨e x i, by
      let q := (Pi.evalAlgHom ℝ K i).comp e.toAlgHom
      change (p.map (algebraMap ℝ (K i))).eval (q x) = 0
      rw [eval_map_algebraMap, aeval_algHom_apply, x.property, map_zero]⟩
  exact Finite.of_injective f fun x y hxy =>
    Subtype.ext (e.injective (funext fun i => congrArg Subtype.val (congrFun hxy i)))

private theorem finite_algEnd {B : Type u} [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ B] [IsReduced B] :
    Finite (B →ₐ[ℝ] B) := by
  let b := Module.finBasis ℝ B
  let p i := (Algebra.lmul ℝ B (b i)).charpoly
  have (i : Fin (Module.finrank ℝ B)) : Finite {x : B // aeval x (p i) = 0} :=
    finite_aeval_roots (LinearMap.charpoly_monic _)
  let f (φ : B →ₐ[ℝ] B) (i : Fin (Module.finrank ℝ B)) :
      {x : B // aeval x (p i) = 0} :=
    ⟨φ (b i), by rw [aeval_algHom_apply, Algebra.aeval_self_charpoly_lmul, map_zero]⟩
  apply Finite.of_injective f
  intro φ ψ he
  apply AlgHom.toLinearMap_injective
  apply b.ext
  intro i
  exact congrArg Subtype.val (congrFun he i)

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The unital real algebra generated in the ambient algebra by the Cartan Lie algebra. -/
def cartanAlgebra (h : LieSubalgebra ℝ R.lieAlgebra) : Subalgebra ℝ A :=
  Algebra.adjoin ℝ (Set.range fun X : h => ((X : R.lieAlgebra) : A))

private theorem dagger_mem_cartanAlgebra {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) {x : A} (hx : x ∈ R.cartanAlgebra h) :
    R.dagger x ∈ R.cartanAlgebra h := by
  refine Algebra.adjoin_induction (p := fun y _ => R.dagger y ∈ R.cartanAlgebra h)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨X, rfl⟩
    have he : R.lieCartan X ∈ h.toSubmodule.map R.lieCartan := ⟨X, X.property, rfl⟩
    rw [hh.2] at he
    change -(R.daggerLie X) ∈ h.toSubmodule at he
    have hd : R.daggerLie X ∈ h := by
      change R.daggerLie X ∈ h.toSubmodule
      simpa only [neg_neg] using h.toSubmodule.neg_mem he
    exact Algebra.subset_adjoin ⟨⟨R.daggerLie X, hd⟩, rfl⟩
  · intro r
    rw [R.dagger.apply_algebraMap]
    exact (R.cartanAlgebra h).algebraMap_mem r
  · intro a b _ _ ha hb
    rw [R.dagger.apply_add]
    exact (R.cartanAlgebra h).add_mem ha hb
  · intro a b _ _ ha hb
    rw [R.dagger.apply_mul]
    exact (R.cartanAlgebra h).mul_mem hb ha

private theorem isMulCommutative_cartanAlgebra {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) : IsMulCommutative (R.cartanAlgebra h) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ _
  exact R.commute_of_mem_thetaStableCartan hh X.property Y.property

private theorem isReduced_cartanAlgebra {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) : IsReduced (R.cartanAlgebra h) := by
  let : IsMulCommutative (R.cartanAlgebra h) := R.isMulCommutative_cartanAlgebra hh
  refine ⟨fun x hx => Subtype.ext ?_⟩
  change (x : A) = 0
  by_contra hn
  have hc : Commute (R.dagger (x : A)) (x : A) :=
    setLike_mul_comm (R.dagger_mem_cartanAlgebra hh x.property) x.property
  have hf := hc.isNilpotent_mul_left (hx.map (R.cartanAlgebra h).val)
  have ht := LinearMap.isNilpotent_trace_of_isNilpotent
    ((LinearMap.isNilpotent_mulLeft_iff ℝ _).mpr hf)
  have hz : regularTrace A (R.dagger (x : A) * (x : A)) = 0 :=
    isNilpotent_iff_eq_zero.mp ht
  have hpos := involutionTraceForm_self_pos R.dagger_isPositive hn
  rw [involutionTraceForm_apply, hz, add_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

private def ambientConjugation : G →* A ≃ₐ[ℝ] A :=
  (MulSemiringAction.toAlgAut (G := ConjAct Aˣ) (R := ℝ) (A := A)).comp
    (ConjAct.toConjAct.toMonoidHom.comp R.toUnits)

private theorem ambientConjugation_coe (g : G) (X : R.lieAlgebra) :
    R.ambientConjugation g (X : A) = ((R.adjoint g X : R.lieAlgebra) : A) := by
  rw [R.coe_adjoint_apply]
  rfl

/-- The Weyl group of a θ-stable Cartan in inner type is finite. -/
theorem finite_cartanWeylGroup_of_thetaStable (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsThetaStableCartan h) :
    Finite (R.cartanWeylGroup h) := by
  let B := R.cartanAlgebra h
  let H := R.cartanSubgroup h
  let N := Subgroup.normalizer (H : Set R.zeroGroup)
  let : IsMulCommutative B := R.isMulCommutative_cartanAlgebra hh
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let : IsReduced B := R.isReduced_cartanAlgebra hh
  have := finite_algEnd (B := B)
  have hact (n : N) : ∀ x : B, R.ambientConjugation ((n : R.zeroGroup) : G) x ∈ B := by
    have hn := (R.mem_cartanNormalizer_iff hI hh.1
      (fun X hX Y hY => R.commute_of_mem_thetaStableCartan hh hX hY) n).mp n.property
    have hm : B ≤ B.comap (R.ambientConjugation ((n : R.zeroGroup) : G)).toAlgHom := by
      apply Algebra.adjoin_le_iff.mpr
      rintro _ ⟨X, rfl⟩
      change R.ambientConjugation ((n : R.zeroGroup) : G) (X : A) ∈ B
      rw [R.ambientConjugation_coe]
      have hX : R.adjoint ((n : R.zeroGroup) : G) (X : R.lieAlgebra) ∈ h := by
        have hx : R.adjoint ((n : R.zeroGroup) : G) (X : R.lieAlgebra) ∈
            R.conjSubalgebra ((n : R.zeroGroup) : G) h := ⟨X, X.property, rfl⟩
        rwa [hn] at hx
      exact Algebra.subset_adjoin ⟨⟨_, hX⟩, rfl⟩
    exact fun x => hm x.property
  let act (n : N) : B →ₐ[ℝ] B :=
    ((R.ambientConjugation ((n : R.zeroGroup) : G)).toAlgHom.comp B.val).codRestrict B (hact n)
  have hmul (n m : N) (x : A) :
      R.ambientConjugation (((n * m : N) : R.zeroGroup) : G) x =
        R.ambientConjugation ((n : R.zeroGroup) : G)
          (R.ambientConjugation ((m : R.zeroGroup) : G) x) := by
    simp only [Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply]
  have hfix (n : N) (hn : (n : R.zeroGroup) ∈ H) {x : A} (hx : x ∈ B) :
      R.ambientConjugation ((n : R.zeroGroup) : G) x = x := by
    let c := R.ambientConjugation ((n : R.zeroGroup) : G)
    change c x = x
    refine Algebra.adjoin_induction (p := fun y _ => c y = y) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨X, rfl⟩
      change R.ambientConjugation ((n : R.zeroGroup) : G) (X : A) = X
      rw [R.ambientConjugation_coe, R.mem_cartanSubgroup.mp hn X X.property]
    · exact c.commutes
    · intro a b _ _ ha hb
      rw [map_add, ha, hb]
    · intro a b _ _ ha hb
      rw [map_mul, ha, hb]
  have equal_iff (n m : N) :
      act n = act m ↔ QuotientGroup.leftRel (H.subgroupOf N) n m := by
    rw [QuotientGroup.leftRel_apply]
    have hm : n * (n⁻¹ * m) = m := mul_inv_cancel_left n m
    refine ⟨fun he => ?_, fun he => ?_⟩
    · change ((n⁻¹ * m : N) : R.zeroGroup) ∈ R.cartanSubgroup h
      apply R.mem_cartanSubgroup.mpr
      intro X hX
      apply Subtype.ext
      rw [← R.ambientConjugation_coe]
      apply (R.ambientConjugation ((n : R.zeroGroup) : G)).injective
      rw [← hmul n (n⁻¹ * m) (X : A), hm]
      let x : B := ⟨X, Algebra.subset_adjoin ⟨⟨X, hX⟩, rfl⟩⟩
      exact congrArg (fun f : B →ₐ[ℝ] B => ((f x : B) : A)) he.symm
    · apply AlgHom.ext
      intro x
      apply Subtype.ext
      change R.ambientConjugation ((n : R.zeroGroup) : G) x =
        R.ambientConjugation ((m : R.zeroGroup) : G) x
      rw [← hm, hmul, hfix (n⁻¹ * m) he x.property]
  let f : R.cartanWeylGroup h → (B →ₐ[ℝ] B) :=
    Quotient.lift act fun n m he => (equal_iff n m).mpr he
  apply Finite.of_injective f
  exact fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun n m he =>
    Quotient.sound ((equal_iff n m).mp he)

end Langlands.RealReductive.RealReductiveGroup
