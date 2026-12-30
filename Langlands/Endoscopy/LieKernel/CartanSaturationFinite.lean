import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.LieKernel.WeylLinear
import Langlands.Algebra.NilpotentAdjointEulerElement
import Mathlib.RingTheory.Artinian.Module

/-! # Finitely many restrictions on the centre of a slice -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.CartanSaturation.Descent

open LieAlgebra Weighted _root_.Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- Roots in an Artinian algebra form a finite set modulo nilpotents. -/
private theorem finite_of_roots {A : Type*} [CommRing A] [Algebra F A]
    [FiniteDimensional F A] {X : Type*} (f : X → A) {p : _root_.Polynomial F} (hp : p ≠ 0)
    (hf : ∀ x, aeval (f x) p = 0)
    (hsep : ∀ x y, IsNilpotent (f x - f y) → x = y) : Finite X := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  let R (I : PrimeSpectrum A) := A ⧸ I.asIdeal
  let S (I : PrimeSpectrum A) := {a : R I | (p.map (algebraMap F (R I))).IsRoot a}
  have (I : PrimeSpectrum A) : Finite (S I) :=
    finite_setOfPred_isRoot (_root_.Polynomial.map_ne_zero hp)
  let g : X → ∀ I, S I := fun x I => ⟨Ideal.Quotient.mkₐ F I.asIdeal (f x), by
    change eval _ _ = 0
    rw [eval_map, ← aeval_def, aeval_algHom_apply, hf, map_zero]⟩
  refine Finite.of_injective g fun x y h => hsep x y ?_
  rw [← mem_nilradical, PrimeSpectrum.nilradical_eq_iInf, Ideal.mem_iInf]
  exact fun I => Ideal.Quotient.eq.mp (congrArg Subtype.val (congrFun h I))

variable [FiniteDimensional F L] [IsKilling F L] {T : Submodule F L}

/-- The nilpotent cone meets an abelian centralizer with complementary adjoint
range only at zero. -/
private theorem eq_zero_of_nilpotent (hT : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    {y : L} (hy : (ad F L y).ker = T) (hd : lieDiscriminant F y ≠ 0)
    {x : L} (hx : x ∈ T) (hn : IsNilpotent (ad F L x)) : x = 0 := by
  obtain ⟨h, hh⟩ := Langlands.exists_lie_eq_of_isNilpotent_ad x hn
  have hc : IsCompl T (ad F L y).range := hy ▸ WeylLinear.isCompl_ker_range hd
  have hm : h ∈ T ⊔ (ad F L y).range := hc.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hm
  rw [add_lie, hT v hv x hx, zero_add] at hh
  have hy' : y ∈ T := hy ▸ LinearMap.mem_ker.mpr (lie_self y)
  have hr : ⁅x, w⁆ ∈ (ad F L y).range := WeylLinear.lie_mem_range (hT x hx y hy') hw
  rw [← lie_skew x w, hh] at hr
  exact Submodule.disjoint_def.mp hc.disjoint x hx ((ad F L y).range.neg_mem_iff.mp hr)

open scoped IsMulCommutative in
private theorem finite_fibre (hT : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    {y : L} (hy : (ad F L y).ker = T) (hd : lieDiscriminant F y ≠ 0) (z : L) :
    Finite {x : L // x ∈ T ∧ (ad F L x).charpoly = (ad F L z).charpoly} := by
  let A := Algebra.adjoin F (ad F L '' T)
  have : IsMulCommutative A := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ _
    have h := congrArg (ad F L) (hT v hv w hw)
    rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h
    exact h
  let X := {x : L // x ∈ T ∧ (ad F L x).charpoly = (ad F L z).charpoly}
  let f : X → A := fun x => ⟨ad F L x.val, Algebra.subset_adjoin ⟨_, x.2.1, rfl⟩⟩
  refine finite_of_roots f (LinearMap.charpoly_monic (ad F L z)).ne_zero ?_ ?_
  · intro x
    apply (show Function.Injective A.val from Subtype.val_injective)
    rw [← aeval_algHom_apply, map_zero, ← x.2.2]
    exact LinearMap.aeval_self_charpoly _
  · intro v w hn
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine eq_zero_of_nilpotent hT hy hd (T.sub_mem v.2.1 w.2.1) ?_
    rw [map_sub]
    exact hn.map A.val

/-- Only finitely many inverse restrictions to the centre are needed among
transporters whose image of the parameter space contains that centre. -/
theorem finite_representatives (hT : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    {y : L} (hy : (ad F L y).ker = T) (hd : lieDiscriminant F y ≠ 0)
    (H : LieSubalgebra F L) :
    ∃ I : Finset (L ≃ₗ⁅F⁆ L), (∀ e ∈ I, ∀ t ∈ T, e t ∈ H) ∧
      ∀ e : L ≃ₗ⁅F⁆ L, (∀ t ∈ T, e t ∈ H) →
        (∀ c ∈ center F H, e.symm (c : L) ∈ T) →
        ∃ a ∈ I, ∀ c ∈ center F H, a.symm (c : L) = e.symm (c : L) := by
  classical
  let Z := center F H
  let b := Module.finBasis F Z
  let v : Z →ₗ[F] L := H.incl.toLinearMap.comp Z.incl.toLinearMap
  let S := {e : L ≃ₗ⁅F⁆ L // (∀ t ∈ T, e t ∈ H) ∧ ∀ c ∈ Z, e.symm (c : L) ∈ T}
  let Y (i : Fin (Module.finrank F Z)) :=
    {x : L // x ∈ T ∧ (ad F L x).charpoly = (ad F L (v (b i))).charpoly}
  have (i : Fin (Module.finrank F Z)) : Finite (Y i) := finite_fibre hT hy hd (v (b i))
  let r : S → ∀ i, Y i := fun e i => ⟨e.val.symm (v (b i)),
    e.2.2 _ (b i).property, CartanCompact.charpoly_ad_lieEquiv F e.val.symm _⟩
  let a (i : Set.range r) : S := i.property.choose
  have hI := Set.finite_range (fun i => (a i).val)
  let I := hI.toFinset
  refine ⟨I, ?_, ?_⟩
  · intro e he
    obtain ⟨i, rfl⟩ := hI.mem_toFinset.mp he
    exact (a i).2.1
  intro e he hc
  let e' : S := ⟨e, he, hc⟩
  let i : Set.range r := ⟨r e', e', rfl⟩
  have hi : r (a i) = r e' := i.property.choose_spec
  refine ⟨(a i).val, hI.mem_toFinset.mpr ⟨i, rfl⟩, ?_⟩
  have heq : (a i).val.symm.toLinearEquiv.toLinearMap.comp v =
      e.symm.toLinearEquiv.toLinearMap.comp v :=
    b.ext fun j => congrArg Subtype.val (congrFun hi j)
  exact fun c h => LinearMap.congr_fun heq ⟨c, h⟩

end Langlands.Endoscopy.LieKernel.CartanSaturation.Descent
