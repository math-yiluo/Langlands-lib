import Langlands.Stabilization.Descent.ParameterReduction

/-! # Stability and equality by summing over localization fibres -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

theorem Input.stable_of_sums {A : Input F V} {α : Type*} {s : Set α}
    {d : α → Dist A.ordinary} {v : Dist A.ordinary} (h : SumsOn s d v)
    (hd : ∀ x ∈ s, A.IsStable (d x)) : A.IsStable v := by
  intro f hf
  change v (show A.ordinary.Q from f) = 0
  rw [← h.2, finsum_mem_eq_sum _ h.1, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun x hx =>
    LinearMap.mem_ker.mp (hd x (h.1.mem_toFinset.mp hx).1 hf)

private theorem same_sum {T U : Tests.{0,0}} {α β : Type} (ht : T = U) (hp : α = β)
    {s : Set α} {t : Set β} (hs : HEq s t) {d : α → Dist T} {e : β → Dist U}
    {v : Dist T} {w : Dist U} (hd : SumsOn s d v) (he : SumsOn t e w)
    (h : ∀ x y, HEq x y → HEq (d x) (e y)) : HEq v w := by
  subst U β
  obtain rfl := eq_of_heq hs
  have hde : d = e := funext fun x => eq_of_heq (h x x HEq.rfl)
  subst e
  exact heq_of_eq (hd.2.symm.trans he.2)

namespace System.Parameters

theorem parameterReduction : ParameterReductionStatement.{u} := by
  intro F _ _ V S P ha he hs
  have atClass (i : S.I) (O : (S.input i).Class)
      (h : ∀ x ∈ (P.data i).fibre O, P.AE i x = (P.data i).invariant x) :
      S.AE i O = (S.input i).invariant O :=
    (he i O).2.symm.trans ((finsum_mem_congr rfl h).trans (ha i O).2)
  refine ⟨?_, fun h i O => atClass i O (fun x _ => h i x), atClass⟩
  intro hc h
  refine ⟨fun i O => Input.stable_of_sums (hs i O) (fun x _ => h.1 i x), ?_⟩
  intro i j hij O R hOR
  obtain ⟨ht, hf⟩ := hc i j hij
  exact same_sum hij.2.1 ht (hf O R hOR) (hs i O) (hs j R) (h.2 i j hij)

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
