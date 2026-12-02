import Langlands.MathlibBase
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import WeilConjectures.WeilSheaf.CondensedModelFiniteLevelColimit

/-! # Descent of Frobenius-invariant continuous maps -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.ProEtale

variable {k : Type u} [Field k] [Fintype k] {U : Scheme.{u}} (t : U ⟶ Spec (.of k))

/-- Every continuous map fixed by geometric Frobenius descends uniquely along the
geometric-fibre projection. -/
def GeometricFiberFrobeniusContinuousMapDescent (A : Type*) [TopologicalSpace A] : Prop :=
  ∀ s : C(t.geometricFiber, A),
    (∀ x, s (t.geometricGaloisFrobenius.asIso.hom x) = s x) →
      ∃! a : C(U, A), ∀ x, a (t.geometricFiberProj x) = s x

variable [CompactSpace U] [QuasiSeparatedSpace U]

private lemma factorsThrough_of_locallyConstant_frobenius {A : Type*} [Nonempty A]
    (s : t.geometricFiber → A) (hloc : IsLocallyConstant s)
    (hfix : ∀ x, s (t.geometricGaloisFrobenius.asIso.hom x) = s x) :
    Function.FactorsThrough s t.geometricFiberProj := by
  obtain ⟨K, a, -, ha⟩ := t.exists_isLocallyConstant_comp_geometricFiberToFiniteLevel hloc
  have := K.2
  let π := t.geometricFiberToFiniteLevel K.1.val
  have hπ (x : t.geometricFiber) : a (π x) = s x := congrFun ha x
  have hFr (y : t.finiteLevel K.1) : a (t.finiteLevelFrobenius K.1 y) = a y := by
    obtain ⟨x, rfl⟩ := π.surjective y
    have h := congrArg (fun g : t.geometricFiber ⟶ t.finiteLevel K.1 ↦ g x)
      (t.geometricGaloisFrobenius_hom_comp_geometricFiberToFiniteLevel K.1.val)
    simp only [Scheme.Hom.comp_apply] at h
    rw [← h, hπ, hπ, hfix]
  have hpow (m : ℕ) (y : t.finiteLevel K.1) : a (t.finiteLevelFrobeniusPow K.1 m y) = a y := by
    induction m generalizing y with
    | zero => rw [t.finiteLevelFrobeniusPow_zero, hFr]
    | succ m ih => rw [t.finiteLevelFrobeniusPow_succ, Scheme.Hom.comp_apply, ih, hFr]
  have hfinite : Function.FactorsThrough a (t.finiteLevelProj K.1) := by
    intro y z hyz
    let q := t.finiteLevelProj K.1
    let g := pullback.fst q q
    let h := pullback.snd q q
    obtain ⟨V, hcover, hV⟩ := AlgebraicGeometry.ProEtale.isGaloisAction_finiteLevelFrobeniusPow
      t K.1 _ g h pullback.condition
    obtain ⟨b, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback y z hyz
    obtain ⟨m, hm⟩ := hcover b
    have he := congrArg (fun φ : (V m : Scheme) ⟶ t.finiteLevel K.1 ↦ φ ⟨b, hm⟩) (hV m)
    change h b = t.finiteLevelFrobeniusPow K.1 m.down (g b) at he
    change a (g b) = a (h b)
    rw [he, hpow]
  intro x y he
  rw [← hπ x, ← hπ y]
  refine hfinite ?_
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    t.geometricFiberToFiniteLevel_comp_finiteLevelProj]
  exact he

/-- A Frobenius-invariant continuous map from the geometric fibre of a quasi-compact,
quasi-separated scheme over a finite field to a totally separated space descends uniquely. -/
theorem existsUnique_continuousMap_geometricFiber_of_frobenius {A : Type*} [TopologicalSpace A]
    [TotallySeparatedSpace A] : GeometricFiberFrobeniusContinuousMapDescent t A := by
  classical
  intro s hfix
  have hf : Function.FactorsThrough s t.geometricFiberProj := by
    intro x y hxy
    by_contra hn
    obtain ⟨V, hV, hx, hy⟩ := exists_isClopen_of_totally_separated hn
    let χ := LocallyConstant.ofIsClopen (hV.preimage s.continuous)
    have hinv (z : t.geometricFiber) : χ (t.geometricGaloisFrobenius.asIso.hom z) = χ z := by
      change (if s (t.geometricGaloisFrobenius.asIso.hom z) ∈ V then (0 : Fin 2) else 1) =
        if s z ∈ V then 0 else 1
      rw [hfix]
    have hd := factorsThrough_of_locallyConstant_frobenius t χ χ.isLocallyConstant hinv hxy
    change (if s x ∈ V then (0 : Fin 2) else 1) = if s y ∈ V then 0 else 1 at hd
    exact hy (by simpa [hx] using hd)
  have hp : Topology.IsQuotientMap t.geometricFiberProj := Flat.isQuotientMap_of_surjective _
  let a := hp.lift s hf
  have ha (x : t.geometricFiber) : a (t.geometricFiberProj x) = s x :=
    ContinuousMap.congr_fun (hp.lift_comp s hf) x
  refine ⟨a, ha, fun b hb ↦ ContinuousMap.ext fun u ↦ ?_⟩
  obtain ⟨x, rfl⟩ := t.geometricFiberProj.surjective u
  exact (hb x).trans (ha x).symm

open PadicAlgCl

/-- Invariant locally finite `ℚ̄_ℓ`-valued functions descend along the geometric-fibre projection.
The continuous descent has range contained in the range of the original function, so it remains
locally finite. -/
theorem existsUnique_locallyFiniteFunctions_geometricFiber_of_frobenius (ℓ : ℕ) [Fact ℓ.Prime]
    (s : locallyFiniteFunctions ℓ t.geometricFiber)
    (hfix : locallyFiniteFunctionsComp ℓ t.geometricGaloisFrobenius.asIso.hom.base.hom s = s) :
    ∃! a : locallyFiniteFunctions ℓ U,
      locallyFiniteFunctionsComp ℓ t.geometricFiberProj.base.hom a = s := by
  have hfix' (x : t.geometricFiber) : s.1 (t.geometricGaloisFrobenius.asIso.hom x) = s.1 x :=
    congrArg (fun f : locallyFiniteFunctions ℓ t.geometricFiber ↦ f.1 x) hfix
  obtain ⟨a, ha, hu⟩ := existsUnique_continuousMap_geometricFiber_of_frobenius t s.1 hfix'
  have hrange : Set.range a ⊆ Set.range s.1 := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := t.geometricFiberProj.surjective y
    exact ⟨x, (ha x).symm⟩
  have := finiteDimensional_span_range_of_mem_locallyFiniteFunctions s.2
  refine ⟨⟨a, mem_locallyFiniteFunctions_of_finiteDimensional
    (Submodule.finiteDimensional_of_le (Submodule.span_mono hrange))⟩,
    Subtype.ext (ContinuousMap.ext ha), fun b hb ↦ ?_⟩
  exact Subtype.ext (hu b.1 fun x ↦
    congrArg (fun f : locallyFiniteFunctions ℓ t.geometricFiber ↦ f.1 x) hb)

end Langlands.ProEtale
