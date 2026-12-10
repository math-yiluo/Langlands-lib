import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import WeilConjectures.TraceFormula.FibreModel

/-! # Finite field descent for points in the Frobenius correspondence -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

set_option autoImplicit false

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [Algebra k Ω]

/-- The projection of a geometric point fixed by a lift of the `j`-th Frobenius
power descends along any fixed embedding of the degree `j` extension of the
base field. The descended morphism is a point over the original base field. -/
def frobeniusFixedPointDescent {X₀ X : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k))
    (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω)) (hpr : pr ≫ f₀ = s ≫ Spec.algebraMap k Ω)
    {j : ℕ} (hj : j ≠ 0) {Fj : X ⟶ X}
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (y : fixedPoints s (𝟙 X) (𝟙 X) Fj) (e : FiniteField.galoisExtension k j →ₐ[k] Ω) :
    {a : Spec (.of (FiniteField.galoisExtension k j)) ⟶ X₀ //
      a ≫ f₀ = Spec.algebraMap k (FiniteField.galoisExtension k j) ∧
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a = y.1 ≫ pr} := by
  classical
  apply Classical.choice
  let E := FiniteField.galoisExtension k j
  let : Fintype k := Fintype.ofFinite k
  let : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  let ψ : Ω →+* Ω := (FiniteField.frobeniusAlgHom k Ω ^ j : Ω →ₐ[k] Ω).toRingHom
  have hy : y.1 ≫ Fj = y.1 := by
    simpa only [Category.comp_id] using y.2.2.symm
  have hs : y.1 ≫ s = 𝟙 _ := by
    simpa only [Category.id_comp] using y.2.1
  have hfixed : Spec.map (CommRingCat.ofHom ψ) ≫ y.1 ≫ pr = y.1 ≫ pr := by
    change Spec.map (CommRingCat.ofHom
      ((FiniteField.frobeniusAlgHom k Ω ^ j : Ω →ₐ[k] Ω) : Ω →+* Ω)) ≫
        (y.1 ≫ pr) = y.1 ≫ pr
    rw [← f₀.isFrobenius_modelFrobenius.comp_pow_eq_specMap_frobeniusAlgHom_pow
      f₀ (y.1 ≫ pr) j, Category.assoc, ← hFj, ← Category.assoc, hy]
  have he (z : Ω) (hz : ψ z = z) : z ∈ e.fieldRange.toSubfield := by
    change z ∈ Set.range e.toRingHom
    apply (FiniteField.pow_card_eq_self_iff_mem_range e.toRingHom).mp
    rwa [← Nat.card_eq_fintype_card, FiniteField.nat_card_galoisExtension k j hj,
      ← AlgebraicGeometry.ProEtale.CondensedRing.frobeniusAlgHom_pow_apply (k₀ := k) j z]
  obtain ⟨b, hb⟩ := Scheme.exists_specMap_algebraMap_comp_eq ψ e.fieldRange.toSubfield he
    (y.1 ≫ pr) hfixed
  let e' := AlgEquiv.ofInjectiveField e
  let eInv : ↥e.fieldRange.toSubfield →+* E := e'.symm.toRingHom
  let a := Spec.map (CommRingCat.ofHom eInv) ≫ b
  let ι := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hcomp : e.toRingHom.comp eInv = algebraMap ↥e.fieldRange.toSubfield Ω :=
    RingHom.ext fun x => congrArg Subtype.val (e'.apply_symm_apply x)
  have ha : ι ≫ a = y.1 ≫ pr := by
    change ι ≫ Spec.map (CommRingCat.ofHom eInv) ≫ b = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp, hb]
  have hflat : e.toRingHom.FaithfullyFlat := by
    algebraize [e.toRingHom]
    exact inferInstanceAs (Module.FaithfullyFlat E Ω)
  obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom e.toRingHom)).2 hflat
  let : Epi ι := Flat.epi_of_flat_of_surjective _
  refine ⟨⟨a, (cancel_epi ι).mp ?_, ha⟩⟩
  rw [← Category.assoc, ha, Category.assoc, hpr, ← Category.assoc, hs, Category.id_comp]
  change Spec.algebraMap k Ω = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.algebraMap k E
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (RingHom.ext fun x => (e.commutes x).symm)

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
