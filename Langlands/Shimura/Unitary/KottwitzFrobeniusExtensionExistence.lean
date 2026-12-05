import Langlands.Shimura.Unitary.KottwitzTestDatumInputStatements
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedDegree
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedFrobenius
import Langlands.Galois.Local.UnramifiedCriterionProof
import Langlands.LocalField.CanonicalTransport
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-! # Unramified extensions with their arithmetic Frobenius -/

noncomputable section

set_option autoImplicit false

open IsLocalRing Langlands.LocalGalois Langlands.LocalGalois.Separable
open Langlands.ClassFieldTheory.Local Langlands.Weil.Local

universe uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzDual

/-- In every positive degree, the unramified extension embeds in the chosen algebraic closure
and its arithmetic Frobenius agrees there with the inverse of `geometricFrobenius`. -/
theorem frobeniusExtensionExistence : FrobeniusExtensionExistenceStatement.{uU} := by
  intro p _ r hr
  let F := PadicField.rational p
  let : TopologicalSpace ℚ_[p] := F.canonicalTopologicalData.topology
  let : ValuativeRel ℚ_[p] := F.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField ℚ_[p] := F.canonicalTopologicalData.localField
  let : NontriviallyNormedField ℚ_[p] := localNormedField ℚ_[p]
  let := localNormedField_ultrametric ℚ_[p]
  let := localNormedField_complete ℚ_[p]
  let Ω := AlgebraicClosure ℚ_[p]
  let S := separableClosure ℚ_[p] Ω
  let E := finiteUnramifiedFieldOfDegree ℚ_[p] r hr
  let : FiniteDimensional ℚ_[p] E := finiteUnramifiedFieldOfDegree_finiteDimensional ℚ_[p] r hr
  let : IsGalois ℚ_[p] E := finiteUnramifiedFieldOfDegree_isGalois ℚ_[p] r hr
  have hE : ArithmeticUnramified ℚ_[p] E := finiteUnramifiedFieldOfDegree_unramified ℚ_[p] r hr
  have hdeg : Module.finrank ℚ_[p] E = r := finiteUnramifiedFieldOfDegree_finrank ℚ_[p] r hr
  let ι : E →ₐ[ℚ_[p]] Ω := S.val.comp E.val
  let restrict (σ : Gal(Ω/ℚ_[p])) : Gal(E/ℚ_[p]) := (σ.restrictNormal S).restrictNormal E
  have hcomm (σ : Gal(Ω/ℚ_[p])) (x : E) : ι (restrict σ x) = σ (ι x) :=
    (congrArg S.val ((σ.restrictNormal S).restrictNormal_commutes E x)).trans
      (σ.restrictNormal_commutes S (E.val x))
  let i := (residueInclusion ℚ_[p] Ω S).comp (residueInclusion ℚ_[p] (SeparableClosure ℚ_[p]) E)
  have hres (σ : Gal(Ω/ℚ_[p])) (y : ResidueField (extensionIntegers ℚ_[p] E)) :
      i (residueHom ℚ_[p] E (restrict σ) y) = residueHom ℚ_[p] Ω σ (i y) := by
    change residueInclusion ℚ_[p] Ω S (residueInclusion ℚ_[p] (SeparableClosure ℚ_[p]) E
      (residueHom ℚ_[p] E ((σ.restrictNormal S).restrictNormal E) y)) = _
    rw [residueHom_restrict, residueHom_restrict]
    rfl
  let φ := finiteUnramifiedFrobenius ℚ_[p] E hE
  let σ : Gal(Ω/ℚ_[p]) := (geometricFrobenius p).symm
  have hφ : restrict σ = φ := by
    apply finiteUnramified_residueHom_injective ℚ_[p] E hE
    ext y
    apply i.injective
    change i (residueHom ℚ_[p] E (restrict σ) y) = i (residueHom ℚ_[p] E φ y)
    rw [hres, finiteUnramifiedFrobenius_residue, map_pow]
    have hcard : Nat.card (ResidueField (baseIntegers ℚ_[p])) =
        F.canonicalTopologicalData.residueCardinality :=
      Nat.card_congr (localResidueEquiv ℚ_[p]).toEquiv
    rw [hcard]
    exact KottwitzDual.residueHom_inv_localGeometricFrobenius F (i y)
  let M : LocalClassField.FiniteIntermediateExtension ℚ_[p] :=
    ⟨IntermediateField.lift E, (IntermediateField.liftAlgEquiv E).toLinearEquiv.finiteDimensional⟩
  have hI : F.absoluteInertia F.canonicalTopologicalData ≤ M.field.fixingSubgroup := by
    intro τ hτ
    have hτres : residueHom ℚ_[p] Ω τ = 1 := hτ
    have hfix : restrict τ = 1 := by
      apply finiteUnramified_residueHom_injective ℚ_[p] E hE
      ext y
      apply i.injective
      change i (residueHom ℚ_[p] E (restrict τ) y) = i (residueHom ℚ_[p] E 1 y)
      simpa only [hτres, map_one, AlgEquiv.one_apply] using hres τ y
    apply (IntermediateField.mem_fixingSubgroup_iff M.field τ).2
    intro z hz
    obtain ⟨x, hx⟩ := (IntermediateField.liftAlgEquiv E).surjective ⟨z, hz⟩
    have hx' : ι x = z := congrArg Subtype.val hx
    simpa only [hfix, AlgEquiv.one_apply, hx'] using (hcomm τ x).symm
  let lift : ULift.{uU} E ≃ₐ[ℚ_[p]] E := ULift.algEquiv
  let : FiniteDimensional ℚ_[p] (ULift.{uU} E) := lift.symm.toLinearEquiv.finiteDimensional
  let L : PadicField.{uU} p := PadicField.ofField (ULift.{uU} E)
  let τ : L.Carrier ≃ₐ[ℚ_[p]] L.Carrier := lift.symm.autCongr φ
  have hτ (x : L.Carrier) : lift (τ x) = φ (lift x) :=
    lift.apply_symm_apply _
  refine ⟨⟨L, L.canonicalTopologicalData, ?_, ι.comp lift.toAlgHom, τ, ?_, ?_⟩⟩
  · let M₀ := M.asPadicField (p := p)
    have hram : F.canonicalTopologicalData.ramificationIndex =
        M₀.canonicalTopologicalData.ramificationIndex :=
      (PadicField.absoluteInertia_le_extensionGaloisMap_range_iff_ramificationIndex_eq F M₀
        (intermediateEmbedding F M)).mp ((PadicField.absoluteInertia_le_fixingSubgroup_iff F M).mp hI)
    have hbase := F.canonicalTopologicalData.ramificationIndex_mul_residueDegree
    change _ = Module.finrank ℚ_[p] ℚ_[p] at hbase
    rw [Module.finrank_self] at hbase
    have hbase' : F.canonicalTopologicalData.ramificationIndex = 1 :=
      Nat.eq_one_of_dvd_one ⟨_, hbase.symm⟩
    let e₀ := lift.toRingEquiv.trans (IntermediateField.liftAlgEquiv E).toRingEquiv
    let : Algebra ℚ_[p] M₀.Carrier := M₀.algebra
    let e : L.Carrier ≃ₐ[ℚ_[p]] M₀.Carrier :=
      { toRingEquiv := e₀
        commutes' := fun _ => rfl }
    have he : M₀.canonicalTopologicalData.ramificationIndex =
        L.canonicalTopologicalData.ramificationIndex := by
      unfold PadicField.TopologicalData.ramificationIndex
      rw [← map_natCast e, PadicField.CanonicalTransport.ord_map L M₀ e]
    exact he.symm.trans (hram.symm.trans hbase')
  · refine ⟨inferInstance, lift.toLinearEquiv.finrank_eq.trans hdeg, inferInstance, ?_, ?_⟩
    · calc
        orderOf τ = orderOf φ := lift.symm.autCongr.orderOf_eq φ
        _ = Nat.card Gal(E/ℚ_[p]) :=
          orderOf_eq_card_of_forall_mem_zpowers (finiteUnramifiedFrobenius_generates ℚ_[p] E hE)
        _ = r := (IsGalois.card_aut_eq_finrank ℚ_[p] E).trans hdeg
    · intro x hx
      have hx' : φ (lift x) = lift x := (hτ x).symm.trans (congrArg lift hx)
      have hxE := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ_[p]) (lift x)).2 (fun g => by
        obtain ⟨n, rfl⟩ :=
          Subgroup.mem_zpowers_iff.mp (finiteUnramifiedFrobenius_generates ℚ_[p] E hE g)
        exact MulAction.mem_fixedBy_zpow (g := φ) (a := lift x) hx' n)
      obtain ⟨a, ha⟩ := hxE
      exact ⟨a, lift.injective ((lift.commutes a).trans ha)⟩
  · intro x
    change ι (lift (τ x)) = σ (ι (lift x))
    rw [hτ, ← hφ]
    exact hcomm σ (lift x)

end Langlands.Shimura.KottwitzLocal
