import Langlands.Ngo.Counting.OrbitCupChange
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.Algebra.BrauerComparison.RegularClass

/-! # Comparison of finite cup data for two separable closures -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open Langlands.BrauerComparison Langlands.GaloisCohomology Langlands.GaloisCohomology.Local
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting
open Endoscopy.LocalDuality Endoscopy.StableOrbit
universe u
namespace CupChange

variable (F E K K' : Type u) [Field F] [Field E] [Field K] [Field K']
    [Algebra F E] [Algebra F K] [Algebra F K'] [Algebra E K] [Algebra E K']
    [IsScalarTower F E K] [IsScalarTower F E K'] [IsGalois F E]
    (T : CommGroupScheme (Spec (.of F))) (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (e : K ≃ₐ[F] K') (he : ∀ x, e (algebraMap E K x) = algebraMap E K' x)
    (r : TorusH1 F K T ≃* TorusH1 F K' T) (hr : CarriesOrbitCocycles e T r)

include he in
private theorem restr (σ : Gal(K/F)) : (e.autCongr σ).restrictNormal E = σ.restrictNormal E := by
  ext x
  apply (algebraMap E K').injective
  rw [AlgEquiv.restrictNormal_commutes, ← he, ← he, AlgEquiv.restrictNormal_commutes]
  change e (σ (e.symm (e _))) = _
  rw [e.symm_apply_apply]

omit [IsGalois F E] in
include he in
private theorem extend (x : affinePoints T.toGrp (CommAlgCat.of F E)) :
    affinePointMap T.toGrp (CommAlgCat.ofHom e.toAlgHom) (GaloisPoint.relativeExtend F E K T.toGrp x) =
      GaloisPoint.relativeExtend F E K' T.toGrp x := by
  have h : CommAlgCat.ofHom (IsScalarTower.toAlgHom F E K) ≫ CommAlgCat.ofHom e.toAlgHom =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom F E K') := by
    ext a
    exact he a
  rw [GaloisPoint.relativeExtend, GaloisPoint.relativeExtend, ← MonoidHom.comp_apply,
    ← affinePointMap_comp, h]

include he hr in
private theorem splitting (s : TensorH1 F E T ≃* TorusH1 F K T) (hs : IsSplittingMap F E K T s) :
    IsSplittingMap F E K' T (s.trans r) := by
  intro z
  obtain ⟨c, hc, hcz, hsc⟩ := hs z
  obtain ⟨d, hd, hcd, hrd⟩ := hr c hc
  refine ⟨d, hd, ?_, ?_⟩
  · intro τ
    obtain ⟨σ, rfl⟩ := e.autCongr.surjective τ
    rw [hcd, hcz, restr F E K K' e he, extend F E K K' T e he]
  · rw [MulEquiv.trans_apply, hsc, hrd]

include hE he in
private theorem transport (ξ : fixedDual (torusAction F K T)) :
    ∃! ξ', SameFiniteParameter F E K K' T ξ ξ' := by
  let f := cocharacterLattice.towerExtension F E K T
  let g := AddEquiv.ofBijective (cocharacterLattice.towerExtension F E K' T)
    (cocharacterLattice.towerExtension_bijective F E K' T hE)
  let χ := ξ.val.comp (f.comp g.symm.toAddMonoidHom).toMultiplicative
  have hg (ν) : χ (ofAdd (g ν)) = ξ.val (ofAdd (f ν)) := by
    change ξ.val (ofAdd (f (g.symm (g ν)))) = _
    rw [g.symm_apply_apply]
  have hc : χ ∈ fixedDual (torusAction F K' T) := by
    intro τ y
    obtain ⟨σ, rfl⟩ := e.autCongr.surjective τ
    obtain ⟨ν, rfl⟩ := g.surjective y
    have h1 : f (torusAction F E T (σ.restrictNormal E) ν) = torusAction F K T σ (f ν) :=
      cocharacterLattice.towerExtension_galois F E K T hE _ _
        (fun a => (σ.restrictNormal_commutes E a).symm) ν
    have h2 : g (torusAction F E T (σ.restrictNormal E) ν) =
        torusAction F K' T (e.autCongr σ) (g ν) := by
      rw [← restr F E K K' e he σ]
      exact cocharacterLattice.towerExtension_galois F E K' T hE _ _
        (fun a => ((e.autCongr σ).restrictNormal_commutes E a).symm) ν
    rw [← h2, hg, hg, h1, ξ.property]
  refine ⟨⟨χ, hc⟩, hg, ?_⟩
  intro ψ hψ
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  obtain ⟨ν, hν⟩ := g.surjective x.toAdd
  exact (congrArg (fun a => ψ.val (ofAdd a)) hν.symm).trans
    ((hψ ν).trans ((hg ν).symm.trans (congrArg (fun a => χ (ofAdd a)) hν)))

variable [FiniteDimensional F E] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsSepClosure F K] [IsSepClosure F K']

private theorem sameInvariant : finiteInvariant F E K = finiteInvariant F E K' := by
  ext x
  let := Classical.decEq Gal(E/F)
  obtain ⟨A, t, rfl⟩ := exists_relativeClass_eq (K := F) (L := E) x
  simp only [finiteInvariant, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [← brauerContinuousEquiv_at_chart F K A E t, ← brauerContinuousEquiv_at_chart F K' A E t]
  exact (invariant_brauerEquiv F K (Brauer.classOf A)).trans
    (invariant_brauerEquiv F K' (Brauer.classOf A)).symm

include he hr in
private theorem carry (ξ : fixedDual (torusAction F K T)) (ξ' : fixedDual (torusAction F K' T))
    (hξ : SameFiniteParameter F E K K' T ξ ξ') (y : TorusH1 F K T) (v : ℂˣ)
    (h : HasTorusValueOver F E K T ξ y v) : HasTorusValueOver F E K' T ξ' (r y) v := by
  obtain ⟨m, hm, χ, hχ, b, hb, z, hy, hz⟩ := h
  refine ⟨m.trans r, splitting F E K K' T e he r hr m hm, χ, ?_, b, hb, z, congrArg r hy, ?_⟩
  · exact fun ν => (hχ ν).trans (hξ ν).symm
  · rw [← sameInvariant F E K K']
    exact hz

include hT in
private theorem uniqueValue (ξ : fixedDual (torusAction F K T)) (y : TorusH1 F K T)
    {v w : ℂˣ} (hv : HasTorusValue F K T ξ y v) (hw : HasTorusValue F K T ξ y w) : v = w := by
  obtain ⟨d, hd, _⟩ := (torusDuality F K T hT).1.2.2.1
  exact ((hd ξ y v).mpr hv).symm.trans ((hd ξ y w).mpr hw)

private theorem finiteDuality : FiniteTorusDuality.{u} :=
  finiteTorusDuality Tate.freeTensorCup Tate.normZeroCocycle finiteTensor finiteInvariantStatement
    localTateClass exponentialCup torusSplitting

end CupChange

/-- Common finite coordinates transport both the fixed parameter and its cup values. -/
theorem orbitCupChange : OrbitCupChangeStatement.{u} := by
  intro F E K K' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T hT hE e he r hr ξ
  refine ⟨CupChange.transport F E K K' T hE e he ξ, ?_⟩
  intro ξ' hξ y v
  obtain ⟨d, hd⟩ := (CupChange.finiteDuality F E K T hT hE).2
  let w := torsionRestriction (torusAction F K T) ξ (d y)
  have hv : HasTorusValueOver F E K T ξ y w := hd ξ y
  have hv' := CupChange.carry F E K K' T e he r hr ξ ξ' hξ y w hv
  have h : HasTorusValue F K T ξ y w := ⟨E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hE, hv⟩
  have h' : HasTorusValue F K' T ξ' (r y) w := ⟨E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hE, hv'⟩
  constructor
  · intro hx
    rw [CupChange.uniqueValue F K T hT ξ y hx h]
    exact h'
  · intro hx
    rw [CupChange.uniqueValue F K' T hT ξ' (r y) hx h']
    exact h

end Langlands.Ngo.Counting
