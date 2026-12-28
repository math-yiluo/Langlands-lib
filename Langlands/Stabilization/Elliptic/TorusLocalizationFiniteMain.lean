import Langlands.Stabilization.Elliptic.TorusLocalizationFiniteNorm

/-! # Realization of a finite-place cup product by an adelic class -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative IsDedekindDomain
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois GaloisCohomology Endoscopy Endoscopy.LocalDuality TwistedConjugacy
open TransferFactor.Global LocalTorusComparison ClassFieldTheory.Global ClassFieldTheory.Local
open Global.AdelicFunctoriality Global.CompletionPadic
open scoped Global.AdelicFunctoriality.FiniteExtension
open ProfiniteCohomology BrauerComparison Representation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open GroupScheme.TorusPointsTensorGalois in
/-- A cocharacter representing the given local class computes its specified cup value and
recovers the class by the fundamental cocycle at the chosen level. -/
theorem finite_representative {L M : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Field M] [Algebra L M] [IsSepClosure L M]
    (S : CommGroupScheme (Spec (CommRingCat.of L))) (hS : IsTorus S.toGrp)
    (j : Rigid.Level L M) (u : j.Quot → j.Quot → Mˣ)
    (hu : Rigid.IsFundamentalCocycle (GaloisCohomology.Local.invariant L M) j u)
    (hY : ∀ σ : Gal(M/L), σ ∈ (j.subgroup : Subgroup _) →
      ∀ m : Rigid.Ylat L M S, torusAction L M S σ m = m)
    (χ : fixedDual (torusAction L M S)) (y : TorusH1 L M S) (d : ℂˣ)
    (h : HasTorusValue L M S χ y d) :
    ∃ lam : Rigid.Ylat L M S,
      Coinvariants.mk (torusAction L M S) lam ∈ Submodule.torsion ℤ (Coinvariants (torusAction L M S)) ∧
      χ.val (ofAdd lam) = d ∧
      ∃ (z : Cocycle Gal(M/L) (affinePoints S.toGrp (CommAlgCat.of L M)))
        (hz : IsLocallyConstant z.val), lcClass z hz = y ∧ z.val = Rigid.tateNakayamaCochain j u lam := by
  obtain ⟨e, he⟩ := Rigid.exists_isTorusClassMap (K := M) S hS
  obtain ⟨lam, hlam⟩ := Coinvariants.mk_surjective (torusAction L M S) (e y).toAdd.val
  obtain ⟨z, hz, hf, hc⟩ := Rigid.IsTorusClassMap.tateNakayama hS he j u hu hY (e y).toAdd lam hlam
  refine ⟨lam, hlam.symm ▸ (e y).toAdd.property, ?_, z, hz, ?_, hf⟩
  · have hv := (he χ y d).mpr h
    change onCoinvariants (torusAction L M S) χ (ofAdd (e y).toAdd.val) = d at hv
    rw [← hlam] at hv
    exact hv
  · exact hc.symm.trans (e.symm_apply_apply y)

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Compare a projected adelic cocycle to a cocycle in the base-changed point model. -/
theorem component_of_pointEquiv (L : Type) [Field L] [Algebra F L] (p : Adeles F →ₐ[F] L)
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (c : LocalTorusH1 F L T)
    {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} (hb : IsAdelicCocycle F T b)
    (z : Cocycle Gal(AlgebraicClosure L/L) (Lie.AffinePoints (atField F L T).toGrp (AlgebraicClosure L)))
    (hz : IsLocallyConstant z.val) (hc : lcClass z hz = classEquiv F L T c)
    (he : ∀ σ, pointEquiv F L T (projected F T L p j b σ) = z.val σ) :
    IsLocalComponent F L T p j b c := by
  refine ⟨localCocycle T L p j hb, localCocycle_isLocallyConstant T L p j hb, ?_, fun _ => rfl⟩
  apply (classEquiv F L T).injective
  rw [← hc]
  apply Subtype.ext
  exact congrArg (Quotient.mk _) (Subtype.ext (funext he))

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite
  completedAlgebra completedTower finiteVal finiteLocal finiteChar

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers F))
local notation "L" => v.adicCompletion F
local notation "M" => AlgebraicClosure (v.adicCompletion F)
local notation "S" => atField F (v.adicCompletion F) T
local notation "K" => AlgebraicClosure F

open scoped Classical in
/-- Realize the finite class at `v`, with trivial components elsewhere, and its prescribed
cup product using a single norm-zero cocharacter. -/
theorem finite_realization (hT : IsTorus T.toGrp) (i : Embeddings F)
    (κ : fixedDual (geometricAction F T)) (c : LocalTorusH1 F L T) (d : ℂˣ)
    (h : PairsAt T i κ (.inr v) (classEquiv F L T c) d) :
    ∃ a, (Pi.mulSingle v c, 1, a) ∈ graph F T ∧ HasAdelicTorusValue F T a κ d := by
  obtain ⟨E, -, hs⟩ := AdelicLocalization.split_larger F T hT ⊥
  have : NumberField E.1 := NumberField.of_module_finite F E.1
  let ιP : PlaceEmbeddings F K := ⟨fun p => i (.inr p), fun w => i (.inl w)⟩
  obtain ⟨u, hu⟩ := exists_completion_fundamental ιP E.1 v
  obtain ⟨lam, htor, hval, z, hz, hc, hf⟩ := finite_representative S (local_isTorus F L T hT)
    (completedLevel ιP E.1 v) (kalethaCocycle ιP E.1 v u) (kalethaCocycle_isFundamental ιP E.1 v u hu)
    (completedLevel_fixes T ιP E.1 v hT hs) (dualAt F T hT (.inr v) (i (.inr v)) κ)
    (classEquiv F L T c) d ((pairsAt_iff F T hT (.inr v) κ i _ d).mp h)
  obtain ⟨y, hy⟩ := (chart F L T (ιP.finite v) hT).surjective lam
  obtain ⟨x, hx⟩ := (cocharacterLattice.towerExtension_bijective F E.1 K T hs).2 y
  have hlam : chart F L T (ιP.finite v) hT (cocharacterLattice.towerExtension F E.1 K T x) = lam := by
    rw [hx]
    exact hy
  have hn := finite_norm_zero T ιP E.1 v hT hs x lam hlam htor
  obtain ⟨b, hb, hgv, hproj, hfin, hinf⟩ := finite_single T ιP E.1 v x u hs hn hu
  have hloc : IsLocalComponent F L T (adeleFiniteEvaluation F v) (ιP.finite v) b c := by
    refine component_of_pointEquiv T L _ _ c hb z hz hc fun σ => ?_
    rw [hf, hproj]
    exact finiteFormula_tateNakayama T ιP E.1 v hT hs u x lam hlam σ
  refine ⟨reduction F T b hb, ⟨b, hb, fun p => ?_, fun w => ?_, rfl⟩, ?_⟩
  · change IsFiniteComponent F T p b ((Pi.mulSingle v c : FiniteFamily F T) p)
    by_cases hp : p = v
    · subst p
      rw [Pi.mulSingle_eq_same]
      exact isLocalComponent_embedding F _ T _ hb (ιP.finite v) _ hloc
    · rw [Pi.mulSingle_eq_of_ne hp]
      exact isLocalComponent_embedding F _ T _ hb _ _ (hfin p hp)
  · exact isLocalComponent_embedding F _ T _ hb _ _ (hinf w.1)
  · have hd : d = κ.val (ofAdd (cocharacterLattice.towerExtension F E.1 K T x)) := by
      rw [← hval, ← hlam]
      exact pushFixed_apply (chart F L T (ιP.finite v) hT)
        (restrictDual (geometricAction F T) (decompositionMonoidHom L (ιP.finite v)) κ) _
    rw [hd]
    exact hgv κ

end Langlands.Stabilization.Elliptic.TorusTransfer
