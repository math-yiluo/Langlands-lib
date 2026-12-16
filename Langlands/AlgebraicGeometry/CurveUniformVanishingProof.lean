import Langlands.AlgebraicGeometry.CurveUniformVanishing
import Langlands.AlgebraicGeometry.SmoothReducedProof
import WeilConjectures.AlgebraicGeometry.AmpleTwistGlobalGeneration
import WeilConjectures.AlgebraicGeometry.Curve.ExistsAmpleOfDimLEOne
import WeilConjectures.AlgebraicGeometry.Modules.ProjectionFormula
import WeilConjectures.AlgebraicGeometry.EffectiveCartier
import WeilConjectures.AlgebraicGeometry.GlobalSectionsBijective
import WeilConjectures.AlgebraicGeometry.Cohomology.Exact
import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial

/-! # Proof of uniform vanishing of `H¹` for twists of a vector bundle on a curve -/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AlgebraicGeometry.CurveUniformVanishing

/-- On a noetherian scheme of dimension at most one, `H¹` of a quotient of a module with
vanishing `H¹` vanishes because `H²` of the kernel vanishes. -/
theorem subsingleton_H_one_of_epi {Y : Scheme.{u}} [IsNoetherian Y]
    (hY : topologicalKrullDim Y ≤ 1) {E G : Y.Modules} (φ : E ⟶ G) [Epi φ]
    [Subsingleton (E.H 1)] : Subsingleton (G.H 1) := by
  let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition _)
  have hS : S.ShortExact := .mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have : Subsingleton (S.X₁.H (1 + 1)) :=
    Modules.subsingleton_H_of_topologicalKrullDim_lt _
      (lt_of_le_of_lt hY (by exact_mod_cast (by norm_num : (1 : ℕ) < 2)))
  exact Modules.subsingleton_H_of_shortExact hS 1

section BaseChange

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (K : Type u) [Field K] [Algebra k K]

local notation "XK" =>
  pullback (X ↘ Spec (CommRingCat.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))

local notation "gK" =>
  pullback.fst (X ↘ Spec (CommRingCat.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))

lemma baseChange_smooth [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] :
    SmoothOfRelativeDimension 1 (XK ↘ Spec (.of K)) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd _ _))

lemma baseChange_isProper [IsProper (X ↘ Spec (.of k))] : IsProper (XK ↘ Spec (.of K)) :=
  inferInstanceAs (IsProper (pullback.snd _ _))

lemma baseChange_geometricallyConnected [GeometricallyConnected (X ↘ Spec (.of k))] :
    GeometricallyConnected (XK ↘ Spec (.of K)) :=
  inferInstanceAs (GeometricallyConnected (pullback.snd _ _))

lemma baseChange_globalSectionsBijective [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))] :
    GlobalSectionsBijective K XK := by
  have := baseChange_smooth (k := k) X K
  have := baseChange_isProper (k := k) X K
  have := baseChange_geometricallyConnected (k := k) X K
  have : Smooth (XK ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyReduced (XK ↘ Spec (.of K)) :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth _
  infer_instance

/-- Over `K`, if `F ⊗ P` is a quotient of a finite free module on `X`,
then `H¹(X_K, F_K ⊗ L) = 0` as soon as `deg L ≥ 2g - 1 + deg P`. -/
lemma subsingleton_H_one_baseChange [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    (F P : X.Modules) [P.IsInvertible] {I : Type u} [Finite I]
    (π : @Quiver.Hom X.Modules _ (SheafOfModules.free I) (F ⊗ P)) (hπ : Epi π)
    (L : (XK).Modules) [L.IsInvertible]
    (hdeg : 2 * (arithmeticGenus k X : ℤ) - 1 + P.degree k ≤ L.degree K) :
    Subsingleton (((Modules.pullback gK).obj F ⊗ L).H 1) := by
  have := baseChange_smooth (k := k) X K
  have := baseChange_isProper (k := k) X K
  have := baseChange_globalSectionsBijective (k := k) X K
  have := hπ
  have hdimXK : topologicalKrullDim (XK : Scheme.{u}) ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (XK ↘ Spec (.of K)) 1
  have : IsNoetherian (XK) := isNoetherian_of_locallyOfFiniteType (XK ↘ Spec (.of K))
  let G := Modules.pullback gK
  let PK := G.obj P
  have : PK.IsInvertible := inferInstance
  let M := PKᵛ ⊗ L
  have : M.IsInvertible := inferInstance
  -- `H¹(M) = 0` by degree
  have hM : Subsingleton (M.H 1) := by
    have hd : 2 * (arithmeticGenus K (XK) : ℤ) - 1 ≤ M.degree K := by
      have h₁ := Modules.degree_tensorObj (k := K) PKᵛ L
      have h₂ := Modules.degree_dual (k := K) PK
      have h₃ := Modules.degree_pullback (k := k) K P
      have h₄ := arithmeticGenus_pullback (k := k) (X := X) (K := K)
      simp only [M, PK, G] at h₁ h₂ ⊢
      rw [h₁, h₂, h₃, h₄]
      linarith
    exact (Module.finrank_zero_iff (R := K)).mp
      (Modules.finrankH_one_eq_zero_of_degree (k := K) M hd)
  -- the source of the epimorphism
  have := Modules.isEquivalence_tensorRight M
  let T := tensorRight M
  let U : X.Modules := SheafOfModules.unit _
  have : PreservesColimitsOfShape (Discrete I) G :=
    (Modules.pullbackPushforwardAdjunction gK).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let UK : (XK).Modules := G.obj U
  let e4 : (∐ fun _ : I => M) ≅ G.obj (SheafOfModules.free I) ⊗ M :=
    Sigma.mapIso (fun _ => (λ_ M).symm ≪≫ whiskerRightIso (Modules.pullbackObjUnitIso gK).symm M) ≪≫
      asIso (sigmaComparison T (fun _ : I => UK)) ≪≫
      T.mapIso (PreservesCoproduct.iso G (fun _ : I => U)).symm
  have : Subsingleton ((G.obj (SheafOfModules.free I) ⊗ M).H 1) := by
    have : Subsingleton ((∐ fun _ : I => M).H 1) := Modules.subsingleton_H_sigma _ 1
    exact Modules.subsingleton_H_of_iso e4 1
  -- the epimorphism
  obtain ⟨e1⟩ := Modules.nonempty_pullback_tensorObj_iso gK F P
  obtain ⟨e2⟩ := Modules.nonempty_tensorObj_dual_iso_unit PK
  let e3 : (G.obj F ⊗ PK) ⊗ (PKᵛ ⊗ L) ≅ G.obj F ⊗ L :=
    α_ _ _ _ ≪≫ whiskerLeftIso (G.obj F) ((α_ _ _ _).symm ≪≫ whiskerRightIso e2 L ≪≫ λ_ L)
  let φ : G.obj (SheafOfModules.free I) ⊗ M ⟶ G.obj F ⊗ L := (G.map π ≫ e1.hom) ▷ M ≫ e3.hom
  have : Epi (G.map π) := G.map_epi π
  have : Epi ((G.map π ≫ e1.hom) ▷ M) := T.map_epi (G.map π ≫ e1.hom)
  have : Epi φ := epi_comp _ _
  exact subsingleton_H_one_of_epi hdimXK φ

end BaseChange

theorem uniformVanishing : UniformVanishingStatement.{u} := by
  intro k _ X _ _ _ _ F r hF
  have hdimX : topologicalKrullDim X ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) 1
  obtain ⟨A, hA, hAmp⟩ := Modules.exists_isAmple_of_dim_le_one (X ↘ Spec (.of k)) hdimX
  have : F.IsFiniteType := hF.isFiniteType
  have : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) F := hF.isLocallyFree
  have : SheafOfModules.IsQuasicoherent F := by
    obtain ⟨q, hq, -⟩ := hF
    exact q.quasiCoherentData.isQuasicoherent
  obtain ⟨e₀, he₀⟩ := Modules.exists_finite_generatingSections_tensorPow_of_isAmple X A F hAmp
  obtain ⟨σ, hσ⟩ := he₀ e₀.toNat (Int.self_le_toNat e₀)
  refine ⟨2 * (arithmeticGenus k X : ℤ) - 1 + (A.tensorPow e₀.toNat).degree k, ?_⟩
  intro K _ _ L hL hdeg
  have : Finite σ.I := hσ.finite
  exact subsingleton_H_one_baseChange X K F (A.tensorPow e₀.toNat) σ.π σ.epi L hdeg

end Langlands.AlgebraicGeometry.CurveUniformVanishing
