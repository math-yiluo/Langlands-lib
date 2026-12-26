import Langlands.Stabilization.Spectral.AdelicStableProjection
import Langlands.Stabilization.Spectral.StablePartsProof
import Langlands.Stabilization.Spectral.AdelicUnitSumProof

/-! # Stability on pairs via the outside level of the inserted test -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula.TwistedDiscrete Shimura Shimura.LevelHecke
  AdelicTwist.Stability

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram V : Finset (FinitePlace F)} {I : Type w}

/-- Recover the test on the displayed coordinates from its local factors. -/
theorem AdelicTwist.Stability.Decomposed.isUnitOff
    {h : ∀ u : Place F, PlaceGroupPoints F G u → ℂ} {f : D.Test}
    (hf : Decomposed K V h f) : IsUnitOff K.L V f.val := by
  let eval (x : InfiniteAdelicGroupPoints F G) (y : ∀ p : V, PlaceGroupPoints F G (.inr p.val)) :
      Place F → ℂ
    | .inl w => h (.inl w) (InfiniteAdelicGroupPoints.atPlace F G w x)
    | .inr p => if hp : p ∈ V then h (.inr p) (y ⟨p, hp⟩) else 0
  refine ⟨fun x y => ∏ u ∈ places V, eval x y u, ?_⟩
  funext x
  rw [hf x]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  congr 1
  apply Finset.prod_congr rfl
  rintro (w | p) hu
  · exact congrArg (h (.inl w)) (atInfinitePlace_eq_atPlace_infinite F G w x)
  · simp only [eval, dite_eq_left (Finset.inr_mem_disjSum.mp hu)]

/-- The image of the integrated operator lies in the outside fixed vectors. -/
theorem LeftSpherical.unramified {f : D.Test} (hf : LeftSpherical K V f)
    (π : AdelicOmegaRep.{0,v} D) (hn : π.integrated f ≠ 0) : π.UnramifiedOff K V := by
  have hex : ∃ t : π.V, π.integrated f t ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨t, ht⟩ := hex
  refine ⟨π.integrated f t, ht, ?_⟩
  intro x hx
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  change (l.comp (π.rho x)) (π.integrated f t) = l (π.integrated f t)
  rw [AdelicOmegaRep.integrated, (π.integrals f).choose_spec.2, (π.integrals f).choose_spec.2]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun y : AdelicGroupPoints F G => f.val y * l (π.rho y t)) x)
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  exact congrArg₂ (· * ·) (hf x hx y).symm
    (congrArg (fun T : π.V →L[ℂ] π.V => l (T t)) (map_mul π.rho x y).symm)

namespace AdelicSpectrum

variable {S : AdelicSpectrum.{v,w} D K ram I} {A : D.Stability} {a : I → ℂ}

/-- All levels are allowed because an outside Hecke insertion can expose new places. -/
def nullHull (S : AdelicSpectrum.{v,w} D K ram I) (A : D.Stability) : Set D.Test :=
  {f | S.values f ∈ S.valueSpan {g | ∃ W, ram ⊆ W ∧ g ∈ A.nullTests K W}}

private theorem insert_null (hi : S.SphericalInsertion V) (hV : ram ⊆ V)
    {f : D.Test} (hf : f ∈ A.nullTests K V) (b : LevelHeckeAlgebra ℂ (K.away V).subgroup) :
    ∃ g ∈ S.nullHull A, LeftSpherical K V g ∧ ∀ i c, (S.rep i).HasSphericalLabel K V c →
      (S.rep i).integrated g = c b • (S.rep i).integrated f := by
  obtain ⟨h, hh, u, hu, hz⟩ := hf
  obtain ⟨g, hl, hg, he⟩ := hi h f hh b
  refine ⟨g, Submodule.span_mono (Set.image_mono ?_) hg, hl, he⟩
  rintro t ⟨W, hW, k, hk, he'⟩
  exact ⟨W, hV.trans hW, k, hk, u, Finset.disjSum_mono (Finset.Subset.refl _) hW hu,
    by rwa [he' u hu]⟩

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D}

/-- Peaking preserves the span of trace vectors from all levels. -/
theorem RowPeaks.nullHull {rows : LocalRows F G} (hp : S.RowPeaks N rows)
    (hd : A.DetectedBy K rows) : S.AdmitsPeaks N (S.nullHull A) := by
  intro R hR ν hν hB
  obtain ⟨m, hm, h1, hlt, hprod⟩ := hp R hR ν hν hB
  refine ⟨m, ?_, h1, hlt⟩
  intro f hf
  obtain ⟨g, _, hg⟩ := hm f (Set.mem_univ _)
  refine ⟨g, ?_, hg⟩
  let W := S.valueSpan {t | ∃ V, ram ⊆ V ∧ t ∈ A.nullTests K V}
  change S.values g ∈ W
  rw [show S.values g = fun i => m (S.infinitesimal i) * S.values f i from
    funext fun i => (S.rep i).character_of_integrated_smul (hg i)]
  change S.values f ∈ W at hf
  refine Submodule.span_induction (p := fun x _ => (fun i => m (S.infinitesimal i) * x i) ∈ W)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨t, ⟨V, hV, h, ht, u, hu, hz⟩, rfl⟩
    by_cases ht' : t.val = 0
    · have hzero (i : I) : (S.rep i).integrated t = (0 : ℂ) • (S.rep i).integrated t := by
        rw [zero_smul]
        ext x
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
        intro l
        change l ((S.rep i).integrated t x) = l 0
        rw [AdelicOmegaRep.integrated, ((S.rep i).integrals t).choose_spec.2]
        simp [ht']
      have hz' (i : I) : S.values t i = 0 :=
        ((S.rep i).character_of_integrated_smul (hzero i)).trans (zero_mul _)
      simpa only [hz', mul_zero, Pi.zero_def] using W.zero_mem
    refine Submodule.span_mono (Set.image_mono ?_) (hprod V hV h t ht ht')
    rintro s ⟨hs, k, hk, hrow⟩
    refine ⟨V, hV, k, hk, u, hu, ?_⟩
    cases u with
    | inr p => rwa [hrow.1 p]
    | inl w =>
      apply (hd V k s hk hs _ hu).mpr
      intro r hr
      obtain ⟨T, he, hT⟩ := hrow.2 w
      obtain ⟨z, hzr⟩ := hT r hr
      rw [he, hzr, (hd V h t ht ht' _ hu).mp hz r hr, mul_zero]
  · simpa only [Pi.zero_apply, mul_zero, Pi.zero_def] using W.zero_mem
  · intro x y _ _ hx hy
    simpa only [Pi.add_apply, mul_add, Pi.add_def] using W.add_mem hx hy
  · intro z x _ hx
    simpa only [Pi.smul_def, smul_eq_mul, mul_left_comm] using W.smul_mem z hx

end AdelicSpectrum

private theorem character_separation {B : Type*} [Semiring B] [Algebra ℂ B]
    {u : (B →ₐ[ℂ] ℂ) → ℂ} (hs : (Function.support u).Finite)
    (hz : ∀ b : B, ∑' c, u c * c b = 0) (c : B →ₐ[ℂ] ℂ) : u c = 0 := by
  classical
  by_contra hc
  apply hc
  apply linearIndependent_iff'.mp (linearIndependent_algHom_toLinearMap ℂ B ℂ)
    hs.toFinset u _ c (hs.mem_toFinset.mpr hc)
  apply LinearMap.ext
  intro b
  have hb := hz b
  rw [tsum_eq_sum (s := hs.toFinset)] at hb
  · simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      AlgHom.toLinearMap_apply, LinearMap.zero_apply] using hb
  · intro d hd
    have hzero : u d = 0 := by simpa [Function.mem_support] using hd
    rw [hzero, zero_mul]

/-- Only the constituents visible on the original and inserted tests need
outside fixed vectors. -/
theorem adelicStableProjection : AdelicStableProjectionStatement.{v,w} := by
  intro F _ _ G _ _ _ D K ram I S A N a V hV
  refine ⟨fun _ _ h => h.isUnitOff, fun _ h i => h.unramified (S.rep i), ?_, ?_⟩
  · intro rows hd hp hi ha
    have hz : ∀ f ∈ S.nullHull A, S.trace a f = 0 := by
      intro f hf
      refine S.trace_eq_zero_of_values_mem ha.1 ?_ hf
      rintro g ⟨W, hW, hg⟩
      exact ha.2 W hW g hg
    have htypes := adelicTestTypes D K
    have hsep := (adelicMultiplierSeparation S N a ha.1 (S.nullHull A)
      (fun f _ => htypes.2.1 f) (fun f _ => htypes.1 f) (hp.nullHull hd) hz).1
    intro ν c f hf
    have hu := hf.choose_spec.1.isUnitOff
    refine character_separation (u := fun d => S.trace (S.part a V ν d) f)
      (((adelicUnitSum S N a ha.1 f).2 V hV hu).2.1 ν).1 ?_ c
    intro b
    obtain ⟨g, hg, hl, he⟩ := AdelicSpectrum.insert_null hi hV hf b
    have hs := AdelicSpectrum.sum_at_test ha.1 hV g (fun i => hl.unramified (S.rep i)) ν
    exact (tsum_congr (S.trace_part_of_hecke he a ν)).symm.trans
      (hs.2.tsum_eq.trans (hsep g hg ν))
  · rintro ha h f hf
    have hu := hf.choose_spec.1.isUnitOff
    rw [← ((adelicUnitSum S N a ha f).2 V hV hu).2.2.2.tsum_eq]
    simp only [fun ν c => h ν c f hf, tsum_zero]

end Langlands.Stabilization.Spectral
