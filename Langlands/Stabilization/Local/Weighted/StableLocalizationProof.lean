import Langlands.Stabilization.Local.Weighted.StableLocalizationStatement
import Langlands.Endoscopy.GeometricTransfer.CentralTranslation
import Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # Stable fibres by finite clopen localization -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private shiftReps from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation

namespace StableLocalization

private theorem split_support {A : Tests.{0,0}} {X T : Type} [TopologicalSpace T]
    [ZeroDimensionalSpace T] [T2Space T] (P : ClopenTests A X T) (H : Submodule ℂ (Dist A))
    (h : ∀ V (hv : IsClopen V), ∀ δ ∈ H, (P.project hv).dualMap δ ∈ H)
    {S : Set T} (hs : S.Finite) :
    H ⊓ P.supported S ≤ ⨆ c, H ⊓ P.supported {c} := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simp only [P.supported_empty, inf_bot_eq, bot_le]
  | @insert c S hc hs ih =>
    obtain ⟨V, hv, hcv, hvs⟩ := exists_isClopen_mem_of_isOpen hs.isClosed.isOpen_compl
      (show c ∈ Sᶜ from hc)
    rintro δ ⟨hδ, hsup⟩
    let v := (P.project hv).dualMap δ
    have hvH : v ∈ H := h V hv δ hδ
    have hv₁ : v ∈ P.supported {c} := by
      intro f hf
      change δ (A.classOf (P.cut hv f)) = 0
      apply hsup
      intro x hx
      rw [P.cut_fn]
      by_cases hV : P.point x ∈ V
      · rw [indicator_of_mem (show x ∈ P.point ⁻¹' V from hV)]
        exact hf x ((mem_insert_iff.mp hx).resolve_right (hvs hV))
      · exact indicator_of_notMem (show x ∉ P.point ⁻¹' V from hV) _
    have hv₂ : δ - v ∈ P.supported S := by
      intro f hf
      change δ (A.classOf f) - δ (A.classOf (P.cut hv f)) = 0
      rw [← map_sub, ← map_sub]
      apply hsup
      intro x hx
      rw [map_sub, Pi.sub_apply, P.cut_fn]
      apply sub_eq_zero.mpr
      by_cases hV : P.point x ∈ V
      · exact (indicator_of_mem (show x ∈ P.point ⁻¹' V from hV) _).symm
      · rw [indicator_of_notMem (show x ∉ P.point ⁻¹' V from hV)]
        exact hf x ((mem_insert_iff.mp hx).resolve_left (fun he => hV (he.symm ▸ hcv)))
    have h₁ : v ∈ ⨆ t, H ⊓ P.supported {t} := Submodule.mem_iSup_of_mem c ⟨hvH, hv₁⟩
    exact (sub_add_cancel δ v) ▸ Submodule.add_mem _ (ih ⟨H.sub_mem hδ hvH, hv₂⟩) h₁

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

/-- A stable row is the sum of the ordinary rows over the chosen rational
representatives of the stable class. -/
private theorem sum_row (R : StableSource M) (p : Regular M.α) :
    stableRow M.tests (sourceRows M R) p = ∑ r ∈ (R.classes p).reps, M.tests.eval r := by
  simp only [stableRow, sourceRows, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  erw [Finsupp.linearCombination_single, one_smul]

/-- The sum of orbital integrals over a transversal of the rational classes in
a stable class does not depend on the transversal. -/
private theorem same_sum (R : StableSource M) (p : Regular M.α)
    (T : StableRepresentatives M.α p) (f : SchwartzBruhat (rationalPoints M.G)) :
    ∑ t ∈ (R.classes p).reps, M.tests.orbital t f = ∑ r ∈ T.reps, M.tests.orbital r f := by
  let A := R.classes p
  let B := rationalTwist M.α
  choose r hr x hx using fun t ht => T.covers _ (A.stable t ht)
  refine Finset.sum_bij r hr ?_ ?_ ?_
  · intro t ht u hu he
    apply A.unique _ ht _ hu ((x t ht)⁻¹ * x u hu)
    have rev : B.conj (x t ht)⁻¹ t.val = (r t ht).val := by
      rw [← hx t ht, ← B.conj_mul, mul_inv_cancel]
      exact (B.centralizer _).one_mem
    rw [TwistedSpace.conj_mul, rev, he, hx u hu]
  · intro s hs
    obtain ⟨t, ht, y, hy⟩ := A.covers _ (T.stable s hs)
    refine ⟨t, ht, T.unique _ (hr t ht) _ hs (x t ht * y) ?_⟩
    rw [TwistedSpace.conj_mul, hx, hy]
  · intro t ht
    have h := (Source.index_normalized_conj R.coherent orbitalCharacter M.d _ _ _ (hx t ht)).2
    simp only [R.trivial, MonoidHom.one_apply, inv_one, Units.val_one, one_smul] at h
    exact LinearMap.congr_fun h f

private theorem cut_row (R : StableSource M) (D : StableClassParameter M) {V : Set D.T}
    (hv : IsClopen V) (p : Regular M.α) (f : M.tests.Q) :
    stableRow M.tests (sourceRows M R) p ((sourceTests M.d D.P).project hv f) =
      if D.P.value p.val ∈ V then stableRow M.tests (sourceRows M R) p f else 0 := by
  have he (r : Regular M.α) (hr : r ∈ (R.classes p).reps) :
      (sourceTests M.d D.P).index r = D.P.value p.val :=
    ((D.classes p.val r.val (M.D.model p).semisimple (M.D.model r).semisimple).mpr
      ((R.classes p).stable r hr)).symm
  erw [sum_row, LinearMap.sum_apply, LinearMap.sum_apply]
  split
  · next hp =>
    refine Finset.sum_congr rfl fun r hr => ?_
    exact ((sourceTests M.d D.P).eval_project hv f r).trans (ite_eq_left ((he r hr).symm ▸ hp))
  · next hp =>
    refine Finset.sum_eq_zero fun r hr => ?_
    exact ((sourceTests M.d D.P).eval_project hv f r).trans (ite_eq_right ((he r hr).symm ▸ hp))

private theorem localize (R : StableSource M) (D : StableClassParameter M) (V : Set D.T)
    (hv : IsClopen V) (δ : Dist M.tests) (hδ : δ ∈ stableSourceGeom M R) :
    D.localize hv δ ∈ stableSourceGeom M R := by
  constructor
  · obtain ⟨O, hO, h⟩ := hδ.1
    refine ⟨O, hO, ?_⟩
    intro f hf
    let P := sourceTests M.d D.P
    change δ (M.tests.classOf (P.cut hv f)) = 0
    apply h
    intro x hx
    change P.fn (P.cut hv f) x = 0
    rw [P.cut_fn]
    by_cases hV : P.point x ∈ V
    · rw [indicator_of_mem (show x ∈ P.point ⁻¹' V from hV)]
      exact hf x hx
    · exact indicator_of_notMem (show x ∉ P.point ⁻¹' V from hV) _
  · apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    apply (Submodule.mem_dualAnnihilator _).mp hδ.2 ((sourceTests M.d D.P).project hv f)
    rw [stableKernel, Submodule.mem_iInf]
    intro p
    refine (cut_row R D hv p f).trans ?_
    split
    · exact (Submodule.mem_iInf _).mp hf p
    · rfl

private theorem decompose (R : StableSource M) (D : StableClassParameter M) :
    stableSourceGeom M R = ⨆ c, stableSourceOver M R (D.fibre c) := by
  apply le_antisymm
  · intro δ hδ
    obtain ⟨S, hs, hS⟩ := sourceGeom_support M D.P hδ.1
    have h := split_support (sourceTests M.d D.P) (stableSourceGeom M R) (localize R D) hs
    suffices hle : (⨆ c, stableSourceGeom M R ⊓ (sourceTests M.d D.P).supported {c}) ≤
        ⨆ c, stableSourceOver M R (D.fibre c) from hle (h ⟨hδ, hS⟩)
    refine iSup_le fun c => le_iSup_of_le c ?_
    have he := supported_eq_onSet id (sourceTests M.d D.P) D.P.value (fun _ => rfl) {c}
    have hpre : D.P.value ⁻¹' {c} = overSemisimple M.α (D.fibre c) :=
      D.jordan.preimage (fun s hss => by simp [StableClassParameter.fibre, hss])
    rw [hpre] at he
    rintro v ⟨⟨hgeom, hst⟩, hv⟩
    exact ⟨⟨hgeom, he ▸ hv⟩, hst⟩
  · exact iSup_le fun _ _ hv => ⟨hv.1.1, hv.2⟩

private theorem translate_row (R : StableSource M) (z : centralPoints M.G)
    (hz : CentralTranslation.Measures M z) (p : Regular M.α) (f : M.tests.Q) :
    stableRow M.tests (sourceRows M R) p (CentralTranslation.invariantMap hz f) =
      stableRow M.tests (sourceRows M R) (CentralTranslation.regular M.α z p) f := by
  obtain ⟨b, rfl⟩ := M.tests.kernel.mkQ_surjective f
  let q := CentralTranslation.regular M.α z p
  erw [sum_row, sum_row, LinearMap.sum_apply, LinearMap.sum_apply]
  change ∑ r ∈ (R.classes p).reps, M.tests.orbital r (CentralTranslation.source M z b) =
    ∑ r ∈ (R.classes q).reps, M.tests.orbital r b
  rw [same_sum R q (shiftReps z.property (R.classes p)) b]
  change _ = ∑ r ∈ (R.classes p).reps.map (CentralTranslation.regular M.α z), M.tests.orbital r b
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun r _ => (CentralTranslation.source_orbital hz r b).symm

end StableLocalization

open StableLocalization in
theorem stableLocalizationLaws : StableLocalizationLaws := by
  intro F _ _ _ _ M R
  refine ⟨fun D => ⟨localize R D, decompose R D⟩, fun z hz => ⟨translate_row R z hz, ?_⟩⟩
  intro O δ hδ
  refine ⟨CentralTranslation.source_mem hz hδ.1, (Submodule.mem_dualAnnihilator _).mpr ?_⟩
  intro f hf
  apply (Submodule.mem_dualAnnihilator _).mp hδ.2 (CentralTranslation.invariantMap hz f)
  rw [stableKernel, Submodule.mem_iInf]
  intro p
  exact (translate_row R z hz p f).trans
    ((Submodule.mem_iInf _).mp hf (CentralTranslation.regular M.α z p))

end Langlands.Stabilization.Local.Weighted
