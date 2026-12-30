import Langlands.Stabilization.Local.Weighted.Expansions.FibreComparison
import Langlands.Stabilization.Local.Weighted.Expansions.ClassComparisonProof
import Langlands.Stabilization.Local.Weighted.Expansions.LocalCoefficientProof
import Langlands.Stabilization.Local.Weighted.Expansions.PowerChartProof
import Langlands.Stabilization.Local.Weighted.CentralComparisonProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof

/-! # Comparison on a single fibre by the common power chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer LocalField
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace FibreExpansion

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {O : Set (rationalPoints M.G)}
  {e : LocalWeightedDatum M (WeilAt F)} {A : AmbientTransfers X e}
  {D : StableFibres e.Y} {c : D.T} {Z : SourceParameters M O}
  {laws : DescentLaws.{0}} {H : CentralChart L O} {P : LocalPull A D c Z H.I} {N : ℕ}

/-- Near one, taking the common power introduces no new root walls. -/
private theorem regular_power {I : Type} [Fintype I] (hN : 0 < N) (S : Finset (I → ℤ)) :
    ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ α ∈ S, eval α a ≠ 1 → eval α (a ^ N) ≠ 1 := by
  refine (eventually_all_finset S).mpr fun α _ => ?_
  have hc : Continuous (fun a : Torus F I => (eval α a : F)) :=
    Units.continuous_val.comp (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _)
  have ht : Tendsto (fun a : Torus F I => ∑ j ∈ Finset.range N, (eval α a : F) ^ j)
      (𝓝 1) (𝓝 (N : F)) := by
    have hs : Continuous (fun a : Torus F I => ∑ j ∈ Finset.range N, (eval α a : F) ^ j) :=
      continuous_finsetSum _ fun j _ => hc.pow j
    simpa [LogGerm.eval] using hs.tendsto 1
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds (Nat.cast_ne_zero.mpr hN.ne'))]
    with a ha hα he
  have hp : eval α (a ^ N) = eval α a ^ N := by
    unfold LogGerm.eval
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.pow_apply, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast]
  have hz := geom_sum_mul (eval α a : F) N
  rw [← Units.val_pow_eq_pow_val, ← hp, he, Units.val_one, sub_self] at hz
  exact hα (Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)))

/-- Pull back the central translation and radius, retaining the numerator lattices. -/
private def powered (H : CentralChart L O) (hN : 0 < N) : CentralChart L O where
  I := H.I
  z := H.z.comp (powMonoidHom N)
  fixed a := H.fixed (a ^ N)
  measures a := H.measures (a ^ N)
  S := H.S
  nonzero := H.nonzero
  d a := H.d (a ^ N)
  radius := ((powerChart F H.I N hN).2.2.2.2.2 H.d H.radius).1
  bound := by
    obtain ⟨b, hb, h⟩ := H.bound
    have hp := powerChart F H.I N hN
    have ht : Tendsto (fun a : Torus F H.I => a ^ N) (𝓝 1) (𝓝 1) := hp.1.le
    refine ⟨b * residueNormalizedAbsoluteValue F (N : F), mul_pos hb
      ((residueNormalizedAbsoluteValue F).pos (Nat.cast_ne_zero.mpr hN.ne')), ?_⟩
    filter_upwards [ht.eventually h, hp.2.2.2.2.1] with a ha hrad
    rw [mul_assoc, ← hrad]
    exact ha
  n := H.n
  positive := H.positive
  greatest := H.greatest
  member := H.member
  contains := H.contains
  generic := by
    have ht : Tendsto (fun a : Torus F H.I => a ^ N) (𝓝 1) (𝓝 1) :=
      (powerChart F H.I N hN).1.le
    filter_upwards [ht.eventually H.generic, regular_power (F := F) hN H.S] with a ha h hgen
    exact ha (fun α hα => h α hα (hgen α hα))

/-- Descent evaluates on a single transfer by the integral at that index. -/
private theorem individual (C : ComparisonInputs t L) (i : C.E.Idx)
    (v : stableGeom (C.E.levi i).Y) :
    C.E.integral C.stable ((C.E.levi i).transfer.dualMap v.val) =
      (C.E.ambient i).individual (C.stable i) v.val := by
  classical
  let E := fun j => (C.E.levi j).entry
  let D := fun j => stableGeom (C.E.levi j).Y
  let B := fun j => (C.E.ambient j).individual (C.stable j)
  have he : C.E.transfer (Pi.single i v) = (C.E.levi i).transfer.dualMap v.val :=
    weightedFamilySum_single E D (fun j => (C.E.levi j).transfer.dualMap) i v
  rw [← he]
  exact (endoscopicIntegral_transfer E D B C.descends _).trans (weightedFamilySum_single E D B i v)

omit [CharZero F] in
/-- The domains used in the power-saving estimates avoid all root walls. -/
private theorem agree {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {d : Torus F I → ℝ} (hd : IsRadius d) {f f' g : Torus F I → ℂ}
    (he : GenericEq S f f') (hg : Equivalent S d f g) : Equivalent S d f' g := by
  obtain ⟨r, hr, hs⟩ := hg
  refine ⟨r, hr, fun b hb => ?_⟩
  obtain ⟨k, hk, h⟩ := hs b hb
  refine ⟨k, hk, ?_⟩
  filter_upwards [he, h] with a ha h' hdom
  have hreg (α) (hα : α ∈ S) : eval α a ≠ 1 := by
    intro h1
    have hp := hdom α hα
    rw [h1, Units.val_one, sub_self, map_zero] at hp
    exact (not_lt_of_ge (mul_nonneg hb.le (hd.1 a))) hp
  rw [Pi.sub_apply, ← ha hreg]
  exact h' hdom

/-- Transport a scalar expansion, using generic equality for the varying input
and exact equality for the constant. -/
private theorem pull_development (hN : 0 < N) (R : LocalCoefficient laws H P N)
    (g : Germ (atOne F H.I) ℂ ≃ₗ[ℂ] Germ (atOne F H.I) ℂ)
    (hg : ∀ f, g (germ F H.I f) = germ F H.I (fun a => f (a ^ N)))
    (u : ∀ J, R.row.Ambient J ≃ₗ[ℂ] ChartValue laws H J)
    (hu : ∀ J x f, (testCoefficient (U F H.S H.n J) (CentralChart.restriction L O laws)
      (u J x) f).val = g (testCoefficient (rationalU F N H.S H.n J)
        (orbitalTest Z.p (L.constant laws)) x f).val)
    (v : sourceOver M O) (W : Dist M.tests →ₗ[ℂ] Dist X.tests)
    {T : Type} [Fintype T] (mid : T → Torus F H.I → Dist X.tests)
    (ρ : ∀ J, R.row.Ambient J) (w : Torus F H.I → Dist X.tests) (w₀ : Dist X.tests)
    (he : ∀ᶠ a in 𝓝 (1 : Torus F H.I), (∀ α ∈ H.S, eval α a ≠ 1) →
      w a = W (moveInput H v.val a)) (h₀ : w₀ = W v.val)
    (dev : R.Develops w w₀ (fun f => ∑ i, germ F H.I fun a => mid i a f) ρ) :
    (powered H hN).Develops (laws := laws) v W
      (fun f => ∑ i, germ F H.I fun a => mid i (a ^ N) f) (fun J => u J (ρ J)) := by
  intro f
  obtain ⟨k, hk, h⟩ := dev f
  have hm : GenericEq H.S (fun a => w a f) (fun a => W (moveInput H v.val a) f) := by
    filter_upwards [he] with a ha hgen
    rw [ha hgen]
  refine ⟨fun a => k (a ^ N),
    (((powerChart F H.I N hN).2.2.2.2.2 H.d H.radius).2 H.S _ k).mp (agree H.radius hm hk), ?_⟩
  rw [h₀] at h
  have hh := congrArg g h
  simp only [map_add, map_sum, hg] at hh
  refine hh.trans (congrArg (fun x => germ F H.I (fun _ => W v.val f) +
    (∑ i, germ F H.I fun a => mid i (a ^ N) f) + x) ?_)
  exact Finset.sum_congr rfl fun J _ => (hu J (ρ J) f).symm

end FibreExpansion

open FibreExpansion in
set_option maxHeartbeats 2000000 in
/-- Construct the comparison generator at one fibre, compare all classes in the
absence of exceptions, and deduce both comparisons under the regular identity,
equisingular expansions and induction. -/
theorem fibreComparison : FibreComparisonStatement := by
  intro F _ _ _ _ _ X M t L U C laws i D c V
  obtain ⟨hs, ht, g, hg, hu⟩ := localCoefficient (C.E.ambient i) D c V.Z laws V.H V.P V.N V.pos V.R
  choose u hu using hu
  have hd : V.δ.val ∈ D.over c := ht.symm ▸ V.δ.property
  let v : sourceOver M V.O := ⟨(V.P.transfer.fibre V.δ).val,
    hs.symm ▸ (V.P.transfer.fibre V.δ).property⟩
  have hv : v.val = (C.E.levi i).transfer.dualMap V.δ.val := rfl
  have hc := classComparison M.tests V.Z.p (WeilAt F) F V.N V.pos V.H.I V.P.K
    (C.E.levi i).entry V.P.transfer V.R.row V.weights V.δ V.exceptional V.reduction
    V.H.greatest V.H.member V.H.contains
  have hi : (C.E.ambient i).individual (C.stable i) V.δ.val = C.E.integral C.stable v.val :=
    (individual C i ⟨V.δ.val, hd.1⟩).symm
  have hmove : ∀ᶠ a in 𝓝 (1 : Torus F V.H.I), (∀ α ∈ V.H.S, eval α a ≠ 1) →
      (C.E.ambient i).individual (C.stable i) (V.primed (torusMap V.P.mat a)).val =
        C.E.integral C.stable (moveInput V.H v.val a) := by
    filter_upwards [V.moves] with a ha hgen
    exact (individual C i (V.primed (torusMap V.P.mat a))).symm.trans
      (congrArg (C.E.integral C.stable) (ha hgen))
  let B : CentralPair U C laws v := {
    chart := powered V.H V.pos
    H := V.T
    middle := fun j => { V.middle j with coefficient := fun a => (V.middle j).coefficient (a ^ V.N) }
    ρ := fun J => u J (V.weights.rho J (V.P.transfer.fibre V.δ))
    σ := fun J => u J (V.reduction.rho J)
    lower := fun J hJ hne => congrArg (u J) (hc J hJ (.inl hne)).2.symm
    ordinary := pull_development V.pos V.R g hg u hu v C.invariant.integral
      (fun j a => (V.middle j).rows.invariant.integral ((V.middle j).coefficient a).val)
      _ _ _ (Eventually.of_forall fun _ _ => rfl) rfl V.ordinary
    endoscopic := pull_development V.pos V.R g hg u hu v (C.E.integral C.stable)
      (fun j a => (V.middle j).rows.E.integral (V.middle j).rows.stable ((V.middle j).coefficient a).val)
      _ _ _ hmove hi V.endoscopic }
  refine ⟨hd, ⟨V.O, v, hv, ⟨B⟩⟩, fun h J hJ => (hc J hJ (.inr h)).2, ?_⟩
  intro ih hex hreg
  obtain ⟨hclass, hconst⟩ := (centralComparisonLaws t L C U laws ih hex hreg).1 V.O v B
  exact ⟨fun J hJ => (u J).injective (hclass J hJ).symm, hi.trans hconst⟩

end Langlands.Stabilization.Local.Weighted.Expansions
