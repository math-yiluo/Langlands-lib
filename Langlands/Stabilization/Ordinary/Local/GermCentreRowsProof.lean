import Langlands.Stabilization.Ordinary.Local.GermCentreRows
import Langlands.Stabilization.Ordinary.Local.GermCentreCutProof
import Langlands.Stabilization.Ordinary.Local.RowGermCoordinatesProof
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation

/-! # Detection on a rational part of a stable fibre -/

open CategoryTheory Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

private theorem centre_detection {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M)
    (D : GermCentre M) : Detects M.tests (regularNear M.tests D.index {D.c}) L.L.regular := by
  classical
  intro q hq
  rw [regularNear, nhdsSet_singleton] at hq
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hq
  obtain ⟨V, hV, hc, hsub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hW
  let U := D.param.P.pull hV
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective q
  have hz : U.cut f ∈ M.tests.kernel := by
    apply leviSeparation X.G M.G X.α M.α L.L M.D M.d
    intro i
    change M.tests.orbital i.val (U.cut f) = 0
    erw [U.normalized M.d]
    exact ite_eq_right_iff.mpr fun hi => hw (show i.val ∈ D.index ⁻¹' W from hsub hi) i.property
  change (∀ᶠ i in regularNear M.tests D.index {D.c}, M.tests.eval i (M.tests.kernel.mkQ f) = 0)
  rw [regularNear, nhdsSet_singleton]
  refine mem_comap.mpr ⟨V, hV.isOpen.mem_nhds hc, ?_⟩
  intro i hi
  let f' : M.tests.Test := U.cut f
  change f' ∈ M.tests.kernel at hz
  rw [Tests.kernel, Submodule.mem_iInf] at hz
  have hz' : M.tests.orbital i f' = 0 := hz i
  dsimp only [f'] at hz'
  erw [U.normalized M.d, ite_eq_left (show i.val ∈ U.carrier from hi)] at hz'
  exact hz'

private theorem germ_detects_space (A : Tests.{0,0}) (H K : Filter A.Index) (h : K ≤ H)
    [FiniteDimensional ℂ (LocalTests A H)] (V : Set A.Index) (hv : Detects A K V)
    (g b : Dist A →ₗ[ℂ] Dist A) (hb : IsGerm A K b)
    (he : ∀ᶠ i in K, b (A.eval i) = g (A.eval i)) (N : Submodule ℂ (Dist A)) :
    geometricAt A K ≤ N ↔ ∀ᶠ i in K ⊓ 𝓟 V, g (A.eval i) ∈ N := by
  have hl : geometricAt A K ≤ geometricAt A H := by
    apply Submodule.dualAnnihilator_anti
    intro f hf
    exact (show ∀ᶠ i in H, A.eval i f = 0 from hf).filter_mono h
  have : FiniteDimensional ℂ (geometricAt A H) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A H)).mpr inferInstance
  have : FiniteDimensional ℂ (LocalTests A K) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A K)).mp (Submodule.finiteDimensional_of_le hl)
  rw [eventually_inf_principal]
  constructor
  · intro hN
    filter_upwards [he] with i hi _
    exact hi ▸ hN (hb.1 ⟨A.eval i, rfl⟩)
  intro hN
  let W := {i | i ∈ V → b (A.eval i) ∈ N}
  have hw : W ∈ K := (he.and hN).mono fun i hi hV => hi.1.symm ▸ hi.2 hV
  rw [← hb.map_regularSpan hv hw, Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact hi.1 hi.2

theorem germCentreRows : GermCentreRowsStatement.{w} := by
  intro F _ _ _ _ _ X M L D U O hO A H K B R
  obtain ⟨hd, ho, _, hdet, _, hproj⟩ := germCentreCut F M D U O hO
  have hv := hdet L.L.regular (centre_detection L D)
  have : FiniteDimensional ℂ (LocalTests A H) := D.finite
  have : FiniteDimensional ℂ (geometricAt A H) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A H)).mpr D.finite
  have hle : B ≤ geometricAt A H := by
    rw [show B = geometricAt A K from ho]
    apply Submodule.dualAnnihilator_anti
    intro f hf
    exact (show ∀ᶠ i in H, A.eval i f = 0 from hf).filter_mono inf_le_left
  refine ⟨hv, Submodule.finiteDimensional_of_le hle, ?_⟩
  intro g hg
  obtain ⟨hb, he⟩ := hproj g hg
  have hn (N : Submodule ℂ (Dist A)) : B ≤ N ↔ ∀ᶠ i in R, g (A.eval i) ∈ N := by
    rw [show B = geometricAt A K from ho]
    exact germ_detects_space A H K inf_le_left _ hv g _ hb (he.mono fun _ h => h.1) N
  have heval (f : A.Q) : ∀ᶠ i in R, g (A.eval i) f = A.eval i f :=
    (hg.2 f).filter_mono (inf_le_left.trans inf_le_left)
  refine ⟨hn, (rowGermCoordinates.{0,0,w,0} A R B A.eval g heval hn).1, ?_⟩
  intro c f
  let e : Module.Dual ℂ (Dist A) := Module.Dual.eval ℂ A.Q f - c
  have hk (δ : Dist A) : δ ∈ LinearMap.ker e ↔ δ f = c δ := by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  constructor
  · intro ha
    have hker : B ≤ LinearMap.ker e := by
      apply (hn _).mpr
      filter_upwards [ha, heval f] with i hi he'
      exact (hk _).mpr (he'.trans hi)
    exact fun δ hδ => (hk _).mp (hker hδ)
  intro ha
  filter_upwards [(hn B).mp le_rfl, heval f] with i hi he'
  exact he'.symm.trans (ha _ hi)

end Langlands.Stabilization.Ordinary.Local
