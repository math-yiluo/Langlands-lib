import Langlands.Stabilization.Geometric.LocalAuxiliarySlices
import Langlands.Stabilization.Geometric.LocalSupplementaryEpsilon

/-! # Supplementary stable distributions on height-dependent tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {X M : SourceSpace k} {Y : StableSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {A : Type*} [AddCommGroup A] [Module ℂ A] {S : Submodule ℂ X.tests.Q}

namespace AuxiliaryHeight

variable (H : AuxiliaryHeight Y B) (q : B → A →ₗ[ℂ] S)
  (U : stableGeom Y →ₗ[ℂ] Dist X.tests)

theorem finite_parts (δ : stableGeom Y) :
    Function.HasFiniteSupport (fun b => H.stablePart b δ) := by
  classical
  have hd : Function.HasFiniteSupport (fun b => H.heightPart b δ.val) := by
    refine Submodule.iSup_induction (fun c => geometricAt Y.tests (classFilter H.parameter.index c))
      (motive := fun d => Function.HasFiniteSupport (fun b => H.heightPart b d))
      (H.supported_parts δ) ?_ ?_ ?_
    · intro c d hc
      apply (finite_singleton (H.height c)).subset
      intro b hb
      by_contra hn
      exact hb ((H.heightPart_at hc b).trans (ite_eq_right hn))
    · simp [Function.HasFiniteSupport]
    · intro d e hd he
      simp only [map_add]
      exact hd.add he
  exact hd.subset fun _ hb he => hb (Subtype.ext he)

def sliceRow (δ : stableGeom Y) (b : B) : Module.Dual ℂ A :=
  (U (H.stablePart b δ)).comp (S.subtype.comp (q b))

theorem finite_sliceRow (δ : stableGeom Y) :
    Function.HasFiniteSupport (H.sliceRow q U δ) := by
  apply (H.finite_parts δ).subset
  intro b hb he
  exact hb (by simp [sliceRow, he])

/-- Pair each height component of the stable argument with its compact input. -/
def byStableHeight : stableGeom Y →ₗ[ℂ] Module.Dual ℂ A where
  toFun δ := ∑ᶠ b, H.sliceRow q U δ b
  map_add' := by
    intro δ d
    rw [← finsum_add_distrib (H.finite_sliceRow q U δ) (H.finite_sliceRow q U d)]
    simp only [sliceRow, map_add, LinearMap.add_comp]
  map_smul' := by
    intro r δ
    simp only [sliceRow, map_smul, RingHom.id_apply, LinearMap.smul_comp, smul_finsum]

theorem byStableHeight_apply (δ : stableGeom Y) (f : A) :
    H.byStableHeight q U δ f = ∑ᶠ b, U (H.stablePart b δ) (q b f).val :=
  (Module.Dual.eval ℂ A f).toAddMonoidHom.map_finsum (H.finite_sliceRow q U δ)

theorem byStableHeight_fibre (δ : stableGeom Y) {c : H.fibres.T}
    (hd : δ.val ∈ geometricAt Y.tests (classFilter H.parameter.index c)) (f : A) :
    H.byStableHeight q U δ f = U δ (q (H.height c) f).val := by
  classical
  rw [H.byStableHeight_apply]
  have he : H.stablePart (H.height c) δ = δ :=
    Subtype.ext ((H.heightPart_at hd _).trans (ite_eq_left rfl))
  refine (finsum_eq_single _ (H.height c) ?_).trans (by rw [he])
  intro b hb
  have hz : H.stablePart b δ = 0 := Subtype.ext ((H.heightPart_at hd b).trans (ite_eq_right hb))
  rw [hz, map_zero, LinearMap.zero_apply]

theorem byStableHeight_regular (p : Y.tests.Index) (f : A) :
    H.byStableHeight q U ⟨_, eval_mem_stableGeom H.fibres p⟩ f =
      U ⟨_, eval_mem_stableGeom H.fibres p⟩ (q (H.height (H.parameter.index p)) f).val :=
  H.byStableHeight_fibre q U _ (eval_mem_geometricAt (q := H.parameter.index) p) f

end AuxiliaryHeight

namespace SupplementaryDatum

variable [CharZero k] {F : Type} [Field F] [NumberField F] {G : Setting F}
  {d : G.Datum} {v : FinitePlace F} {e : LocalWeightedDatum M (WeilAt k)}
  {H : AuxiliaryHeight e.Y B} {T : Submodule ℂ H.orbital}
  {q : B → A →ₗ[ℂ] S} {U : stableGeom e.Y →ₗ[ℂ] Dist X.tests}
  (a : SupplementaryDatum d v e)

/-- The stable evaluation identity for every geometric argument and local
vanishing outside the elliptic places of the original global datum. -/
def RealizesAt (_a : SupplementaryDatum d v e) (q : B → A →ₗ[ℂ] S)
    (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests) (ε : A →ₗ[ℂ] T) : Prop :=
  (∀ f δ, H.pairing δ (ε f).val = H.byStableHeight q U δ f) ∧
    (¬ (d.localize (.inr v)).IsElliptic → ε = 0)

theorem realizesAt_iff_basis {J : Type*} (b : Module.Basis J ℂ (stableGeom e.Y))
    (ε : A →ₗ[ℂ] T) :
    a.RealizesAt q U ε ↔
      (∀ f j, H.value (b j).val (ε f).val = H.byStableHeight q U (b j) f) ∧
      (¬ (d.localize (.inr v)).IsElliptic → ε = 0) := by
  refine and_congr_left' ⟨fun h f j => h f (b j), fun h f δ => ?_⟩
  have he : H.pairing.flip (ε f).val = (H.byStableHeight q U).flip f := b.ext (fun j => h f j)
  exact LinearMap.congr_fun he δ

theorem uniqueAt {ε ε' : A →ₗ[ℂ] T} (h : a.RealizesAt q U ε) (h' : a.RealizesAt q U ε') :
    ε = ε' :=
  LinearMap.ext fun f => Subtype.ext (H.pairing_ext fun δ => (h.1 f δ).trans (h'.1 f δ).symm)

theorem nonellipticAt [TotallyDisconnectedSpace (rationalPoints e.Y.J)]
    {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain} {laws : DescentLaws.{0}}
    (N : NonellipticDescent laws P t L e)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {I : InvariantInputs L} (ord : N.Ordinary I)
    {IE : stableGeom e.Y →ₗ[ℂ] Dist X.tests} (eqs : N.Equations I IE U)
    (q : B → A →ₗ[ℂ] S) (Z : FullCentre e.Y)
    {D : HeightChart (rationalPoints e.Y.J) R} (h : H.HeightComparison D)
    {K : Type*} {V : K → StableSpace k} (L' : ∀ j, TargetLevi e.Y (V j)) :
    ¬ (d.localize (.inr v)).IsElliptic ∧
      ∃! ε : A →ₗ[ℂ] ↥(Z.orbital h ⊓ H.cuspidal laws L'), a.RealizesAt q U ε := by
  have hn := mt a.loc.elliptic_iff.mpr N.nonelliptic
  refine ⟨hn, 0, ⟨?_, fun _ => rfl⟩, fun _ he => he.2 hn⟩
  intro f δ
  rw [H.byStableHeight_apply, N.supplementary_zero ih ord eqs]
  simp

end SupplementaryDatum
end Langlands.Stabilization.Geometric
