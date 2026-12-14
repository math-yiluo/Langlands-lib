import Langlands.BaseChange.Unitary.SimilitudeRationalIsolation
import Langlands.BaseChange.Unitary.SimilitudeTensorBounds

/-! # Matched stabilizing bumps isolating rational fibres -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

section Factors

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)
  (v : Langlands.Global.FinitePlace k)
  (a : C_c(InfiniteAdelicGroupPoints k G, ℂ))
  (b : ∀ w, SchwartzBruhat (PlaceGroupPoints k G (.inr w)))

/-- A local test isolates a rational fibre when combined with given outside
factors. The retained levels can depend on the local test. -/
def SimilitudeIsolatesWithFactors (d : SimilitudeTraceNormalization k G i)
    (θ : normOneSubgroup k G ≃ₜ* normOneSubgroup k G)
    (Q : AdelicGroupPoints k G → Prop) (u : PlaceGroupPoints k G (.inr v) → ℂ) : Prop :=
  ∀ (W : SimilitudeTensorLevel k G S) (f : SimilitudeTensorTest k G W),
    (∀ w ∉ S, W.level w ≤ U.level w) → f.arch = a →
    (∀ w ∈ S, w ≠ v → f.atFinite w = b w) → f.atFinite v = u →
    ∀ q : rationalNormOneSubgroup k G, (∃ h : normOneSubgroup k G,
      similitudeCentralAverage k G i d f.global (twistedConj θ h q.val) ≠ 0) → Q q.val

private theorem exists_uniform_bound_for_isolation (hv : v ∈ S)
    {B : Set (PlaceGroupPoints k G (.inr v))} (hB : IsCompact B) :
    ∃ K : Set (AdelicGroupPoints k G), IsCompact K ∧
    ∀ (d : SimilitudeTraceNormalization k G i) (θ : normOneSubgroup k G ≃ₜ* normOneSubgroup k G)
      (Q : AdelicGroupPoints k G → Prop) (u : PlaceGroupPoints k G (.inr v) → ℂ),
      tsupport u ⊆ B → SimilitudeIsolatesRationalFibre v d θ K Q u →
      SimilitudeIsolatesWithFactors U v a b d θ Q u := by
  classical
  let C := Function.update (fun w => tsupport (b w)) v B
  have hc : ∀ w ∈ S, IsCompact (C w) := by
    intro w _
    by_cases hw : w = v
    · subst w; simpa only [C, Function.update_self] using hB
    · simpa only [C, Function.update_of_ne hw] using (show IsCompact (tsupport (b w)) from (b w).hasCompactSupport)
  obtain ⟨K, hk, h⟩ := U.exists_compact_tensor_bound _ a.hasCompactSupport C hc
  refine ⟨K, hk, ?_⟩
  intro d θ Q u hu hq W f hW ha hb he
  refine hq S W f hv (h W f hW (by rw [ha]) ?_) he
  intro w hw
  by_cases hne : w = v
  · subst w; rw [show C v = B from Function.update_self _ _ _, he]; exact hu
  · simp only [C, Function.update_of_ne hne, hb w hw hne, Set.Subset.rfl]

end Factors

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "Gsim" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "j" => AffineWeil.unit k L Gsim
local notation "τ" => unitGaloisAut k L Gsim D.generator
local notation "Gv" => PlaceGroupPoints k Gsim (Sum.inr D.v₁)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr D.v₁)
local notation "P" => placeCompletion k (Sum.inr D.v₁)
set_option quotPrecheck false in
local notation "θ" => GroupScheme.affinePointsTarget H (τ).asIso.hom P

private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L Gsim
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L Gsim
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L Gsim
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : IsTopologicalGroup Hv := (H).affinePointsIsTopologicalGroup P
private local instance : LocallyCompactSpace Hv := (H).affinePointsLocallyCompactSpace P
private local instance : T2Space Hv := (H).affinePointsT2Space P
private local instance : SecondCountableTopology P := finiteCompletion_secondCountableTopology k D.v₁
private local instance : SecondCountableTopology Hv := (H).affinePointsSecondCountableTopology P
private local instance : SecondCountableTopology Gv := (Gsim).affinePointsSecondCountableTopology P

private local instance : TotallyDisconnectedSpace Gv :=
  placeGroupPoints_totallyDisconnectedSpace k Gsim D.v₁
private local instance : TotallyDisconnectedSpace Hv :=
  placeGroupPoints_totallyDisconnectedSpace k H D.v₁

local notation "stable" => SimilitudeStablyConjugate (G := Gsim) (F := FiniteCompletion k D.v₁)
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L

/-- For any fixed outside factors, matched regular elliptic bumps isolate
both rational fibres. The ordinary stable sum at the parameter is one. -/
theorem exists_similitudeIsolatingBumps
    {S : Finset (Langlands.Global.FinitePlace k)} (hv : D.v₁ ∈ S)
    (U : SimilitudeTensorLevel k Gsim S) (W : SimilitudeTensorLevel k H S)
    (d : SimilitudeTraceNormalization k Gsim iG) (d' : SimilitudeTraceNormalization k H iH)
    (a : C_c(InfiniteAdelicGroupPoints k Gsim, ℂ)) (a' : C_c(InfiniteAdelicGroupPoints k H, ℂ))
    (b : ∀ w, SchwartzBruhat (PlaceGroupPoints k Gsim (.inr w)))
    (b' : ∀ w, SchwartzBruhat (PlaceGroupPoints k H (.inr w)))
    (g : RationalGroupPoints k Gsim) (u : Hv)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (hu : IsSimilitudeStableNorm j τ l (atPlace k Gsim (.inr D.v₁) (rational k Gsim g)) u) :
    let x := atPlace k Gsim (.inr D.v₁) (rational k Gsim g)
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) (Measure.haar : Measure Gv))
      (m' : SimilitudeLocalOrbitalMeasures θ (Measure.haar : Measure Hv))
      (f : SchwartzBruhat Gv) (φ : SchwartzBruhat Hv),
      SimilitudeLocalTestsMatch iG j τ l D.v₁ m m' true f φ ∧
      SimilitudeRegularEllipticCutoff iG j τ l D.v₁ f φ ∧
      (∀ r : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (stable x),
        (∑ z, m.value f (r.point z)) = 1) ∧
      SimilitudeIsolatesWithFactors U D.v₁ a b d (ContinuousMulEquiv.refl _)
        (IsSimilitudeAdelicStableClass g) f ∧
      SimilitudeIsolatesWithFactors W D.v₁ a' b' d' (normOneAut k τ)
        (IsSimilitudeAdelicNormClass j τ l g) φ := by
  intro x
  obtain ⟨m, m', hm, hm', htr⟩ := exists_similitudeStabilizerMeasures D
  obtain ⟨B₁, B₂, hB₁, hB₂, hp⟩ := exists_similitudeAvoidingPair D.v₁ iG d.central
    D.generator l D.cyclic (g := x) hg hu m m' hm hm' htr
  obtain ⟨K, hk, h⟩ := exists_uniform_bound_for_isolation (i := iG) U D.v₁ a b hv hB₁
  obtain ⟨K', hk', h'⟩ := exists_uniform_bound_for_isolation (i := iH) W D.v₁ a' b' hv hB₂
  have hτ : τ ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
  obtain ⟨R, hr, ho⟩ := exists_similitudeOrdinaryIsolationList D.v₁ g d hk
  obtain ⟨T, ht, ht'⟩ := exists_similitudeTwistedIsolationList D.v₁ g d' j τ l hτ hk'
  obtain ⟨f, φ, hf, hφ, hfR, hφT, hc, hmatch, hs⟩ := hp R T hr ht
  exact ⟨m, m', f, φ, hmatch, hc, hs, h d _ _ _ hf (ho f hfR), h' d' _ _ _ hφ (ht' φ hφT)⟩

end Langlands.BaseChange.Unitary
