import Langlands.BaseChange.Unitary.SimilitudeFibreLevelUniqueness
import Langlands.BaseChange.Unitary.SimilitudeFibreRationalApproximationProof
import Langlands.BaseChange.Unitary.SimilitudeRationalOrbitRigidityProof
import Langlands.BaseChange.Unitary.SimilitudePositiveCentreNormProof
import Langlands.BaseChange.Unitary.SimilitudeNormParameter
import Langlands.BaseChange.Unitary.SimilitudeGeometricCentralizers
import Langlands.BaseChange.Unitary.SimilitudeTraceNormalizations
import Langlands.TraceFormula.WeilPositivePointTwist

/-! # Single-place variation in stable fibres -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField Filter Topology
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

private theorem characterUnits_eq_of_stablyConjugate {k F : Type}
    [Field k] [NumberField k] [Field F] [Algebra k F]
    {H : GroupScheme (Spec (CommRingCat.of k))} (χ : AlgebraicCharacter k H)
    {u v : H.affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate (F := F) u v) :
    characterUnits k H χ (CommAlgCat.of k F) u =
      characterUnits k H χ (CommAlgCat.of k F) v := by
  obtain ⟨c, -, hc⟩ := h
  let e := CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars k)
  let χgeom := characterUnits k H χ (CommAlgCat.of k (AlgebraicClosure F))
  apply Units.map_injective (f := e.hom.toRingHom.toMonoidHom) e.hom.injective
  rw [← characterUnits_naturality, ← characterUnits_naturality]
  change χgeom (geometricPointMap H u) = χgeom (geometricPointMap H v)
  change c⁻¹ * geometricPointMap H u * c = geometricPointMap H v at hc
  rw [← hc, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

section Adelic

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- An adele locally stably conjugate to a rational element has norm one. -/
theorem IsSimilitudeAdelicStableClass.mem_normOne {g : RationalGroupPoints k G}
    {x : AdelicGroupPoints k G} (h : IsSimilitudeAdelicStableClass (k := k) g x) :
    x ∈ normOneSubgroup k G := by
  have hg := (rationalNormOne k G g).property
  rw [mem_normOneSubgroup] at hg ⊢
  intro χ
  let T := Gm (Spec (CommRingCat.of k))
  have he : AdelicGroupPoints.map k G T.toGrp χ (rational k G g) =
      AdelicGroupPoints.map k G T.toGrp χ x := by
    apply ext_atPlace k T.toGrp
    intro p
    simp only [atPlace_map]
    apply (Gm.affineUnitsEquiv (CommRingCat.of k) (placeCompletion k p)).injective
    change characterUnits k G χ (placeCompletion k p) _ = characterUnits k G χ (placeCompletion k p) _
    cases p with
    | inl v => exact characterUnits_eq_of_stablyConjugate χ (h.1 v)
    | inr v => exact characterUnits_eq_of_stablyConjugate χ (h.2 v)
  exact (congrArg (fun z => IdeleAbsoluteValue.full k
    (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k (Adeles k)) z)) he.symm).trans (hg χ)

private theorem place_one (v : Place k) :
    G.affinePointsTarget (1 : Aut G).asIso.hom (placeCompletion k v) = MonoidHom.id _ :=
  affinePointsTarget_identity _

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "π" => atPlace k G
local notation "σ[" τ ", " v "]" => G.affinePointsTarget (τ : Aut G).asIso.hom (placeCompletion k v)

private theorem integral_of_approximation
    {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (d : SimilitudeTraceNormalization k G i)
    (τ : Aut G) (hτ : ∀ a, adelicAut k τ (positivePointMap k G _ i a) = positivePointMap k G _ i a)
    (x : AdelicGroupPoints k G) (w : Place k) (K : Set (PlaceGroupPoints k G w)) (hK : IsCompact K)
    (P : ∀ v : Langlands.Global.FinitePlace k, PlaceGroupPoints k G (.inr v) → Prop)
    (hx : ∀ v, P v (π (.inr v) x))
    (happrox : ∀ y : AdelicGroupPoints k G, π w y = π w x →
      (∀ v, π (.inl v) y = π (.inl v) x) →
      (∀ v, P v (π (.inr v) y)) → ∃ r : RationalGroupPoints k G,
        (∃ z ∈ K, IsTwistedConjugate ⊤ (σ[τ, w]) (π w (rational k G r)) z) ∧
        (∀ u, u ≠ w → IsTwistedConjugate ⊤ (σ[τ, u]) (π u y) (π u (rational k G r)))) :
    ∀ᶠ v : Langlands.Global.FinitePlace k in cofinite, ∀ z ∈ U.level v, P v z →
      IsTwistedConjugate ⊤ (σ[τ, .inr v]) (π (.inr v) x) z := by
  have hn : ∀ᶠ v : Langlands.Global.FinitePlace k in cofinite, (Sum.inr v : Place k) ≠ w := by
    cases w <;> simp
  filter_upwards [hn, similitudeRationalOrbitRigidity k G U i d τ hτ x w K hK] with v hv hrig
  intro z hz hp
  let y := ofPlace k G (.inr v) (z * (π (.inr v) x)⁻¹) * x
  have hoff (u : Place k) (hu : u ≠ .inr v) : π u y = π u x := by
    unfold y
    rw [map_mul, atPlace_ofPlace_of_ne k G (.inr v) u hu, one_mul]
  have hon : π (.inr v) y = z := by
    unfold y
    rw [map_mul, atPlace_ofPlace_same, inv_mul_cancel_right]
  obtain ⟨r, hr, hy⟩ := happrox y (hoff _ (Ne.symm hv)) (fun u => hoff _ (by simp)) (by
    intro u
    by_cases h : u = v
    · subst u
      rwa [hon]
    rw [hoff _ (by simpa using h)]
    exact hx u)
  have hrz := (hy _ hv).symm
  rw [hon] at hrz
  refine (hrig r hr ⟨z, hz, hrz⟩ ?_).symm.trans hrz
  intro u hw hu
  rw [← hoff u hu]
  exact (hy u hw).symm

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem project_conjugate {x y : normOneSubgroup k G}
    (h : IsTwistedConjugate ⊤ (MonoidHom.id _) x y) (u : Place k) :
    IsTwistedConjugate ⊤ (MonoidHom.id _) (π u x) (π u y) := by
  obtain ⟨a, _, ha⟩ := h
  refine ⟨π u a, trivial, ?_⟩
  change a⁻¹ * x * a = y at ha
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, MonoidHom.id_apply] using
    congrArg (fun z : normOneSubgroup k G => π u z) ha

end Adelic

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open _root_.Algebra
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "iG" => scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "v₁" => Sum.inr D.v₁
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

/-- An adele with the same rational stable norm at every place has norm one. -/
theorem IsSimilitudeAdelicNormClass.mem_normOne {g : RationalGroupPoints k G}
    {y : AdelicGroupPoints k H} (h : IsSimilitudeAdelicNormClass (k := k) j τ l g y) :
    y ∈ normOneSubgroup k H :=
  ((similitudePositiveCentreNorm D).2 _ _ h.1 h.2).mp (rationalNormOne k G g).property

/-- Use rational lifts and single-place rigidity in both stable fibres. -/
theorem similitudeFibreLevelUniqueness : SimilitudeFibreLevelUniqueness D := by
  intro S U W f φ away t g hg
  obtain ⟨hbase, hupper⟩ := similitudeFibreRationalApproximation D g hg
  constructor
  · let P := fun (v : Langlands.Global.FinitePlace k) (z : PlaceGroupPoints k G (.inr v)) =>
      SimilitudeStablyConjugate (k := k) (F := FiniteCompletion k v)
        (atPlace k G (.inr v) (rational k G g)) z
    have h := integral_of_approximation U iG (similitudeBaseTraceNormalization D) 1
      (fun _ => adelicAut_one_apply k _) (rational k G g) v₁
      {atPlace k G v₁ (rational k G g)} isCompact_singleton P
      (fun _ => SimilitudeStablyConjugate.refl _)
    simp only [place_one] at h
    apply h
    intro x hw harch hx
    have hs : IsSimilitudeAdelicStableClass (k := k) g x :=
      ⟨fun v => by rw [harch]; exact SimilitudeStablyConjugate.refl _, hx⟩
    obtain ⟨r, _, hr⟩ := hbase ⟨x, hs.mem_normOne⟩ hs
    refine ⟨r, ⟨_, rfl, ?_⟩, fun u _ => project_conjugate hr u⟩
    rw [← hw]
    exact (project_conjugate hr v₁).symm
  · intro y hy
    have hr : IsSimilitudeRegularAt iG D.v₁ false (atPlace k G v₁ (rational k G g)) := by
      obtain ⟨e, T, a, ha, -⟩ := hg
      exact ⟨e, T, a, ha, by simp⟩
    obtain ⟨_, _, _, b, _⟩ := t.matching D.v₁ _ hr
    let P := fun (v : Langlands.Global.FinitePlace k) (z : PlaceGroupPoints k H (.inr v)) =>
      IsSimilitudeStableNorm (k := k) (F := FiniteCompletion k v) j τ l
        (atPlace k G (.inr v) (rational k G g)) z
    refine integral_of_approximation W iH (similitudeRestrictedTraceNormalization D) τ
      (adelicAut_unitGaloisAut_positivePointMap k L G D.generator (Gm (Spec (CommRingCat.of k))) iG)
      y v₁ (Set.range b.point) (Set.finite_range _).isCompact P hy.2 ?_
    intro z _ harch hz
    have hs : IsSimilitudeAdelicNormClass (k := k) j τ l g z :=
      ⟨fun u => by rw [harch]; exact hy.1 u, hz⟩
    obtain ⟨r, hr', hrz, _⟩ := hupper ⟨z, IsSimilitudeAdelicNormClass.mem_normOne D hs⟩ hs
    obtain ⟨a, ha⟩ := b.covers _ (hr'.2 D.v₁)
    exact ⟨r, ⟨_, ⟨a, rfl⟩, ha.symm⟩, hrz⟩

end Langlands.BaseChange.Unitary
