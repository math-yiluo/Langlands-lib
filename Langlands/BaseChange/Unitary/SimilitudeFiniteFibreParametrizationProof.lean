import Langlands.BaseChange.Unitary.SimilitudeFiniteFibreParametrization
import Langlands.BaseChange.Unitary.SimilitudeFibreLevelUniquenessProof
import Langlands.BaseChange.Unitary.SimilitudeNormFibreExistenceProof
import Langlands.BaseChange.Unitary.SimilitudeFibreOrbitLocalGlobalProof
import Langlands.BaseChange.Unitary.SimilitudeLevelCosetsProof
import Langlands.BaseChange.Unitary.SimilitudeInfiniteConjugacyProof

/-! # Independent changes of classes at finitely many places -/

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

section Product

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "V" => Langlands.Global.FinitePlace k
local notation "X" => normOneSubgroup k G
local notation "Gv" => fun v : V => PlaceGroupPoints k G (.inr v)
local notation "π" => fun (v : V) (x : X) => atPlace k G (.inr v) x

omit [LocallyOfFiniteType G.X.hom] in
private theorem eq_at_infinity {x y : AdelicGroupPoints k G} (h : infinite k G x = infinite k G y)
    (v : NumberField.InfinitePlace k) : atPlace k G (.inl v) x = atPlace k G (.inl v) y := by
  change atInfinitePlace k G v x = atInfinitePlace k G v y
  rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite, h]

private theorem product_of_local_detection {S : Finset V} (U : SimilitudeTensorLevel k G S)
    (θ : X →* X) (σ : ∀ v, PlaceGroupPoints k G v →* PlaceGroupPoints k G v)
    (p : X → Prop) (P : ∀ v, Gv v → Prop) (x : X) (hx : p x)
    (hloc : ∀ y, p y → ∀ v, P v (π v y))
    (hmem : ∀ a : AdelicGroupPoints k G, infinite k G a = infinite k G x →
      (∀ v, P v (atPlace k G (.inr v) a)) → ∃ h : a ∈ X, p ⟨a, h⟩)
    (hdet : ∀ y, p y → ∀ z, IsTwistedConjugate ⊤ θ y z ↔ ∀ v,
      IsTwistedConjugate ⊤ (σ v) (atPlace k G v y) (atPlace k G v z))
    (hinf : ∀ y, p y → ∀ v, IsTwistedConjugate ⊤ (σ (.inl v))
      (atPlace k G (.inl v) x) (atPlace k G (.inl v) y))
    (htail : ∀ᶠ v in cofinite, π v x ∈ U.level v ∧
      IsTwistedCosetCondition (σ (.inr v)) (π v x) (U.level v : Set _))
    (huni : ∀ᶠ v in cofinite, ∀ z ∈ U.level v, P v z →
      IsTwistedConjugate ⊤ (σ (.inr v)) (π v x) z) :
    SimilitudeFibreProduct U θ (fun v => σ (.inr v)) p P x := by
  classical
  have hbad := eventually_cofinite.mp (htail.and huni)
  filter_upwards [eventually_ge_atTop hbad.toFinset] with R hR
  have hout (v : V) (hv : v ∉ R) := not_not.mp (fun h => hv (hR (hbad.mem_toFinset.mpr h)))
  refine ⟨fun v hv => (hout v hv).1, ?_⟩
  intro b
  let I := ∀ v : R, Fin (b v).count
  have hex (a : I) : ∃ z, p z ∧ infinite k G z = infinite k G x ∧
      (∀ v : R, π v z = (b v).point (a v)) ∧ (∀ v ∉ R, π v z = π v x) := by
    let q := fun v : V => if h : v ∈ R then (b v).point (a ⟨v, h⟩) else π v x
    have he (v : V) (hv : v ∉ R) : q v = π v x := dite_eq_right hv
    have hq : ∀ᶠ v in cofinite, q v ∈ U.level v := by
      filter_upwards [R.eventually_cofinite_notMem] with v hv
      rw [he v hv]
      exact (hout v hv).1.1
    obtain ⟨z, hz, hz'⟩ := U.exists_of_eventually_level q hq (infinite k G x)
    obtain ⟨hm, hp⟩ := hmem z hz (by
      intro v
      rw [hz']
      unfold q
      split
      · exact (b v).mem_fibre _
      · exact hloc _ hx v)
    exact ⟨⟨z, hm⟩, hp, hz, fun v => (hz' v).trans (dite_eq_left v.property),
      fun v hv => (hz' v).trans (he v hv)⟩
  choose z hz using hex
  dsimp only at hz
  refine ⟨z, hz, ?_, ?_⟩
  · intro a c h
    funext v
    have ht := (hdet _ (hz a).1 _).mp h (.inr v.val)
    rw [(hz a).2.2.1 v, (hz c).2.2.1 v] at ht
    exact (b v).distinct _ _ ht
  · intro y hy hy'
    choose a ha using fun v : R => (b v).covers _ (hloc _ hy v)
    refine ⟨a, (hdet _ (hz a).1 _).mpr ?_⟩
    rintro (v | v)
    · rw [eq_at_infinity (hz a).2.1]
      exact hinf y hy v
    · by_cases hv : v ∈ R
      · rw [(hz a).2.2.1 ⟨v, hv⟩]
        exact ha ⟨v, hv⟩
      · rw [(hz a).2.2.2 v hv]
        exact (hout v hv).2 _ (hy' v hv) (hloc _ hy v)

end Product

private theorem cyclic_conjugate {X Y : Type} [Group X] [Group Y] [TopologicalSpace X]
    [TopologicalSpace Y] [IsTopologicalGroup X] {l : ℕ} (hl : 0 < l)
    (κ : Y ≃ₜ* (Fin l → X)) (σ : Y →* Y) (hrot : ∀ y i, κ (σ y) i = κ y (finRotate l i))
    (y z : Y) (u : X) (hu : u⁻¹ * (List.ofFn (κ y)).prod * u = (List.ofFn (κ z)).prod) :
    IsTwistedConjugate ⊤ σ y z := by
  cases l with
  | zero => exact (Nat.not_lt_zero _ hl).elim
  | succ n =>
    have hshift (w : Y) (i : Fin n) : κ (σ w) i.castSucc = κ w i.succ := by
      rw [hrot, show finRotate (n + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    have hwrap (w : Y) : κ (σ w) (Fin.last n) = MonoidHom.id X (κ w 0) := by
      rw [hrot, finRotate_last]; rfl
    let E := cyclicProductAmbientChart κ y
    let a := E.symm (u, Fin.init (κ z))
    have he : cyclicProductAmbientChart κ y a = (u, Fin.init (κ z)) := E.apply_symm_apply _
    refine ⟨a, trivial, κ.injective ?_⟩
    change κ (twistedConj σ a y) = κ z
    rw [cyclicProductAmbientChart_twistedConj κ σ (MonoidHom.id X) hshift hwrap, he]
    change Fin.snoc (Fin.init (κ z)) ((List.ofFn (Fin.init (κ z))).prod⁻¹ *
      (u⁻¹ * (List.ofFn (κ y)).prod * u)) = κ z
    rw [hu, splitOrderedProduct_init_last (κ z), inv_mul_cancel_left, Fin.snoc_init_self]

section Archimedean

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left]

private theorem project_real_conjugate {x y : AdelicGroupPoints k G}
    (h : IsConj (infinite k G x) (infinite k G y)) (v : NumberField.InfinitePlace k) :
    IsTwistedConjugate ⊤ (MonoidHom.id _) (atPlace k G (.inl v) x) (atPlace k G (.inl v) y) := by
  obtain ⟨c, hc⟩ := _root_.isConj_iff.mp h
  let a := pair k G c 1
  have he : infinite k G (a * x * a⁻¹) = infinite k G y := by
    rw [map_mul, map_mul, map_inv, show infinite k G a = c from infinite_pair k G _ _]
    exact hc
  refine ⟨(atPlace k G (.inl v) a)⁻¹, trivial, ?_⟩
  simpa only [map_mul, map_inv, MonoidHom.id_apply, inv_inv] using eq_at_infinity he v

private theorem project_real_twisted (τ : Aut G) {x y : AdelicGroupPoints k G}
    (h : IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (InfiniteAdeleRing k)))
      (infinite k G x) (infinite k G y)) (v : NumberField.InfinitePlace k) :
    IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inl v)))
      (atPlace k G (.inl v) x) (atPlace k G (.inl v) y) := by
  obtain ⟨c, _, hc⟩ := h
  let a := pair k G c 1
  have he : infinite k G (a⁻¹ * x * AdelicGroupPoints.map k G G τ.asIso.hom a) = infinite k G y := by
    rw [map_mul, map_mul, map_inv, infinite_map', show infinite k G a = c from infinite_pair k G _ _]
    exact hc
  refine ⟨atPlace k G (.inl v) a, trivial, ?_⟩
  simpa only [map_mul, map_inv, atPlace_map] using eq_at_infinity he v

omit [IsAffine G.X.left] in
private theorem place_one (v : Place k) :
    G.affinePointsTarget (1 : Aut G).asIso.hom (placeCompletion k v) = MonoidHom.id _ :=
  affinePointsTarget_identity _

end Archimedean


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
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

local notation "A" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "σ" => (H).affinePointsTarget (τ).asIso.hom A

/-- The infinite projections of two points in the same adelic norm fibre
are twisted conjugate in the group of infinite adelic points. -/
theorem similitudeRealFibreTwistedConjugate (c : SimilitudeGlobalArchimedeanCharts D)
    {g : RationalGroupPoints k G} {y z : Y} (hy : upperFibre[g, y]) (hz : upperFibre[g, z]) :
    IsTwistedConjugate ⊤ σ (infinite k H y) (infinite k H z) := by
  obtain ⟨κ, hrot, hj, hprod, hN⟩ := similitudeRealCyclicChart D c
  let x := infinite k G (rational k G g)
  let i : Fin l := ⟨0, D.cyclic.pos⟩
  have he (w : Y) (hw : upperFibre[g, w]) :
      ∃ u, u⁻¹ * x * u = (List.ofFn (κ (infinite k H w))).prod := by
    obtain ⟨a, _, ha, _⟩ := (similitudeInfiniteConjugacy D g).2 w hw c
    refine ⟨κ a i, ?_⟩
    have h := congrArg (fun b => κ b i) ha
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hj] at h
    rw [hprod, ← hN]
    exact h
  obtain ⟨a, ha⟩ := he y hy
  obtain ⟨b, hb⟩ := he z hz
  refine cyclic_conjugate D.cyclic.pos κ σ hrot _ _ (a⁻¹ * b) ?_
  rw [← ha, ← hb]
  group

/-- Glue representatives independently and detect conjugacy locally. -/
theorem similitudeFiniteFibreParametrization : SimilitudeFiniteFibreParametrization D := by
  intro S U W f φ away t c g hg
  obtain ⟨ho, ht⟩ := similitudeFibreOrbitLocalGlobal D S U W f φ away t g hg
  obtain ⟨hu, hw⟩ := similitudeFibreLevelUniqueness D S U W f φ away t g hg
  constructor
  · have hx : baseFibre[g, rationalNormOne k G g] :=
      ⟨fun _ => SimilitudeStablyConjugate.refl _, fun _ => SimilitudeStablyConjugate.refl _⟩
    have htail := (similitudeLevelCosets k G U).2 1 _ (ho _ hx).1
    simp only [place_one] at htail
    refine product_of_local_detection U (MonoidHom.id X) (fun _ => MonoidHom.id _) _ _ _ hx
      (fun _ h => h.2) ?_ (fun _ h => (ho _ h).2) ?_ htail hu
    · intro a ha h
      have hs : IsSimilitudeAdelicStableClass (k := k) g a :=
        ⟨fun v => by rw [eq_at_infinity ha]; exact hx.1 v, h⟩
      exact ⟨hs.mem_normOne, hs⟩
    · intro y hy
      exact project_real_conjugate ((similitudeInfiniteConjugacy D g).1 y hy)
  · intro y hy
    have htail := (similitudeLevelCosets k H W).2 τ _ (ht _ hy).1
    refine product_of_local_detection W θ
      (fun v => (H).affinePointsTarget (τ).asIso.hom (placeCompletion k v)) _ _ _ hy
      (fun _ h => h.2) ?_ (fun _ h => (ht _ h).2) ?_ htail (hw y hy)
    · intro a ha h
      have hs : IsSimilitudeAdelicNormClass (k := k) j τ l g a :=
        ⟨fun v => by rw [eq_at_infinity ha]; exact hy.1 v, h⟩
      exact ⟨IsSimilitudeAdelicNormClass.mem_normOne D hs, hs⟩
    · intro z hz
      exact project_real_twisted τ (similitudeRealFibreTwistedConjugate D c hy hz)

end Langlands.BaseChange.Unitary
