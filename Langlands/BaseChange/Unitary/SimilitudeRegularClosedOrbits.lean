import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedOrbitClosed
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedCentralizer
import Langlands.BaseChange.Unitary.SimilitudeCyclicActionContinuity
import Langlands.BaseChange.Unitary.SimilitudeLocalConjugacy
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel

/-! # Closed regular (twisted) conjugacy classes of unramified unitary similitudes

The conjugacy class of a regular semisimple similitude is closed. For an unramified similitude
datum, the action of the cyclic generator on the upper similitude group is continuous, and the
twisted conjugacy class of an element whose ordered norm is regular semisimple is closed. See the
paired Markdown. -/

noncomputable section

set_option autoImplicit false

open Filter Topology
open Langlands.TraceFormula
open Langlands.LocalField

namespace Langlands.BaseChange.Unitary

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A twisted conjugacy class is closed when it lies in a closed set `Ψ` in which every point has
a relative neighbourhood contained in its own twisted class. -/
theorem isClosed_range_twistedConj_of_locally (θ : G →* G) (δ : G) {Ψ : Set G}
    (hΨ : IsClosed Ψ) (hδ : ∀ x, twistedConj θ x δ ∈ Ψ)
    (hloc : ∀ ε ∈ Ψ, ∀ᶠ ε' in 𝓝[Ψ] ε, ∃ x, twistedConj θ x ε = ε') :
    IsClosed (Set.range fun x : G => twistedConj θ x δ) := by
  refine isClosed_of_closure_subset fun ε hε => ?_
  have hεΨ : ε ∈ Ψ := closure_minimal (Set.range_subset_iff.mpr hδ) hΨ hε
  obtain ⟨u, hu, hus⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hloc ε hεΨ)
  obtain ⟨ε', hε'u, y, rfl⟩ := mem_closure_iff_nhds.mp hε u hu
  obtain ⟨x, hx⟩ := hus ⟨hε'u, hδ y⟩
  have hx' : twistedConj θ x ε = twistedConj θ y δ := hx
  refine ⟨y * x⁻¹, ?_⟩
  change twistedConj θ (y * x⁻¹) δ = ε
  rw [← twistedConj_mul, ← hx', twistedConj_mul, mul_inv_cancel, twistedConj_one]

omit [TopologicalSpace G] in
/-- In a commutative subgroup, a product over `range m` is the ordered product of the values. -/
theorem coe_prod_range_of_comm (H : Subgroup G) (hc : ∀ a b : H, a * b = b * a) (f : ℕ → H)
    (m : ℕ) :
    letI : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
    ((∏ i ∈ Finset.range m, f i : H) : G) = ((List.range m).map fun i => (f i : G)).prod := by
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Subgroup.coe_mul, ih, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

end Generic

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum n)

theorem charpoly_conj_component (x z : D.H) (w : D.W) :
    ((x⁻¹ * z * x).val w).charpoly = (z.val w).charpoly := by
  have h1 : x.val w * (x⁻¹ : D.H).val w = 1 := congrFun x.mul_inv w
  rw [Units.val_mul, Units.val_mul, Pi.mul_apply, Pi.mul_apply, mul_assoc,
    Matrix.charpoly_mul_comm, mul_assoc, h1, mul_one]

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

theorem mem_charpolyFibre_self (y : C.G) : y ∈ C.charpolyFibre y :=
  ⟨rfl, fun _ => rfl⟩

theorem charpolyFibre_eq {y ε : C.G} (h : ε ∈ C.charpolyFibre y) :
    C.charpolyFibre ε = C.charpolyFibre y := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h.1, fun w => (h2 w).trans (h.2 w)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h.1.symm, fun w => (h2 w).trans (h.2 w).symm⟩

theorem isRegularSemisimple_of_mem_charpolyFibre {y ε : C.G} (hy : C.IsRegularSemisimple y)
    (h : ε ∈ C.charpolyFibre y) : C.IsRegularSemisimple ε := fun w => by
  change ((C.matrixUnit ε).val w).charpoly.Separable
  rw [h.2 w]
  exact hy w

theorem conj_mem_charpolyFibre {y z : C.G} (h : z ∈ C.charpolyFibre y) (x : C.G) :
    x⁻¹ * z * x ∈ C.charpolyFibre y := by
  refine ⟨?_, fun w => ?_⟩
  · rw [map_mul, map_mul, map_inv, mul_comm _ (C.multiplier z), mul_assoc,
      inv_mul_cancel, mul_one, h.1]
  · rw [map_mul, map_mul, map_inv, C.unitary.charpoly_conj_component, h.2 w]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- The conjugacy class of a regular semisimple similitude is closed. -/
theorem isClosed_range_conj {y : C.G} (hy : C.IsRegularSemisimple y) :
    IsClosed (Set.range fun x : C.G => twistedConj (MonoidHom.id C.G) x y) := by
  refine isClosed_range_twistedConj_of_locally (MonoidHom.id C.G) y (C.isClosed_charpolyFibre y)
    (fun x => C.conj_mem_charpolyFibre (C.mem_charpolyFibre_self y) x) fun ε hε => ?_
  have hreg := C.isRegularSemisimple_of_mem_charpolyFibre hy hε
  have h := C.eventually_exists_conj_eq hreg Filter.univ_mem
  rw [C.charpolyFibre_eq hε] at h
  filter_upwards [h] with z hz
  obtain ⟨k, -, hk⟩ := hz
  exact ⟨k⁻¹, by rw [twistedConj_apply, MonoidHom.id_apply, inv_inv, hk]⟩

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- The units of the multiplier algebra have small `d`-th roots, for `d ≠ 0`. -/
theorem hasSmallRoots_units {d : ℕ} (hd : d ≠ 0) : HasSmallRoots d D.extension.Lˣ := by
  have h : PowerMapProperties d (∀ i, (D.extension.B i)ˣ) := PowerMapProperties.pi fun i => by
    let : CharZero (D.extension.B i) :=
      charZero_of_injective_algebraMap (algebraMap F (D.extension.B i)).injective
    exact powerMapProperties_units_field (D.extension.B i) hd
  exact (PowerMapProperties.of_equiv ContinuousMulEquiv.piUnits h).hasSmallRoots

variable [NeZero n]

theorem action_norm (ε : D.upper.G) : D.action (D.norm ε) = ε⁻¹ * D.norm ε * ε := by
  rw [norm, apply_orderedNorm, D.action_period, MulAut.one_apply]

theorem orderedNorm_succ' (m : ℕ) (x : D.upper.G) :
    orderedNorm D.action (m + 1) x = x * D.action (orderedNorm D.action m x) := by
  rw [apply_orderedNorm, orderedNorm_succ]
  group

theorem norm_twistedConj_action (x δ : D.upper.G) :
    D.norm (twistedConj D.action.toMonoidHom x δ) = x⁻¹ * D.norm δ * x := by
  rw [twistedConj_apply, MulEquiv.coe_toMonoidHom, norm, norm, orderedNorm_twistedConj,
    D.action_period, MulAut.one_apply]

/-- The automorphism `g ↦ ε θ(g) ε⁻¹` of the centralizer of the ordered norm of `ε`. -/
def normCentralizerAction (ε : D.upper.G) :
    D.upper.centralizer (D.norm ε) →* D.upper.centralizer (D.norm ε) :=
  (((MulAut.conj ε).toMonoidHom.comp D.action.toMonoidHom).comp
    (D.upper.centralizer (D.norm ε)).subtype).codRestrict _ fun g => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h := congrArg D.action (Subgroup.mem_centralizer_singleton_iff.mp g.property)
    rw [MulEquiv.map_mul, MulEquiv.map_mul, D.action_norm] at h
    change ε * D.action g.val * ε⁻¹ * D.norm ε = D.norm ε * (ε * D.action g.val * ε⁻¹)
    calc ε * D.action g.val * ε⁻¹ * D.norm ε
        = ε * (D.action g.val * (ε⁻¹ * D.norm ε * ε)) * ε⁻¹ := by group
      _ = ε * ((ε⁻¹ * D.norm ε * ε) * D.action g.val) * ε⁻¹ := by rw [h]
      _ = D.norm ε * (ε * D.action g.val * ε⁻¹) := by group

theorem normCentralizerAction_val (ε : D.upper.G) (g : D.upper.centralizer (D.norm ε)) :
    (D.normCentralizerAction ε g).val = ε * D.action g.val * ε⁻¹ :=
  rfl

theorem continuous_normCentralizerAction (ε : D.upper.G) :
    Continuous (D.normCentralizerAction ε) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact ((continuous_const.mul (D.continuous_action.comp continuous_subtype_val)).mul
    continuous_const).congr fun g => (D.normCentralizerAction_val ε g).symm

theorem normCentralizerAction_iterate (ε : D.upper.G) (s : D.upper.centralizer (D.norm ε))
    (m : ℕ) :
    ((D.normCentralizerAction ε)^[m] s).val =
      orderedNorm D.action m ε * (D.action ^ m) s.val * (orderedNorm D.action m ε)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', normCentralizerAction_val, ih, MulEquiv.map_mul,
      MulEquiv.map_mul, MulEquiv.map_inv, D.orderedNorm_succ', pow_succ', MulAut.mul_apply]
    group

theorem orderedNorm_mul_eq (ε : D.upper.G) (s : D.upper.centralizer (D.norm ε)) (m : ℕ) :
    orderedNorm D.action m (s.val * ε) =
      ((List.range m).map fun i => ((D.normCentralizerAction ε)^[i] s).val).prod *
        orderedNorm D.action m ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hτ := D.normCentralizerAction_iterate ε s m
    rw [orderedNorm_succ, orderedNorm_succ, ih, MulEquiv.map_mul (D.action ^ m) s.val ε]
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, hτ]
    group

/-- Local twisted conjugacy: if the ordered norm `ν` of `ε` is regular semisimple, then every
`ε'` near `ε` whose ordered norm has the multiplier and the characteristic polynomials of `ν` is
twisted conjugate to `ε`. -/
theorem eventually_exists_twistedConj_eq {ε : D.upper.G}
    (hν : D.upper.IsRegularSemisimple (D.norm ε)) :
    ∀ᶠ ε' in 𝓝[D.norm ⁻¹' D.upper.charpolyFibre (D.norm ε)] ε,
      ∃ x, twistedConj D.action.toMonoidHom x ε = ε' := by
  let := D.upper.centralizerCommGroup hν
  let T := D.upper.centralizer (D.norm ε)
  let τ : T →* T := D.normCentralizerAction ε
  have hd : D.degree ≠ 0 := D.cyclic.pos.ne'
  have hroots : HasSmallRoots D.degree T :=
    D.upper.hasSmallRoots_centralizer hν hd (D.hasSmallRoots_units hd)
  have hcob := hroots.eventually_exists_coboundary τ (D.continuous_normCentralizerAction ε)
    Filter.univ_mem
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).mp hcob
  let ψ : D.upper.G × D.upper.G → D.upper.G := fun p =>
    twistedConj D.action.toMonoidHom p.1 p.2 * ε⁻¹
  have hψ : Continuous ψ := by
    have h : Continuous fun p : D.upper.G × D.upper.G => p.1⁻¹ * p.2 * D.action p.1 * ε⁻¹ :=
      ((continuous_fst.inv.mul continuous_snd).mul (D.continuous_action.comp continuous_fst)).mul
        continuous_const
    exact h
  have hψ1 : ψ (1, ε) = 1 := by
    simp only [ψ, twistedConj_one, mul_inv_cancel]
  have hu' : ψ ⁻¹' u ∈ 𝓝 ((1 : D.upper.G), ε) :=
    hψ.continuousAt.preimage_mem_nhds (by rw [hψ1]; exact hu)
  obtain ⟨U₀, hU₀, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hu'
  have hA := D.upper.eventually_exists_conj_eq hν hU₀
  have hN : Tendsto D.norm (𝓝[D.norm ⁻¹' D.upper.charpolyFibre (D.norm ε)] ε)
      (𝓝[D.upper.charpolyFibre (D.norm ε)] (D.norm ε)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(D.continuous_norm.tendsto ε).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin⟩
  filter_upwards [hN.eventually hA, mem_nhdsWithin_of_mem_nhds hV] with ε' hε' hε'V
  obtain ⟨k, hkU, hk⟩ := hε'
  obtain ⟨ε'', hε''⟩ : ∃ e, e = twistedConj D.action.toMonoidHom k ε' := ⟨_, rfl⟩
  have hNε'' : D.norm ε'' = D.norm ε := by
    rw [hε'', D.norm_twistedConj_action, ← hk]
    group
  have hsν : ε'' * ε⁻¹ ∈ T := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 := D.action_norm ε''
    rw [hNε'', D.action_norm ε] at h1
    calc ε'' * ε⁻¹ * D.norm ε = ε'' * (ε⁻¹ * D.norm ε * ε) * ε⁻¹ := by group
      _ = ε'' * (ε''⁻¹ * D.norm ε * ε'') * ε⁻¹ := by rw [h1]
      _ = D.norm ε * (ε'' * ε⁻¹) := by group
  let s : T := ⟨ε'' * ε⁻¹, hsν⟩
  have hsu : s.val ∈ u := by
    have h := hUV (Set.mk_mem_prod hkU hε'V)
    change twistedConj D.action.toMonoidHom k ε' * ε⁻¹ ∈ u at h
    rw [← hε''] at h
    exact h
  have hL : ((List.range D.degree).map fun i => (τ^[i] s).val).prod = 1 := by
    have h := D.orderedNorm_mul_eq ε s D.degree
    have hs : s.val * ε = ε'' := by
      change ε'' * ε⁻¹ * ε = ε''
      group
    rw [hs] at h
    change D.norm ε'' = _ * D.norm ε at h
    rw [hNε''] at h
    exact mul_eq_right.mp h.symm
  have hP : ∏ i ∈ Finset.range D.degree, τ^[i] s = 1 :=
    Subtype.ext ((coe_prod_range_of_comm T mul_comm (fun i => τ^[i] s) D.degree).trans hL)
  obtain ⟨c, -, hc⟩ := hus hsu hP
  have hc' : c.val⁻¹ * (ε * D.action c.val * ε⁻¹) = ε'' * ε⁻¹ :=
    congrArg Subtype.val ((mul_comm c⁻¹ (τ c)).trans hc)
  have hε''c : twistedConj D.action.toMonoidHom c.val ε = ε'' := by
    rw [twistedConj_apply, MulEquiv.coe_toMonoidHom]
    calc c.val⁻¹ * ε * D.action c.val = c.val⁻¹ * (ε * D.action c.val * ε⁻¹) * ε := by group
      _ = ε'' * ε⁻¹ * ε := by rw [hc']
      _ = ε'' := by group
  refine ⟨c.val * k⁻¹, ?_⟩
  rw [← twistedConj_mul, hε''c, hε'', twistedConj_mul, mul_inv_cancel, twistedConj_one]

/-- The twisted conjugacy class of an element whose ordered norm is regular semisimple is
closed. -/
theorem isClosed_range_twistedConj {δ : D.upper.G}
    (hδ : D.upper.IsRegularSemisimple (D.norm δ)) :
    IsClosed (Set.range fun x : D.upper.G => twistedConj D.action.toMonoidHom x δ) := by
  refine isClosed_range_twistedConj_of_locally D.action.toMonoidHom δ
    ((D.upper.isClosed_charpolyFibre (D.norm δ)).preimage D.continuous_norm)
    (fun x => ?_) fun ε hε => ?_
  · change D.norm (twistedConj D.action.toMonoidHom x δ) ∈ D.upper.charpolyFibre (D.norm δ)
    rw [D.norm_twistedConj_action]
    exact D.upper.conj_mem_charpolyFibre (D.upper.mem_charpolyFibre_self _) x
  · have hε' : D.norm ε ∈ D.upper.charpolyFibre (D.norm δ) := hε
    have h := D.eventually_exists_twistedConj_eq
      (D.upper.isRegularSemisimple_of_mem_charpolyFibre hδ hε')
    rwa [D.upper.charpolyFibre_eq hε'] at h

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
