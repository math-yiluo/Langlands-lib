import Langlands.Covering.KazhdanPatterson.KPLeviScalarPowerCommute
import Langlands.Covering.MetaplecticInducedFiniteRepresentatives
import Langlands.Global.AdelesLocallyCompactProof
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! # Small abelian lifts of finite ideles -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open GeneralLinear Global Covering.GenuineAutomorphic Filter
open scoped _root_.Topology Pointwise
open private IdelePowerClass idelePowerClassMap finiteIdelePowerClassMap
  isOpenMap_finiteIdelePowerClassMap surjective_idelePowerClassMap
  exists_rational_mul_power_of_class_one from
  Langlands.Covering.MetaplecticInducedFiniteRepresentatives

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The scalar map on ideles whose infinite components are all one. -/
def finiteBlockScalar (K : Type) [Field K] [NumberField K] (r : ℕ) :
    FiniteIdeles K →* AdelicGL K r :=
  scalar.comp (finiteIdelesInclusion K).toMonoidHom

/-- Lift a sufficiently small open subgroup of finite ideles inside any given
neighborhood of the identity of the cover. -/
theorem exists_small_scalarLift {p : G →* AdelicGL K r}
    (ho : IsOpenMap p) (hi : IsLocallyInjective p) {s : Set G} (hs : s ∈ 𝓝 1) :
    ∃ (U : Subgroup G) (V : OpenSubgroup (FiniteIdeles K)),
      (U : Set G) ⊆ s ∧ U ≤ blockScalarPreimage p ∧ (∀ u w : U, Commute u.val w.val) ∧
      ∀ v ∈ V, ∃ u : U, p u.val = finiteBlockScalar K r v := by
  obtain ⟨O,hO,h1,hp⟩ := hi 1
  obtain ⟨W,hW,_,hinv,hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset
    (inter_mem (hO.mem_nhds h1) hs)
  have hw := mem_of_mem_nhds hW
  have hwsub (x : G) (hx : x ∈ W) : x ∈ O ∩ s := hm ⟨x,hx,1,hw,mul_one x⟩
  let t := finiteBlockScalar K r
  have ht : Continuous t := scalarContinuous.continuous.comp (finiteIdelesInclusion K).continuous
  have h : t ⁻¹' (p '' W) ∈ 𝓝 (1 : FiniteIdeles K) := by
    apply ht.continuousAt.preimage_mem_nhds
    rw [map_one, ← map_one p]
    exact ho.image_mem_nhds hW
  let : LocallyCompactSpace (FiniteAdeles K) := finiteAdeles_locallyCompactSpace K
  let : TotallyDisconnectedSpace (FiniteAdeles K) := finiteAdeles_totallyDisconnectedSpace K
  let : TotallyDisconnectedSpace (FiniteIdeles K) :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨V,_,hV⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (FiniteIdeles K)).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ h
  let A := (V.toSubgroup.map t).comap p
  have hl (x : G) (ho' : x ∈ O) (ha : x ∈ A) : x ∈ W := by
    obtain ⟨v,hv,he⟩ := ha
    obtain ⟨y,hy,hy'⟩ := hV hv
    exact hp (hwsub y hy).1 ho' (hy'.trans he) ▸ hy
  let U : Subgroup G := {
    carrier := W ∩ A
    one_mem' := ⟨hw,A.one_mem⟩
    inv_mem' := fun {x} hx => ⟨show x⁻¹ ∈ W from hinv ▸ (show x⁻¹ ∈ W⁻¹ by simpa using hx.1),
      A.inv_mem hx.2⟩
    mul_mem' := fun {x y} hx hy =>
      let ha := A.mul_mem hx.2 hy.2
      ⟨hl _ (hm ⟨x,hx.1,y,hy.1,rfl⟩).1 ha, ha⟩ }
  refine ⟨U,V,fun x hx => (hwsub x hx.1).2,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,he⟩ := hx.2
    exact ⟨finiteIdelesInclusion K v,he⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩
    change x * y = y * x
    apply hp (hm ⟨x,hx.1,y,hy.1,rfl⟩).1 (hm ⟨y,hy.1,x,hx.1,rfl⟩).1
    obtain ⟨v,_,he⟩ := hx.2
    obtain ⟨w,_,hf⟩ := hy.2
    rw [map_mul, map_mul, ← he, ← hf, ← map_mul, ← map_mul, mul_comm]
  · intro v hv
    obtain ⟨x,hx,he⟩ := hV hv
    exact ⟨⟨x,hx,v,hv,he.symm⟩,he⟩

/-- Finite representatives for the idele group modulo rational scalars, a finite
idele level and powers. -/
theorem finite_idele_scalar_representatives (n : ℕ) (hn : 0 < n)
    (V : OpenSubgroup (FiniteIdeles K)) :
    ∃ (k : ℕ) (d : Fin k → Ideles K), ∀ z : Ideles K,
      ∃ (i : Fin k) (a : Kˣ) (v : V) (y : Ideles K),
        z = d i * diagonalUnits K a * finiteIdelesInclusion K v.val * y ^ n := by
  classical
  let Q := IdelePowerClass K n
  let q := idelePowerClassMap (K := K) n
  let T := finiteIdelePowerClassMap n '' (V : Set (FiniteIdeles K))
  have hT : T ∈ 𝓝 (1 : Q) := (isOpenMap_finiteIdelePowerClassMap n hn _ V.isOpen).mem_nhds
    ⟨1,V.one_mem,map_one _⟩
  let : CompactSpace Q := (ideleClassPowerQuotientProfinite_proof K n hn).2.1
  let N := fun a : Q => {b | a⁻¹ * b ∈ T}
  have hN (a : Q) : N a ∈ 𝓝 a := by
    apply (show Continuous (fun b : Q => a⁻¹ * b) from continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    rwa [inv_mul_cancel]
  obtain ⟨S,hS⟩ := CompactSpace.elim_nhds_subcover N hN
  choose f hf using (surjective_idelePowerClassMap (K := K) n)
  let e := (Fintype.equivFin S).symm
  refine ⟨_,fun i => f (e i),?_⟩
  intro z
  have hz : q z ∈ ⋃ a ∈ S, N a := by rw [hS]; trivial
  obtain ⟨a,ha,v,hv,he⟩ := Set.mem_iUnion₂.mp hz
  change q (finiteIdelesInclusion K v) = a⁻¹ * q z at he
  have hc : q ((f a * finiteIdelesInclusion K v)⁻¹ * z) = 1 := by
    rw [map_mul, map_inv, map_mul, he, show q (f a) = a from hf a, mul_inv_cancel_left, inv_mul_cancel]
  obtain ⟨b,y,hy⟩ := exists_rational_mul_power_of_class_one n hc
  refine ⟨e.symm ⟨a,ha⟩, b, ⟨v,hv⟩, y, ?_⟩
  simp only [e.apply_symm_apply]
  rw [inv_mul_eq_iff_eq_mul.mp hy]
  ac_rfl

end Langlands.KazhdanPatterson
