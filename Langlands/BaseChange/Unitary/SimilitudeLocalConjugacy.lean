import Langlands.BaseChange.Unitary.SimilitudeRegularUnitIntegrability
import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.Unitary.RegularCentralizerSmallRoots
import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.WeylDiscriminantTopology

open private exists_tendsto_conjugator from Langlands.BaseChange.Unitary.RegularUnitIntegrability

/-! # Local conjugacy of regular semisimple similitudes

For a similitude model `C` over a topological commutative ring `S`, consider a regular
semisimple similitude `y`. Every similitude `z` close to `y` with the same multiplier and the same
component characteristic polynomials is conjugate to `y` by a similitude close to the identity.
The centralizer of a regular semisimple similitude is commutative, and it has small `d`-th roots
whenever the units of `S` have small `d`-th roots. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open Filter Topology
open Langlands.Shimura (AlgebraInvolution)
open Langlands.LocalField

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Invertible scalars as units of the matrix product. -/
abbrev scalarUnit : Sˣ →* C.H := AlgebraInvolution.scalarUnits (A := C.unitary.R)

theorem scalarUnit_commute (c : Sˣ) (g : C.H) : C.scalarUnit c * g = g * C.scalarUnit c :=
  (AlgebraInvolution.scalarUnits_commute c g).eq

theorem adjoint_units (g : C.H) : C.adjoint.units g = (C.unitary.twist g)⁻¹ :=
  Units.ext rfl

/-- A unit `g` with `g · twist(g)⁻¹ = ρ` is a similitude with multiplier `ρ`. -/
def ofTwist (g : C.H) (ρ : Sˣ) (h : g * (C.unitary.twist g)⁻¹ = C.scalarUnit ρ) : C.G :=
  ⟨(g, ρ), (C.adjoint.mem_similitudes_iff_units _).mpr (by rw [C.adjoint_units]; exact h)⟩

@[simp] theorem matrixUnit_ofTwist (g : C.H) (ρ : Sˣ)
    (h : g * (C.unitary.twist g)⁻¹ = C.scalarUnit ρ) : C.matrixUnit (C.ofTwist g ρ h) = g :=
  rfl

/-- The twist preserves the centralizer of the matrix of a similitude. -/
theorem twist_mem_centralizer {y : C.G} {g : C.H}
    (hg : g ∈ Subgroup.centralizer ({C.matrixUnit y} : Set C.H)) :
    C.unitary.twist g ∈ Subgroup.centralizer ({C.matrixUnit y} : Set C.H) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
  have h := congrArg C.unitary.twist hg
  rw [map_mul, map_mul, C.twist_matrixUnit] at h
  have hc : C.unitary.twist g * (C.scalarUnit (C.multiplier y))⁻¹ =
      (C.scalarUnit (C.multiplier y))⁻¹ * C.unitary.twist g := by
    rw [← map_inv]
    exact (C.scalarUnit_commute _ _).symm
  rw [← mul_assoc, hc, mul_assoc, mul_assoc] at h
  exact mul_left_cancel h

/-- The twist, restricted to the centralizer of the matrix of a similitude. -/
def centralizerTwist (y : C.G) :
    Subgroup.centralizer ({C.matrixUnit y} : Set C.H) →*
      Subgroup.centralizer ({C.matrixUnit y} : Set C.H) :=
  (C.unitary.twist.toMonoidHom.comp
    (Subgroup.centralizer ({C.matrixUnit y} : Set C.H)).subtype).codRestrict _
    fun g => C.twist_mem_centralizer g.property

@[simp] theorem centralizerTwist_val (y : C.G)
    (g : Subgroup.centralizer ({C.matrixUnit y} : Set C.H)) :
    (C.centralizerTwist y g).val = C.unitary.twist g.val :=
  rfl

theorem continuous_centralizerTwist (y : C.G) : Continuous (C.centralizerTwist y) :=
  (C.unitary.continuous_twist.comp continuous_subtype_val).subtype_mk _

/-- Invertible scalars lie in every centralizer. -/
def scalarCentralizer (y : C.G) : Sˣ →* Subgroup.centralizer ({C.matrixUnit y} : Set C.H) :=
  C.scalarUnit.codRestrict _ fun c =>
    Subgroup.mem_centralizer_singleton_iff.mpr (C.scalarUnit_commute c _)

/-- The similitudes with the same multiplier and the same component characteristic polynomials
as `y`. -/
def charpolyFibre (y : C.G) : Set C.G :=
  {z | C.multiplier z = C.multiplier y ∧
    ∀ w, ((C.matrixUnit z).val w).charpoly = ((C.matrixUnit y).val w).charpoly}

theorem continuous_multiplier : Continuous C.multiplier :=
  continuous_snd.comp continuous_subtype_val

theorem isClosed_charpolyFibre [IsTopologicalRing S] [T2Space S] (y : C.G) :
    IsClosed (C.charpolyFibre y) := by
  classical
  rw [charpolyFibre, Set.ofPred_and]
  refine IsClosed.inter (isClosed_eq C.continuous_multiplier continuous_const) ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun w => ?_
  have he : {z : C.G | ((C.matrixUnit z).val w).charpoly = ((C.matrixUnit y).val w).charpoly} =
      ⋂ k : ℕ, {z : C.G | ((C.matrixUnit z).val w).charpoly.coeff k =
        ((C.matrixUnit y).val w).charpoly.coeff k} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Polynomial.ext_iff]
  rw [he]
  exact isClosed_iInter fun k => isClosed_eq
    ((continuous_matrix_charpoly_coeff k).comp
      ((continuous_apply w).comp (Units.continuous_val.comp C.continuous_matrixUnit)))
    continuous_const

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- Conjugating by a unit that carries `y` to a similitude with the same multiplier, the
quotient `twist(g)⁻¹ g` centralizes the matrix of `y`. -/
theorem twist_inv_mul_mem_centralizer {y z : C.G} (hμ : C.multiplier z = C.multiplier y)
    {g : C.H} (hg : g * C.matrixUnit y * g⁻¹ = C.matrixUnit z) :
    (C.unitary.twist g)⁻¹ * g ∈ Subgroup.centralizer ({C.matrixUnit y} : Set C.H) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  set Y := C.matrixUnit y
  set c := C.scalarUnit (C.multiplier y)
  set t := C.unitary.twist g
  have h1 := congrArg C.unitary.twist hg
  rw [map_mul, map_mul, map_inv, C.twist_matrixUnit, C.twist_matrixUnit, hμ, ← hg] at h1
  have hc : t * c⁻¹ = c⁻¹ * t := by
    rw [← map_inv]
    exact (C.scalarUnit_commute _ _).symm
  have h2 : c⁻¹ * (t * Y * t⁻¹) = c⁻¹ * (g * Y * g⁻¹) := by
    rw [← h1, ← mul_assoc t, hc]
    simp only [mul_assoc]
    rfl
  have h3 := mul_left_cancel h2
  calc t⁻¹ * g * Y = t⁻¹ * (g * Y * g⁻¹) * g := by group
    _ = t⁻¹ * (t * Y * t⁻¹) * g := by rw [h3]
    _ = Y * (t⁻¹ * g) := by group

/-- Local conjugacy: every similitude near a regular semisimple `y`, with the multiplier and the
component characteristic polynomials of `y`, is conjugate to `y` by a similitude in any
prescribed neighbourhood of the identity. -/
theorem eventually_exists_conj_eq {y : C.G} (hy : C.IsRegularSemisimple y) {U : Set C.G}
    (hU : U ∈ 𝓝 1) :
    ∀ᶠ z in 𝓝[C.charpolyFibre y] y, ∃ k ∈ U, k * y * k⁻¹ = z := by
  classical
  set Y := C.matrixUnit y
  let A := Subgroup.centralizer ({Y} : Set C.H)
  have hf : Tendsto (fun z : C.G => C.matrixUnit z) (𝓝[C.charpolyFibre y] y) (𝓝 Y) :=
    (C.continuous_matrixUnit.tendsto y).mono_left nhdsWithin_le_nhds
  have hchar : ∀ᶠ z in 𝓝[C.charpolyFibre y] y,
      ∀ w, ((C.matrixUnit z).val w).charpoly = (Y.val w).charpoly :=
    eventually_nhdsWithin_of_forall fun z hz => hz.2
  obtain ⟨a, ha1, haY⟩ := exists_tendsto_conjugator C.unitary hy hf hchar
  have hU' := hU
  rw [C.isClosedEmbedding_matrixUnit.isInducing.nhds_eq_comap, map_one] at hU'
  obtain ⟨U₁, hU₁, hU₁U⟩ := mem_comap.mp hU'
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ : ∃ W₁ ∈ 𝓝 (1 : C.H), ∃ W₂ ∈ 𝓝 (1 : C.H),
      ∀ p ∈ W₁, ∀ q ∈ W₂, p * q ∈ U₁ := by
    have hm := continuous_mul.tendsto ((1 : C.H), (1 : C.H))
    rw [mul_one] at hm
    obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.mp (hm hU₁)
    exact ⟨V₁, hV₁, V₂, hV₂, fun p hp q hq => hV (Set.mk_mem_prod hp hq)⟩
  let := C.unitary.regularCentralizerCommGroup hy
  have hroots := C.unitary.hasSmallRoots_regularCentralizer hy (d := 2) two_ne_zero
  let V : Set A := Subtype.val ⁻¹' W₂
  have hV : V ∈ 𝓝 (1 : A) := continuous_subtype_val.continuousAt.preimage_mem_nhds hW₂
  have hcrux := hroots.eventually_exists_coboundary (C.centralizerTwist y)
    (C.continuous_centralizerTwist y) hV
  obtain ⟨P, hP, hPgood⟩ := (mem_nhds_subtype _ _ _).mp hcrux
  have hs : Tendsto (fun z => (C.unitary.twist (a z))⁻¹ * a z) (𝓝[C.charpolyFibre y] y)
      (𝓝 1) := by
    have h1 : Tendsto (fun z => C.unitary.twist (a z)) (𝓝[C.charpolyFibre y] y) (𝓝 1) := by
      have h := (C.unitary.continuous_twist.tendsto 1).comp ha1
      rw [map_one] at h
      exact h
    simpa using h1.inv.mul ha1
  filter_upwards [ha1 hW₁, haY, hs hP, self_mem_nhdsWithin] with z hzW hzY hzP hzΦ
  set g := a z
  have hsA := C.twist_inv_mul_mem_centralizer hzΦ.1 hzY
  let s : A := ⟨(C.unitary.twist g)⁻¹ * g, hsA⟩
  have hnorm : ∏ i ∈ Finset.range 2, (⇑(C.centralizerTwist y))^[i] s = 1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, Function.iterate_zero_apply,
      Function.iterate_one]
    apply Subtype.ext
    change (C.unitary.twist g)⁻¹ * g * C.unitary.twist ((C.unitary.twist g)⁻¹ * g) = 1
    rw [map_mul, map_inv, C.unitary.twist_twist]
    group
  obtain ⟨c, hcV, hc⟩ := hPgood (show s.val ∈ P from hzP) hnorm
  have hcval : C.unitary.twist c.val = (C.unitary.twist g)⁻¹ * g * c.val := by
    have h := congrArg Subtype.val hc
    change C.unitary.twist c.val * c.val⁻¹ = (C.unitary.twist g)⁻¹ * g at h
    rw [mul_inv_eq_iff_eq_mul] at h
    exact h
  have hk : (g * c.val) * (C.unitary.twist (g * c.val))⁻¹ = C.scalarUnit 1 := by
    rw [map_one, map_mul, hcval]
    group
  refine ⟨C.ofTwist (g * c.val) 1 hk, hU₁U (hW g hzW c.val hcV), ?_⟩
  apply C.matrixUnit_injective
  have hcY : c.val * Y = Y * c.val := Subgroup.mem_centralizer_singleton_iff.mp c.property
  rw [map_mul, map_mul, map_inv, C.matrixUnit_ofTwist, ← hzY]
  calc g * c.val * Y * (g * c.val)⁻¹ = g * (c.val * Y) * c.val⁻¹ * g⁻¹ := by group
    _ = g * (Y * c.val) * c.val⁻¹ * g⁻¹ := by rw [hcY]
    _ = g * Y * g⁻¹ := by group

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The matrices of elements of the centralizer of `ν` commute with the matrix of `ν`. -/
theorem matrixUnit_commute_of_mem_centralizer {ν g : C.G} (hg : g ∈ C.centralizer ν) :
    C.matrixUnit g * C.matrixUnit ν = C.matrixUnit ν * C.matrixUnit g := by
  rw [← map_mul, Subgroup.mem_centralizer_singleton_iff.mp hg, map_mul]

/-- The centralizer of a regular semisimple similitude is commutative. -/
abbrev centralizerCommGroup {ν : C.G} (hν : C.IsRegularSemisimple ν) :
    CommGroup (C.centralizer ν) where
  __ := (inferInstance : Group (C.centralizer ν))
  mul_comm a b := Subtype.ext (C.matrixUnit_injective (by
    have ha : Commute (C.matrixUnit a.val) (C.matrixUnit ν) :=
      C.matrixUnit_commute_of_mem_centralizer a.property
    have hb : Commute (C.matrixUnit b.val) (C.matrixUnit ν) :=
      C.matrixUnit_commute_of_mem_centralizer b.property
    have h := Commute.units_of_val (C.unitary.commute_of_commute_regular hν ha.units_val hb.units_val)
    change C.matrixUnit (a.val * b.val) = C.matrixUnit (b.val * a.val)
    rw [map_mul, map_mul]
    exact h.eq))

/-- The matrices of the centralizer of `ν`, as elements of the centralizer of its matrix. -/
def centralizerMatrix (ν : C.G) :
    C.centralizer ν →* Subgroup.centralizer ({C.matrixUnit ν} : Set C.H) :=
  (C.matrixUnit.comp (C.centralizer ν).subtype).codRestrict _ fun g =>
    Subgroup.mem_centralizer_singleton_iff.mpr (C.matrixUnit_commute_of_mem_centralizer g.property)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem continuous_centralizerMatrix (ν : C.G) : Continuous (C.centralizerMatrix ν) :=
  (C.continuous_matrixUnit.comp continuous_subtype_val).subtype_mk _

theorem centralizerMatrix_injective (ν : C.G) : Function.Injective (C.centralizerMatrix ν) :=
  fun _ _ h => Subtype.ext (C.matrixUnit_injective (congrArg Subtype.val h))

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem continuous_scalarMatrix_of_commRing : Continuous C.scalarMatrix := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  have hs : Continuous (fun s : S => C.scalar s w) :=
    (continuous_apply w).comp C.scalar_closedEmbedding.continuous
  by_cases h : i = j
  · simpa [C.scalarMatrix_apply, h] using hs
  · simpa [C.scalarMatrix_apply, h] using
      (continuous_const : Continuous fun _ : S => (0 : C.unitary.B w))

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem continuous_scalarUnit : Continuous C.scalarUnit :=
  Continuous.units_map _ C.continuous_scalarMatrix_of_commRing

/-- If the units of `S` have small `d`-th roots, so does the centralizer of a regular semisimple
similitude. -/
theorem hasSmallRoots_centralizer {ν : C.G} (hν : C.IsRegularSemisimple ν) {d : ℕ} (hd : d ≠ 0)
    (hS : HasSmallRoots d Sˣ) :
    letI := C.centralizerCommGroup hν
    HasSmallRoots d (C.centralizer ν) := by
  classical
  let := C.centralizerCommGroup hν
  let A := Subgroup.centralizer ({C.matrixUnit ν} : Set C.H)
  let := C.unitary.regularCentralizerCommGroup hν
  have hA := C.unitary.hasSmallRoots_regularCentralizer hν hd
  let φ := C.centralizerMatrix ν
  have hφ1 : Tendsto φ (𝓝 1) (𝓝 1) := by
    have h := (C.continuous_centralizerMatrix ν).tendsto 1
    rw [map_one] at h
    exact h
  refine ⟨?_, fun U hU => ?_⟩
  · filter_upwards [hφ1.eventually hA.1] with t ht htd
    apply C.centralizerMatrix_injective ν
    rw [map_one]
    apply ht
    rw [← map_pow, htd, map_one]
  · have hind : IsInducing (fun t : C.centralizer ν => C.matrixUnit t.val) :=
      C.isClosedEmbedding_matrixUnit.isInducing.comp IsInducing.subtypeVal
    have hU' := hU
    rw [hind.nhds_eq_comap] at hU'
    obtain ⟨U₁, hU₁, hU₁U⟩ := mem_comap.mp hU'
    have hU₁' : U₁ ∈ 𝓝 (1 : C.H) := by simpa using hU₁
    obtain ⟨Q, hQ, hQgood⟩ := (mem_nhds_subtype _ _ _).mp hA.1
    have hQ' : Q ∈ 𝓝 (1 : C.H) := hQ
    have hψ : Tendsto (fun p : C.H × Sˣ =>
        p.1 * (C.unitary.twist p.1)⁻¹ * (C.scalarUnit p.2)⁻¹) (𝓝 (1, 1)) (𝓝 1) := by
      have hc : Continuous (fun p : C.H × Sˣ =>
          p.1 * (C.unitary.twist p.1)⁻¹ * (C.scalarUnit p.2)⁻¹) :=
        (continuous_fst.mul (C.unitary.continuous_twist.comp continuous_fst).inv).mul
          (C.continuous_scalarUnit.comp continuous_snd).inv
      simpa using hc.tendsto (1, 1)
    obtain ⟨V', hV', W', hW', hVW⟩ := mem_nhds_prod_iff.mp (hψ hQ')
    let V'' : Set A := Subtype.val ⁻¹' (U₁ ∩ V')
    have hV'' : V'' ∈ 𝓝 (1 : A) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Filter.inter_mem hU₁' hV')
    have h1 := hA.2 V'' hV''
    have h2 := hS.2 W' hW'
    have hμ1 : Tendsto (fun t : C.centralizer ν => C.multiplier t.val) (𝓝 1) (𝓝 1) := by
      have h := (C.continuous_multiplier.comp continuous_subtype_val).tendsto (1 : C.centralizer ν)
      rw [Function.comp_apply, OneMemClass.coe_one, map_one] at h
      exact h
    filter_upwards [hφ1 h1, hμ1 h2] with t ht1 ht2
    obtain ⟨r, hrV, hr⟩ := ht1
    obtain ⟨ρ, hρW, hρ⟩ := ht2
    dsimp only at hr hρ
    let q : A := r * (C.centralizerTwist ν r)⁻¹ * (C.scalarCentralizer ν ρ)⁻¹
    have hqQ : q.val ∈ Q := hVW (Set.mk_mem_prod hrV.2 hρW)
    have hqd : q ^ d = 1 := by
      change (r * (C.centralizerTwist ν r)⁻¹ * (C.scalarCentralizer ν ρ)⁻¹) ^ d = 1
      rw [mul_pow, mul_pow, inv_pow, inv_pow, ← map_pow, ← map_pow, hr, hρ]
      apply Subtype.ext
      change C.matrixUnit t.val * (C.unitary.twist (C.matrixUnit t.val))⁻¹ *
        (C.scalarUnit (C.multiplier t.val))⁻¹ = 1
      rw [C.twist_matrixUnit]
      group
    have hq1 : q = 1 := hQgood hqQ hqd
    have hsim : r.val * (C.unitary.twist r.val)⁻¹ = C.scalarUnit ρ := by
      have h := congrArg Subtype.val hq1
      change r.val * (C.unitary.twist r.val)⁻¹ * (C.scalarUnit ρ)⁻¹ = 1 at h
      exact mul_inv_eq_one.mp h
    let g : C.G := C.ofTwist r.val ρ hsim
    have hgν : g ∈ C.centralizer ν := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      apply C.matrixUnit_injective
      rw [map_mul, map_mul, C.matrixUnit_ofTwist]
      exact Subgroup.mem_centralizer_singleton_iff.mp r.property
    refine ⟨⟨g, hgν⟩, hU₁U hrV.1, ?_⟩
    apply C.centralizerMatrix_injective ν
    change φ (⟨g, hgν⟩ ^ d) = φ t
    rw [map_pow, ← hr]
    rfl

end SimilitudeModel

end Langlands.BaseChange.Unitary
