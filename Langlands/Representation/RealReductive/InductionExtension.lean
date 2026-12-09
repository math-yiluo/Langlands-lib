import Langlands.Representation.RealReductive.ParabolicNilradical
import Langlands.Representation.RealReductive.Induction

/-!
# The subgroup `Z_G(A) N`, its inducing representation, and extension from `K` to `G`

For a parabolic pair `P` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`, with
`K = R.maximalCompact`, `Z_G(A) = P.leviSubgroup`, `M = P.zeroLeviSubgroup`, split component
`𝔞 = P.splitPart` and nilradical subgroup `N = P.nilradicalSubgroup`, this module provides:

* `inducingSubgroup`: the closed subgroup `Z_G(A) N` of `G`, the preimage of the closed subgroup
  `Z_G(A) N_q = P.parabolicUnits` of `𝔸ˣ` (module `ParabolicContraction`), whose elements are the
  products `z n` (`exists_eq_mul_of_mem_inducingSubgroup`, using `N_q = N` from the module
  `ParabolicNilradical`);
* `exists_compact_mul_inducing`: `G = K · Z_G(A) N`; `mem_zeroLeviSubgroup_of_mem_inducing`:
  `K ∩ Z_G(A) N ⊆ M`; `isQuotientMap_compact_mul_inducing`: `(k, s) ↦ k s` is a quotient map
  `K × Z_G(A) N → G`;
* `inducingLevi`: the continuous homomorphism `z n ↦ z` from `Z_G(A) N` to `Z_G(A)`;
* `inducingRep σ ν`: the representation `z n ↦ e^{(ν + ρ)(H)} σ(m)` of `Z_G(A) N` on the space of
  `σ`, for `z = m exp H` with `m ∈ M`, `H ∈ 𝔞`, jointly continuous
  (`continuous_inducingRep_apply`) and equal to `σ` on `M ∩ Z_G(A) N` (`inducingRep_of_mem`);
* `apply_mul_inducing_of_mem_normalizedInductionSmooth`: every smooth vector `F` of the
  normalized induced representation satisfies `F(g s) = inducingRep σ ν s⁻¹ (F g)` for all
  `s ∈ Z_G(A) N`;
* `compactExtension σ ν f`: for `f : K → E` with `f(k m) = σ(m)⁻¹ f(k)` on `K ∩ M`
  (`IsCompactCovariant`), the function `F(k s) = inducingRep σ ν s⁻¹ (f k)` on `G`, well defined
  (`compactExtension_eq`), extending `f` (`compactExtension_apply_compact`), covariant under
  `Z_G(A) N` (`compactExtension_mul`) and continuous when `f` is
  (`continuous_compactExtension`).

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (Princeton,
1986), Ch. VII, §1, passes from the induced picture to the compact picture by restricting
functions on `G` to `K`; `compactExtension` goes in the other direction, using `G = K M A N`.
-/

set_option autoImplicit false

noncomputable section

open Topology

universe u v w

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

-- As in the modules this one imports: these local instances give the topological group
-- structure on `𝔞` used for the continuity of `inducingRep`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## The subgroup `Z_G(A) N` of `G` -/

/-- **The subgroup `Z_G(A) N` of `G`**: the preimage of the closed subgroup `Z_G(A) N_q` of `𝔸ˣ`;
its elements are the products `z n` with `z ∈ Z_G(A)` and `n ∈ N`
(`exists_eq_mul_of_mem_inducingSubgroup`). -/
def inducingSubgroup : Subgroup G :=
  P.parabolicUnits.comap R.toUnits

theorem isClosed_inducingSubgroup : IsClosed (P.inducingSubgroup : Set G) :=
  P.isClosed_parabolicUnits.preimage R.isEmbedding.continuous

theorem leviSubgroup_le_inducingSubgroup : P.leviSubgroup ≤ P.inducingSubgroup :=
  fun _ hz => P.leviUnits_le_parabolicUnits (P.toUnits_mem_leviUnits_iff.mpr hz)

theorem nilradicalSubgroup_le_inducingSubgroup : P.nilradicalSubgroup ≤ P.inducingSubgroup :=
  fun _ hn =>
    P.contractUnits_le_parabolicUnits (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)

theorem exists_eq_mul_of_mem_inducingSubgroup {s : G} (hs : s ∈ P.inducingSubgroup) :
    ∃ z ∈ P.leviSubgroup, ∃ n ∈ P.nilradicalSubgroup, z * n = s := by
  obtain ⟨z', hz', n', hn', h⟩ := P.mem_parabolicUnits_iff.mp (Subgroup.mem_comap.mp hs)
  obtain ⟨z, rfl⟩ := (P.mem_leviUnits.mp hz').1
  obtain ⟨n, hn, rfl⟩ := P.contractUnits_le_map_nilradicalSubgroup hn'
  exact ⟨z, P.toUnits_mem_leviUnits_iff.mp hz', n, hn,
    R.isEmbedding.injective (by rw [map_mul]; exact h)⟩

/-- **`G = K · Z_G(A) N`**. -/
theorem exists_compact_mul_inducing (g : G) :
    ∃ k : R.maximalCompact, ∃ s : P.inducingSubgroup, (k : G) * s = g := by
  obtain ⟨k', ⟨k, rfl⟩, s', hs', h⟩ := P.exists_compact_mul_parabolicUnits ⟨g, rfl⟩
  obtain ⟨s, rfl⟩ := P.parabolicUnits_le_range hs'
  exact ⟨k, ⟨s, hs'⟩, R.isEmbedding.injective (by rw [map_mul]; exact h)⟩

/-- **`K ∩ Z_G(A) N ⊆ M`**. -/
theorem mem_zeroLeviSubgroup_of_mem_inducing {m : G} (hK : m ∈ R.maximalCompact)
    (hS : m ∈ P.inducingSubgroup) : m ∈ P.zeroLeviSubgroup := by
  have hz : m ∈ P.leviSubgroup := P.toUnits_mem_leviUnits_iff.mp
    (P.mem_leviUnits_of_mem_compact (Subgroup.mem_comap.mp hS) ⟨⟨m, hK⟩, rfl⟩)
  exact ⟨hz, fun χ hχ => P.sq_eq_one_of_mem_maximalCompact χ hχ ⟨m, hz⟩ hK⟩

/-- The multiplication map `K × Z_G(A) N → G`, `(k, s) ↦ k s`, is a quotient map: it is
continuous, surjective, and closed because `K` is compact and `Z_G(A) N` is closed. -/
theorem isQuotientMap_compact_mul_inducing :
    IsQuotientMap (fun p : R.maximalCompact × P.inducingSubgroup => (p.1 : G) * p.2) := by
  have hcont : Continuous (fun p : R.maximalCompact × P.inducingSubgroup => (p.1 : G) * p.2) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hsurj : Function.Surjective
      (fun p : R.maximalCompact × P.inducingSubgroup => (p.1 : G) * p.2) := fun g => by
    obtain ⟨k, s, h⟩ := P.exists_compact_mul_inducing g
    exact ⟨(k, s), h⟩
  have hclosed : IsClosedMap
      (fun p : R.maximalCompact × P.inducingSubgroup => (p.1 : G) * p.2) := by
    intro C hC
    let e : R.maximalCompact × P.inducingSubgroup → R.maximalCompact × G := fun p => (p.1, p.2)
    have he : IsClosedEmbedding e :=
      IsClosedEmbedding.id.prodMap P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal
    let T : R.maximalCompact × G → R.maximalCompact × G := fun p => (p.1, (p.1 : G) * p.2)
    let T' : R.maximalCompact × G → R.maximalCompact × G := fun p => (p.1, (p.1 : G)⁻¹ * p.2)
    have hT' : Continuous T' :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd)
    have hTimage : ∀ D : Set (R.maximalCompact × G), T '' D = T' ⁻¹' D := fun D =>
      congrFun (Set.image_eq_preimage_of_inverse (f := T) (g := T')
        (fun p => Prod.ext rfl (inv_mul_cancel_left (p.1 : G) p.2))
        (fun p => Prod.ext rfl (mul_inv_cancel_left (p.1 : G) p.2))) D
    have himage : (fun p : R.maximalCompact × P.inducingSubgroup => (p.1 : G) * p.2) '' C =
        Prod.snd '' (T '' (e '' C)) := by
      rw [Set.image_image, Set.image_image]
    rw [himage, hTimage]
    exact isClosedMap_snd_of_compactSpace _ ((he.isClosedMap _ hC).preimage hT')
  exact hclosed.isQuotientMap hcont hsurj

/-! ## The `Z_G(A)`-component -/

/-- The inclusion `Z_G(A) N → Z_G(A) N_q`. -/
def toParabolicUnits : P.inducingSubgroup →* P.parabolicUnits :=
  (R.toUnits.comp P.inducingSubgroup.subtype).codRestrict P.parabolicUnits fun s => s.2

/-- **The homomorphism `z n ↦ z`** from `Z_G(A) N` onto `Z_G(A)`. -/
def inducingLevi : P.inducingSubgroup →* P.leviSubgroup :=
  (R.rangeEquiv.symm.toMulEquiv.toMonoidHom.comp
      ((Subgroup.inclusion fun _ hu => (P.mem_leviUnits.mp hu).1).comp
        (P.leviPart.comp P.toParabolicUnits))).codRestrict P.leviSubgroup fun s => by
    rw [← P.toUnits_mem_leviUnits_iff]
    change R.toUnits (R.rangeEquiv.symm ⟨_, _⟩) ∈ P.leviUnits
    rw [R.toUnits_rangeEquiv_symm]
    exact (P.leviPart (P.toParabolicUnits s)).2

theorem toUnits_inducingLevi (s : P.inducingSubgroup) :
    R.toUnits (P.inducingLevi s) = P.leviPartUnit (P.toParabolicUnits s) := by
  change R.toUnits (R.rangeEquiv.symm ⟨_, _⟩) = _
  rw [R.toUnits_rangeEquiv_symm]
  rfl

theorem inducingLevi_eq {s : P.inducingSubgroup} {z n : G} (hz : z ∈ P.leviSubgroup)
    (hn : n ∈ P.nilradicalSubgroup) (h : z * n = s) : (P.inducingLevi s : G) = z := by
  apply R.isEmbedding.injective
  rw [toUnits_inducingLevi]
  refine P.leviPartUnit_eq (P.toUnits_mem_leviUnits_iff.mpr hz)
    (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn) ?_
  rw [← map_mul, h]
  rfl

theorem continuous_inducingLevi : Continuous P.inducingLevi := by
  have h1 : Continuous P.toParabolicUnits :=
    (R.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have h2 : Continuous fun s => (Subgroup.inclusion (fun _ hu => (P.mem_leviUnits.mp hu).1)
      (P.leviPart (P.toParabolicUnits s)) : R.toUnits.range) :=
    (continuous_subtype_val.comp (P.continuous_leviPart.comp h1)).subtype_mk _
  exact (R.rangeEquiv.symm.continuous.comp h2).subtype_mk _

/-! ## The inducing representation of `Z_G(A) N` -/

theorem splitCoord_one : P.splitCoord 1 = 0 := by
  have h := P.splitCoord_mul 1 1
  rw [mul_one] at h
  simpa using h

theorem splitCoord_inv (z : P.leviSubgroup) : P.splitCoord z⁻¹ = -P.splitCoord z := by
  have h := P.splitCoord_mul z⁻¹ z
  rw [inv_mul_cancel, P.splitCoord_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

variable (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- **The representation `z n ↦ e^{(ν + ρ)(H)} σ(m)` of `Z_G(A) N`**, for `z = m exp H` with
`m ∈ M` and `H ∈ 𝔞`: the representation `σ ⊗ e^{ν + ρ} ⊗ 1` from which the normalized induced
representation is induced. -/
def inducingRep : P.inducingSubgroup →* (σ.Space →L[ℂ] σ.Space) where
  toFun s := Complex.exp (ν (P.splitCoord (P.inducingLevi s)) +
      (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) •
    σ.action (P.zeroLeviPart (P.inducingLevi s))
  map_one' := by simp [P.splitCoord_one]
  map_mul' s t := by
    simp only [map_mul, P.splitCoord_mul, map_add, Complex.ofReal_add, smul_mul_smul_comm,
      ← Complex.exp_add]
    congr 2
    ring

theorem inducingRep_apply (s : P.inducingSubgroup) :
    P.inducingRep σ ν s = Complex.exp (ν (P.splitCoord (P.inducingLevi s)) +
      (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) •
    σ.action (P.zeroLeviPart (P.inducingLevi s)) :=
  rfl

/-- On `M ⊆ Z_G(A) N` the inducing representation is `σ`. -/
theorem inducingRep_of_mem {m : P.inducingSubgroup} (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    P.inducingRep σ ν m = σ.action ⟨m, hm⟩ := by
  have hz := hm.1
  have hL : P.inducingLevi m = ⟨m, hz⟩ :=
    Subtype.ext (P.inducingLevi_eq hz P.nilradicalSubgroup.one_mem (mul_one _))
  have h0 : P.splitCoord ⟨m, hz⟩ = 0 := P.splitCoord_of_mem hm
  have h1 : P.zeroLeviPart ⟨m, hz⟩ = ⟨m, hm⟩ := Subtype.ext (by
    have h := P.zeroLeviPart_mul_splitPartExp_of_mem (m := ⟨m, hz⟩) hm 0
    rwa [P.splitPartExp_zero, mul_one] at h)
  rw [inducingRep_apply, hL, h0, h1]
  simp

/-- The action map `(s, v) ↦ (σ ⊗ e^{ν + ρ})(s) v` is jointly continuous. -/
theorem continuous_inducingRep_apply :
    Continuous fun p : P.inducingSubgroup × σ.Space => P.inducingRep σ ν p.1 p.2 := by
  have hH : Continuous fun s : P.inducingSubgroup => P.splitCoord (P.inducingLevi s) :=
    P.continuous_splitCoord.comp P.continuous_inducingLevi
  have hν : Continuous fun X : P.splitPart => ν X :=
    (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  have hρ : Continuous fun X : P.splitPart => (P.rho X : ℂ) :=
    Complex.continuous_ofReal.comp P.rho.continuous_of_finiteDimensional
  have hc : Continuous fun s : P.inducingSubgroup => Complex.exp (ν (P.splitCoord
      (P.inducingLevi s)) + (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) :=
    Complex.continuous_exp.comp ((hν.comp hH).add (hρ.comp hH))
  have hσ : Continuous fun p : P.inducingSubgroup × σ.Space =>
      σ.action (P.zeroLeviPart (P.inducingLevi p.1)) p.2 :=
    σ.continuous_action.comp
      (((P.continuous_zeroLeviPart.comp P.continuous_inducingLevi).comp continuous_fst).prodMk
        continuous_snd)
  simp only [inducingRep_apply, smul_apply]
  exact (hc.comp continuous_fst).smul hσ

/-- **The smooth vectors are covariant under `Z_G(A) N`**: `F(g s) = (σ ⊗ e^{ν+ρ})(s)⁻¹ F(g)`. -/
theorem apply_mul_inducing_of_mem_normalizedInductionSmooth {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) (g : G) (s : P.inducingSubgroup) :
    F (g * s) = P.inducingRep σ ν s⁻¹ (F g) := by
  obtain ⟨z, hz, n, hn, hzn⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.2
  have hL : P.inducingLevi s = ⟨z, hz⟩ := Subtype.ext (P.inducingLevi_eq hz hn hzn)
  have hn' : n ∈ P.coverN (MonoidHom.id G) := by
    rw [P.coverN_id]
    exact hn
  set m := P.zeroLeviPart ⟨z, hz⟩ with hm
  set H := P.splitCoord ⟨z, hz⟩ with hH
  have hzmH : (m : G) * R.exp ⟨H, P.splitPart_le H.2⟩ = z := by
    rw [← coe_splitPartExp]
    exact P.zeroLeviPart_mul_splitPartExp ⟨z, hz⟩
  have h := hF.2 g ⟨(m : G), show (m : G) ∈ P.coverM (MonoidHom.id G) from m.2⟩ H ⟨n, hn'⟩
  rw [P.coverA_id] at h
  have hs : (s : G) = m * R.exp ⟨H, P.splitPart_le H.2⟩ * n := by
    rw [hzmH, hzn]
  rw [hs, ← mul_assoc, ← mul_assoc]
  refine h.trans ?_
  have hLi : P.inducingLevi s⁻¹ = ⟨z, hz⟩⁻¹ := by rw [map_inv, hL]
  rw [inducingRep_apply, hLi, P.splitCoord_inv, map_inv P.zeroLeviPart]
  simp only [map_neg, Complex.ofReal_neg, neg_add, smul_apply]
  rfl

/-! ## Extension from `K` to `G` -/

/-- The covariance of the compact picture, `f(k m) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`. -/
def IsCompactCovariant (f : R.maximalCompact → σ.Space) : Prop :=
  ∀ (k : R.maximalCompact) (m : G) (hk : m ∈ R.maximalCompact) (hm : m ∈ P.zeroLeviSubgroup),
    f (k * ⟨m, hk⟩) = σ.action ⟨m, hm⟩⁻¹ (f k)

variable {P σ}

theorem inducingRep_inv_apply_eq {f : R.maximalCompact → σ.Space}
    (hf : P.IsCompactCovariant σ f) {k k' : R.maximalCompact} {s s' : P.inducingSubgroup}
    (h : (k : G) * s = k' * s') :
    P.inducingRep σ ν s⁻¹ (f k) = P.inducingRep σ ν s'⁻¹ (f k') := by
  let m : G := (k' : G)⁻¹ * k
  have hmK : m ∈ R.maximalCompact := R.maximalCompact.mul_mem (R.maximalCompact.inv_mem k'.2) k.2
  have hms : m = s' * (s : G)⁻¹ := by
    simp only [m]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have hmS : m ∈ P.inducingSubgroup := by
    rw [hms]
    exact P.inducingSubgroup.mul_mem s'.2 (P.inducingSubgroup.inv_mem s.2)
  have hmM : m ∈ P.zeroLeviSubgroup := P.mem_zeroLeviSubgroup_of_mem_inducing hmK hmS
  have hk : k = k' * ⟨m, hmK⟩ := Subtype.ext (by simp [m])
  have hs' : s' = ⟨m, hmS⟩ * s := Subtype.ext (by
    rw [Subgroup.coe_mul]
    change (s' : G) = m * s
    rw [hms, inv_mul_cancel_right])
  have hmi : (⟨m, hmS⟩⁻¹ : P.inducingSubgroup) = ⟨m⁻¹, P.inducingSubgroup.inv_mem hmS⟩ := rfl
  have hrep : P.inducingRep σ ν (⟨m, hmS⟩⁻¹ : P.inducingSubgroup) = σ.action ⟨m, hmM⟩⁻¹ := by
    rw [hmi, P.inducingRep_of_mem σ ν (P.zeroLeviSubgroup.inv_mem hmM)]
    rfl
  rw [hs', mul_inv_rev, map_mul]
  change _ = P.inducingRep σ ν s⁻¹ (P.inducingRep σ ν (⟨m, hmS⟩⁻¹ : P.inducingSubgroup) (f k'))
  rw [hrep, ← hf k' m hmK hmM, ← hk]

variable (P σ)

/-- A chosen `K`-component of `g ∈ G = K · Z_G(A) N`. -/
def compactPart (g : G) : R.maximalCompact :=
  (P.exists_compact_mul_inducing g).choose

/-- The `Z_G(A) N`-component of `g` matching `compactPart g`. -/
def inducingPart (g : G) : P.inducingSubgroup :=
  (P.exists_compact_mul_inducing g).choose_spec.choose

theorem compactPart_mul_inducingPart (g : G) :
    (P.compactPart g : G) * P.inducingPart g = g :=
  (P.exists_compact_mul_inducing g).choose_spec.choose_spec

/-- **The extension of a compact-picture function to `G`**: the value at `g` is
`(σ ⊗ e^{ν+ρ})(s)⁻¹ f(k)` for the chosen factorization `g = k s` (`compactPart g`,
`inducingPart g`) with `k ∈ K` and `s ∈ Z_G(A) N`. For `f` satisfying
`IsCompactCovariant σ f`, `compactExtension_eq` gives the same formula at every factorization
`g = k s`. -/
def compactExtension (f : R.maximalCompact → σ.Space) (g : G) : σ.Space :=
  P.inducingRep σ ν (P.inducingPart g)⁻¹ (f (P.compactPart g))

variable {P σ ν}

theorem compactExtension_eq {f : R.maximalCompact → σ.Space} (hf : P.IsCompactCovariant σ f)
    {g : G} {k : R.maximalCompact} {s : P.inducingSubgroup} (h : (k : G) * s = g) :
    P.compactExtension σ ν f g = P.inducingRep σ ν s⁻¹ (f k) :=
  inducingRep_inv_apply_eq ν hf ((P.compactPart_mul_inducingPart g).trans h.symm)

theorem compactExtension_apply_compact {f : R.maximalCompact → σ.Space}
    (hf : P.IsCompactCovariant σ f) (k : R.maximalCompact) :
    P.compactExtension σ ν f k = f k := by
  rw [compactExtension_eq hf (s := 1) (mul_one _), inv_one, map_one]
  rfl

theorem compactExtension_mul {f : R.maximalCompact → σ.Space} (hf : P.IsCompactCovariant σ f)
    (g : G) (s : P.inducingSubgroup) :
    P.compactExtension σ ν f (g * s) = P.inducingRep σ ν s⁻¹ (P.compactExtension σ ν f g) := by
  rw [compactExtension_eq hf (k := P.compactPart g) (s := P.inducingPart g * s)
    (by rw [Subgroup.coe_mul, ← mul_assoc, compactPart_mul_inducingPart]),
    compactExtension_eq hf (P.compactPart_mul_inducingPart g), mul_inv_rev, map_mul]
  rfl

theorem continuous_compactExtension {f : R.maximalCompact → σ.Space}
    (hf : P.IsCompactCovariant σ f) (hfc : Continuous f) :
    Continuous (P.compactExtension σ ν f) := by
  refine P.isQuotientMap_compact_mul_inducing.continuous_iff.mpr ?_
  exact ((P.continuous_inducingRep_apply σ ν).comp
    ((continuous_inv.comp continuous_snd).prodMk (hfc.comp continuous_fst))).congr fun p =>
      (compactExtension_eq hf (k := p.1) (s := p.2) rfl).symm

end ParabolicPair

end Langlands.RealReductive
